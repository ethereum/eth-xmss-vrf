use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc};
use std::thread;

use lean_xmss::{Message, PublicKey, SecretKey, Signature};
use napi::bindgen_prelude::{AsyncTask, Buffer, Error, Object, Result, Status, Task};
use napi::{Env, JsDeferred};
use napi_derive::napi;

/// libuv calls `Task::compute` through a C callback, which Rust cannot unwind across.
fn native_work<T>(work: impl FnOnce() -> Result<T>) -> Result<T> {
    catch_unwind(AssertUnwindSafe(work)).map_err(|panic| {
        let reason = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap_or("");
        Error::new(
            Status::GenericFailure,
            format!("lean-xmss panicked: {reason}"),
        )
    })?
}

/// Runs `task` on a thread of its own and returns its promise, which rejects if the thread does
/// not start.
///
/// Building a full or large pruned XMSS tree can hold a thread for seconds to hours, whereas
/// `AsyncTask` shares libuv's small worker pool with Node's `fs`, `dns`, `zlib`, and `crypto`.
fn on_own_thread<T: Task + 'static>(env: &Env, mut task: T) -> Result<Object<'_>> {
    let (deferred, promise) = env.create_deferred()?;
    let (sender, receiver) = mpsc::channel::<JsDeferred<_, _>>();
    let spawned = thread::Builder::new().spawn(move || {
        let Ok(deferred) = receiver.recv() else {
            return;
        };
        match native_work(|| task.compute()) {
            Ok(output) => deferred.resolve(move |env| task.resolve(env, output)),
            Err(error) => deferred.reject(error),
        }
    });
    match spawned {
        Ok(_) => _ = sender.send(deferred),
        Err(error) => deferred.reject(Error::new(
            Status::GenericFailure,
            format!("lean-xmss cannot start a thread: {error}"),
        )),
    }
    Ok(promise)
}

fn api_error(error: lean_xmss::Error) -> Error {
    Error::new(Status::GenericFailure, error.to_string())
}

fn invalid_arg(reason: String) -> Error {
    Error::new(Status::InvalidArg, reason)
}

fn array<const N: usize>(bytes: &[u8], what: &str) -> Result<[u8; N]> {
    bytes
        .try_into()
        .map_err(|_| invalid_arg(format!("{what} must be {N} bytes, got {}", bytes.len())))
}

fn to_message(bytes: &[u8]) -> Result<Message> {
    array(bytes, "message")
}

/// JavaScript numbers are doubles; reject anything that is not exactly a `u32` rather than
/// let it wrap or truncate into a different leaf index.
fn uint32(value: f64, what: &str) -> Result<u32> {
    if value.fract() == 0.0 && (0.0..=f64::from(u32::MAX)).contains(&value) {
        Ok(value as u32)
    } else {
        Err(invalid_arg(format!(
            "{what} must be an integer in [0, {}], got {value}",
            u32::MAX
        )))
    }
}

/// Wire-format protocol version.
#[napi]
pub const PROTOCOL_VERSION: u32 = lean_xmss::PROTOCOL_VERSION;

#[napi]
pub struct XmssSecretKey {
    inner: Arc<SecretKey>,
}

#[napi]
impl XmssSecretKey {
    /// SECRET KEY MATERIAL: the seed.
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        self.inner.to_bytes().to_vec().into()
    }

    /// The key's cache, without any secret: its range, then the lowest level of its tree it stores.
    #[napi]
    pub fn cache_to_bytes(&self) -> Buffer {
        self.inner.cache_to_bytes().into()
    }

    #[napi(getter)]
    pub fn public_key(&self) -> Buffer {
        self.inner.public_key().to_bytes().to_vec().into()
    }

    /// The first leaf index the key signs at: always 0.
    #[napi(getter)]
    pub fn first_leaf_index(&self) -> u32 {
        *self.inner.leaf_indices().start()
    }

    /// The last leaf index the key signs at: `2^b - 1`.
    #[napi(getter)]
    pub fn last_leaf_index(&self) -> u32 {
        *self.inner.leaf_indices().end()
    }

    #[napi(ts_return_type = "Promise<Buffer>")]
    pub fn sign(&self, message: Buffer, leaf_index: f64) -> AsyncTask<XmssSignTask> {
        AsyncTask::new(XmssSignTask {
            key: self.inner.clone(),
            message: message.to_vec(),
            leaf_index,
        })
    }
}

pub struct XmssGenerateTask;

#[napi]
impl Task for XmssGenerateTask {
    type Output = SecretKey;
    type JsValue = XmssSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| Ok(SecretKey::generate()))
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(XmssSecretKey {
            inner: Arc::new(output),
        })
    }
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn generate_xmss_secret_key<'a>(env: &'a Env) -> Result<Object<'a>> {
    on_own_thread(env, XmssGenerateTask)
}

pub struct XmssFromSeedTask {
    seed: Vec<u8>,
}

impl Drop for XmssFromSeedTask {
    fn drop(&mut self) {
        lean_xmss_core::internals::wipe(&mut self.seed);
    }
}

#[napi]
impl Task for XmssFromSeedTask {
    type Output = SecretKey;
    type JsValue = XmssSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let mut seed = array(&self.seed, "seed")?;
            let key = SecretKey::from_seed(seed);
            lean_xmss_core::internals::wipe(&mut seed);
            Ok(key)
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(XmssSecretKey {
            inner: Arc::new(output),
        })
    }
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_seed<'a>(env: &'a Env, seed: Buffer) -> Result<Object<'a>> {
    on_own_thread(
        env,
        XmssFromSeedTask {
            seed: seed.to_vec(),
        },
    )
}

pub struct XmssFromSeedPrunedTask {
    seed: Vec<u8>,
    b: f64,
}

impl Drop for XmssFromSeedPrunedTask {
    fn drop(&mut self) {
        lean_xmss_core::internals::wipe(&mut self.seed);
    }
}

#[napi]
impl Task for XmssFromSeedPrunedTask {
    type Output = SecretKey;
    type JsValue = XmssSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let b = uint32(self.b, "b")?;
            let mut seed = array(&self.seed, "seed")?;
            let res = SecretKey::pruned(seed, b).map_err(api_error);
            lean_xmss_core::internals::wipe(&mut seed);
            res
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(XmssSecretKey {
            inner: Arc::new(output),
        })
    }
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_seed_pruned<'a>(
    env: &'a Env,
    seed: Buffer,
    b: f64,
) -> Result<Object<'a>> {
    on_own_thread(
        env,
        XmssFromSeedPrunedTask {
            seed: seed.to_vec(),
            b,
        },
    )
}

pub struct XmssFromBytesTask {
    data: Vec<u8>,
}

impl Drop for XmssFromBytesTask {
    fn drop(&mut self) {
        lean_xmss_core::internals::wipe(&mut self.data);
    }
}

#[napi]
impl Task for XmssFromBytesTask {
    type Output = SecretKey;
    type JsValue = XmssSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| SecretKey::from_bytes(&self.data).map_err(api_error))
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(XmssSecretKey {
            inner: Arc::new(output),
        })
    }
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_bytes<'a>(env: &'a Env, data: Buffer) -> Result<Object<'a>> {
    on_own_thread(
        env,
        XmssFromBytesTask {
            data: data.to_vec(),
        },
    )
}

pub struct XmssFromCacheBytesTask {
    seed: Vec<u8>,
    public_key: Vec<u8>,
    cache: Vec<u8>,
}

impl Drop for XmssFromCacheBytesTask {
    fn drop(&mut self) {
        lean_xmss_core::internals::wipe(&mut self.seed);
    }
}

#[napi]
impl Task for XmssFromCacheBytesTask {
    type Output = SecretKey;
    type JsValue = XmssSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let public_key = PublicKey::from_bytes(&self.public_key).map_err(api_error)?;
            let mut seed = array(&self.seed, "seed")?;
            let res = SecretKey::from_cache_bytes(seed, &public_key, &self.cache).map_err(api_error);
            lean_xmss_core::internals::wipe(&mut seed);
            res
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(XmssSecretKey {
            inner: Arc::new(output),
        })
    }
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_cache_bytes(
    seed: Buffer,
    public_key: Buffer,
    cache: Buffer,
) -> AsyncTask<XmssFromCacheBytesTask> {
    AsyncTask::new(XmssFromCacheBytesTask {
        seed: seed.to_vec(),
        public_key: public_key.to_vec(),
        cache: cache.to_vec(),
    })
}

pub struct XmssSignTask {
    key: Arc<SecretKey>,
    message: Vec<u8>,
    leaf_index: f64,
}

#[napi]
impl Task for XmssSignTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let message = to_message(&self.message)?;
            let leaf_index = uint32(self.leaf_index, "leafIndex")?;
            let signature = self.key.sign(&message, leaf_index).map_err(api_error)?;
            Ok(signature.to_bytes().to_vec())
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output.into())
    }
}

#[napi]
pub fn verify(public_key: Buffer, message: Buffer, signature: Buffer) -> Result<()> {
    native_work(|| {
        let public_key = PublicKey::from_bytes(&public_key).map_err(api_error)?;
        let message = to_message(&message)?;
        let signature = Signature::from_bytes(&signature).map_err(api_error)?;
        public_key.verify(&message, &signature).map_err(api_error)
    })
}
