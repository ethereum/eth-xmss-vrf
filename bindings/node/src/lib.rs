use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, mpsc};
use std::thread;

use lean_xmss::{
    Error as XmssError, Message, PublicKey, SecretKey as CoreSecretKey, Seed, Signature,
};
use napi::bindgen_prelude::{AsyncTask, Buffer, Error, Object, Result, Status, Task, Uint8Array};
use napi::{Env, JsDeferred};
use napi_derive::napi;

/// Stack/heap seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        lean_xmss::internals::wipe(&mut self.0);
    }
}

/// Runs `work` inside a panic boundary (required across C/libuv callbacks).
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

fn reject_promise<'a>(env: &'a Env, error: Error) -> Result<Object<'a>> {
    let (deferred, promise) = env.create_deferred::<(), fn(Env) -> Result<()>>()?;
    deferred.reject(error);
    Ok(promise)
}

/// Runs slow key generation on a dedicated OS thread and returns its Promise.
///
/// Building a full or large pruned XMSS tree can hold a thread for seconds to hours, whereas
/// `AsyncTask` shares libuv's small worker pool with Node's `fs`, `dns`, `zlib`, and `crypto`.
fn spawn_secret_key<'a>(
    env: &'a Env,
    work: impl FnOnce() -> Result<CoreSecretKey> + Send + 'static,
) -> Result<Object<'a>> {
    let (deferred, promise) = env.create_deferred::<SecretKey, _>()?;
    // Hand `deferred` to the worker only after spawn succeeds, so a spawn failure can still reject it.
    let (sender, receiver) = mpsc::channel::<JsDeferred<SecretKey, _>>();
    let spawned = thread::Builder::new().spawn(move || {
        let Ok(deferred) = receiver.recv() else {
            return;
        };
        match native_work(work) {
            Ok(key) => deferred.resolve(move |_env| Ok(SecretKey { inner: Arc::new(key) })),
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

fn api_error(error: XmssError) -> Error {
    let status = match error {
        XmssError::InvalidLength { .. }
        | XmssError::InvalidPruning { .. }
        | XmssError::InvalidCache
        | XmssError::InvalidLeafIndex { .. } => Status::InvalidArg,
        _ => Status::GenericFailure,
    };
    Error::new(status, error.to_string())
}

fn invalid_arg(reason: String) -> Error {
    Error::new(Status::InvalidArg, reason)
}

fn array<const N: usize>(bytes: &[u8], what: &str) -> Result<[u8; N]> {
    bytes
        .try_into()
        .map_err(|_| invalid_arg(format!("{what} must be {N} bytes, got {}", bytes.len())))
}

/// JavaScript numbers are doubles; reject anything that is not exactly a `u32` rather than
/// letting it wrap or truncate into a different leaf index.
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

/// Byte length of an encoded leanXMSS public key.
#[napi]
pub const PUBLIC_KEY_LEN: u32 = lean_xmss::PUBLIC_KEY_LEN as u32;

/// Byte length of a message signed by leanXMSS.
#[napi]
pub const MESSAGE_LEN: u32 = lean_xmss::MESSAGE_LEN as u32;

/// Byte length of a leanXMSS secret seed.
#[napi]
pub const SEED_LEN: u32 = lean_xmss::SEED_LEN as u32;

/// Byte length of an encoded leanXMSS signature.
#[napi]
pub const SIGNATURE_LEN: u32 = lean_xmss::SIGNATURE_LEN as u32;

/// Height of the XMSS Merkle tree (2^LOG_LIFETIME leaf indices).
#[napi]
pub const LOG_LIFETIME: u32 = lean_xmss::LOG_LIFETIME as u32;

/// A stateful leanXMSS secret key. Never sign two different messages at the same leaf index.
#[napi]
pub struct SecretKey {
    inner: Arc<CoreSecretKey>,
}

#[napi]
impl SecretKey {
    /// Generates a full key from OS randomness. Slow: keep its cache.
    #[napi(ts_return_type = "Promise<SecretKey>")]
    pub fn generate<'a>(env: &'a Env) -> Result<Object<'a>> {
        spawn_secret_key(env, || Ok(CoreSecretKey::generate()))
    }

    /// Derives a full key from its 32-byte seed.
    #[napi(ts_return_type = "Promise<SecretKey>")]
    pub fn from_seed<'a>(env: &'a Env, seed: Uint8Array) -> Result<Object<'a>> {
        let Ok(seed) = array(&seed, "seed").map(ZeroizingSeed) else {
            return reject_promise(env, array::<32>(&seed, "seed").unwrap_err());
        };
        spawn_secret_key(env, move || Ok(CoreSecretKey::from_seed(seed.0)))
    }

    /// Derives a pruned key with leaf indices `[0, 2^b - 1]`. Fails if `b > 32`.
    #[napi(ts_return_type = "Promise<SecretKey>")]
    pub fn from_seed_pruned<'a>(env: &'a Env, seed: Uint8Array, b: f64) -> Result<Object<'a>> {
        let parsed = (|| -> Result<(ZeroizingSeed, u32)> {
            let b = uint32(b, "b")?;
            let seed = ZeroizingSeed(array(&seed, "seed")?);
            Ok((seed, b))
        })();
        let (seed, b) = match parsed {
            Ok(v) => v,
            Err(err) => return reject_promise(env, err),
        };
        spawn_secret_key(env, move || {
            CoreSecretKey::from_seed_pruned(seed.0, b).map_err(api_error)
        })
    }

    /// Decodes a full key from its 32-byte seed (alias of `fromSeed`).
    #[napi(ts_return_type = "Promise<SecretKey>")]
    pub fn from_bytes<'a>(env: &'a Env, data: Uint8Array) -> Result<Object<'a>> {
        Self::from_seed(env, data)
    }

    /// Loads a key from its 32-byte seed, authentic 40-byte public key, and tree cache.
    #[napi(ts_return_type = "Promise<SecretKey>")]
    pub fn from_cache_bytes<'a>(
        env: &'a Env,
        seed: Uint8Array,
        public_key: Uint8Array,
        cache: Uint8Array,
    ) -> Result<Object<'a>> {
        let parsed = (|| -> Result<(ZeroizingSeed, PublicKey)> {
            let public_key = PublicKey::from_bytes(&public_key).map_err(api_error)?;
            let seed = ZeroizingSeed(array(&seed, "seed")?);
            Ok((seed, public_key))
        })();
        let (seed, public_key) = match parsed {
            Ok(v) => v,
            Err(err) => return reject_promise(env, err),
        };
        let cache = cache.to_vec();
        spawn_secret_key(env, move || {
            CoreSecretKey::from_cache_bytes(seed.0, &public_key, &cache).map_err(api_error)
        })
    }

    /// SECRET KEY MATERIAL: the 32-byte seed.
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        let seed = ZeroizingSeed(self.inner.to_bytes());
        seed.0.to_vec().into()
    }

    /// The key's cache, without any secret: its range, then the lowest level of its tree it stores.
    #[napi]
    pub fn cache_to_bytes(&self) -> Buffer {
        self.inner.cache_to_bytes().into()
    }

    /// The 40-byte public key.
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

    /// Resolves to a 2264-byte signature, which starts with `leafIndex`.
    #[napi(ts_return_type = "Promise<Buffer>")]
    pub fn sign(&self, message: Uint8Array, leaf_index: f64) -> AsyncTask<SignTask> {
        AsyncTask::new(SignTask {
            key: self.inner.clone(),
            message: message.to_vec(),
            leaf_index,
        })
    }
}

pub struct SignTask {
    key: Arc<CoreSecretKey>,
    message: Vec<u8>,
    leaf_index: f64,
}

#[napi]
impl Task for SignTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let message: Message = array(&self.message, "message")?;
            let leaf_index = uint32(self.leaf_index, "leafIndex")?;
            let signature = self.key.sign(&message, leaf_index).map_err(api_error)?;
            Ok(signature.to_bytes().to_vec())
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output.into())
    }
}

/// Returns `true` if `signature` is a valid leanXMSS signature of `message` under `publicKey`.
///
/// Throws if any input has the wrong byte length.
#[napi]
pub fn verify(public_key: Uint8Array, message: Uint8Array, signature: Uint8Array) -> Result<bool> {
    native_work(|| {
        let public_key = PublicKey::from_bytes(&public_key).map_err(api_error)?;
        let message: Message = array(&message, "message")?;
        let signature = Signature::from_bytes(&signature).map_err(api_error)?;
        match proved_xmss::verify(&public_key, &message, &signature) {
            Ok(()) => Ok(true),
            Err(XmssError::VerificationFailed { .. }) => Ok(false),
            Err(error) => Err(api_error(error)),
        }
    })
}
