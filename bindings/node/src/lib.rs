use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, mpsc};
use std::thread;

use eth_xmss_vrf::{Error as CoreError, Seed, vrf, xmss};
use napi::bindgen_prelude::{
    AsyncTask, BigInt, Buffer, Either, Error, Object, Result, Status, Task, Uint8Array,
};
use napi::{Env, JsDeferred};
use napi_derive::napi;
use zeroize::Zeroize;

/// Stack/heap seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        Zeroize::zeroize(&mut self.0);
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
            format!("eth-xmss-vrf panicked: {reason}"),
        )
    })?
}

fn reject_promise<'a>(env: &'a Env, error: Error) -> Result<Object<'a>> {
    let (deferred, promise) = env.create_deferred::<(), fn(Env) -> Result<()>>()?;
    deferred.reject(error);
    Ok(promise)
}

/// Runs slow key generation on a dedicated OS thread and returns its Promise.
fn spawn_key<'a, Core, Js>(
    env: &'a Env,
    work: impl FnOnce() -> Result<Core> + Send + 'static,
    wrap: fn(Core) -> Js,
) -> Result<Object<'a>>
where
    Core: Send + 'static,
    Js: napi::bindgen_prelude::ToNapiValue + Send + 'static,
{
    let (deferred, promise) = env.create_deferred::<Js, _>()?;
    let (sender, receiver) = mpsc::channel::<JsDeferred<Js, _>>();
    let spawned = thread::Builder::new().spawn(move || {
        let Ok(deferred) = receiver.recv() else {
            return;
        };
        match native_work(work) {
            Ok(key) => deferred.resolve(move |_env| Ok(wrap(key))),
            Err(error) => deferred.reject(error),
        }
    });
    match spawned {
        Ok(_) => _ = sender.send(deferred),
        Err(error) => deferred.reject(Error::new(
            Status::GenericFailure,
            format!("eth-xmss-vrf cannot start a thread: {error}"),
        )),
    }
    Ok(promise)
}

fn api_error(error: CoreError) -> Error {
    let status = match error {
        CoreError::InvalidLength { .. }
        | CoreError::InvalidPruning { .. }
        | CoreError::InvalidVrfRange { .. }
        | CoreError::InvalidCache
        | CoreError::InvalidLeafIndex { .. }
        | CoreError::InvalidVrfSlot { .. } => Status::InvalidArg,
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

/// JavaScript numbers are doubles; reject anything that is not exactly a `u32`.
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

/// Accepts either an exact JS safe integer (`number`) or unsigned `BigInt` fitting in `u64`.
fn uint64(value: Either<f64, BigInt>, what: &str) -> Result<u64> {
    match value {
        Either::A(n) => {
            const MAX_SAFE: f64 = 9_007_199_254_740_991.0; // 2^53 - 1
            if n.is_finite() && n.fract() == 0.0 && (0.0..=MAX_SAFE).contains(&n) {
                Ok(n as u64)
            } else {
                Err(invalid_arg(format!(
                    "{what} must be a non-negative safe integer or uint64 BigInt, got {n}"
                )))
            }
        }
        Either::B(b) => {
            let (signed, val, lossless) = b.get_u64();
            if !signed && lossless {
                Ok(val)
            } else {
                Err(invalid_arg(format!("{what} must fit in uint64")))
            }
        }
    }
}

/// Wire-format protocol version.
#[napi]
pub const PROTOCOL_VERSION: u32 = eth_xmss_vrf::PROTOCOL_VERSION;

/// Byte length of an XMSS or VRF secret seed.
#[napi]
pub const SEED_LEN: u32 = eth_xmss_vrf::SEED_LEN as u32;

/// Byte length of an encoded leanXMSS public key.
#[napi]
pub const XMSS_PUBLIC_KEY_LEN: u32 = xmss::PUBLIC_KEY_LEN as u32;

/// Byte length of a message signed by leanXMSS.
#[napi]
pub const XMSS_MESSAGE_LEN: u32 = xmss::MESSAGE_LEN as u32;

/// Byte length of an encoded leanXMSS signature.
#[napi]
pub const XMSS_SIGNATURE_LEN: u32 = xmss::SIGNATURE_LEN as u32;

/// Height of the XMSS Merkle tree (2^XMSS_LOG_LIFETIME leaf indices).
#[napi]
pub const XMSS_LOG_LIFETIME: u32 = xmss::LOG_LIFETIME as u32;

/// Byte length of an encoded leanVRF public key (root).
#[napi]
pub const VRF_PUBLIC_KEY_LEN: u32 = vrf::PUBLIC_KEY_LEN as u32;

/// Byte length of a leanVRF output (revealed slot secret).
#[napi]
pub const VRF_OUTPUT_LEN: u32 = vrf::OUTPUT_LEN as u32;

/// Byte length of an encoded leanVRF proof.
#[napi]
pub const VRF_PROOF_LEN: u32 = vrf::PROOF_LEN as u32;

/// Depth of the VRF Merkle tree (2^VRF_TREE_DEPTH slots).
#[napi]
pub const VRF_TREE_DEPTH: u32 = vrf::TREE_DEPTH as u32;

// ---------------------------------------------------------------------------
// leanXMSS
// ---------------------------------------------------------------------------

/// A stateful leanXMSS secret key. Never sign two different messages at the same leaf index.
#[napi]
pub struct XmssSecretKey {
    inner: Arc<xmss::SecretKey>,
}

fn wrap_xmss(key: xmss::SecretKey) -> XmssSecretKey {
    XmssSecretKey {
        inner: Arc::new(key),
    }
}

#[napi]
impl XmssSecretKey {
    /// Generates a full key from OS randomness. Slow: keep its cache.
    #[napi(ts_return_type = "Promise<XmssSecretKey>")]
    pub fn generate<'a>(env: &'a Env) -> Result<Object<'a>> {
        spawn_key(env, || Ok(xmss::SecretKey::generate()), wrap_xmss)
    }

    /// Generates a pruned key with leaf indices `[0, 2^b - 1]` from OS randomness. Fails if `b > 32`.
    #[napi(ts_return_type = "Promise<XmssSecretKey>")]
    pub fn generate_pruned<'a>(env: &'a Env, b: f64) -> Result<Object<'a>> {
        let b = match uint32(b, "b") {
            Ok(b) => b,
            Err(err) => return reject_promise(env, err),
        };
        spawn_key(
            env,
            move || xmss::SecretKey::generate_pruned(b).map_err(api_error),
            wrap_xmss,
        )
    }

    /// Derives a full key from its 32-byte seed.
    #[napi(ts_return_type = "Promise<XmssSecretKey>")]
    pub fn from_seed<'a>(env: &'a Env, seed: Uint8Array) -> Result<Object<'a>> {
        let seed = match array(&seed, "seed").map(ZeroizingSeed) {
            Ok(s) => s,
            Err(err) => return reject_promise(env, err),
        };
        spawn_key(env, move || Ok(xmss::SecretKey::from_seed(seed.0)), wrap_xmss)
    }

    /// Derives a pruned key with leaf indices `[0, 2^b - 1]`. Fails if `b > 32`.
    #[napi(ts_return_type = "Promise<XmssSecretKey>")]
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
        spawn_key(
            env,
            move || xmss::SecretKey::from_seed_pruned(seed.0, b).map_err(api_error),
            wrap_xmss,
        )
    }

    /// Decodes a full key from its 32-byte seed (alias of `fromSeed`).
    #[napi(ts_return_type = "Promise<XmssSecretKey>")]
    pub fn from_bytes<'a>(env: &'a Env, data: Uint8Array) -> Result<Object<'a>> {
        Self::from_seed(env, data)
    }

    /// Loads a key from its 32-byte seed, authentic 40-byte public key, and tree cache.
    #[napi(ts_return_type = "Promise<XmssSecretKey>")]
    pub fn from_cache_bytes<'a>(
        env: &'a Env,
        seed: Uint8Array,
        public_key: Uint8Array,
        cache: Uint8Array,
    ) -> Result<Object<'a>> {
        let parsed = (|| -> Result<(ZeroizingSeed, xmss::PublicKey)> {
            let public_key = xmss::PublicKey::from_bytes(&public_key).map_err(api_error)?;
            let seed = ZeroizingSeed(array(&seed, "seed")?);
            Ok((seed, public_key))
        })();
        let (seed, public_key) = match parsed {
            Ok(v) => v,
            Err(err) => return reject_promise(env, err),
        };
        let cache = cache.to_vec();
        spawn_key(
            env,
            move || xmss::SecretKey::from_cache_bytes(seed.0, &public_key, &cache).map_err(api_error),
            wrap_xmss,
        )
    }

    /// SECRET KEY MATERIAL: the 32-byte seed.
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        let seed = ZeroizingSeed(self.inner.to_bytes());
        seed.0.to_vec().into()
    }

    /// The key's cache, without any secret material.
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
    pub fn sign(&self, message: Uint8Array, leaf_index: f64) -> AsyncTask<XmssSignTask> {
        let parsed = (|| -> Result<(xmss::Message, u32)> {
            Ok((array(&message, "message")?, uint32(leaf_index, "leafIndex")?))
        })();
        AsyncTask::new(XmssSignTask {
            key: self.inner.clone(),
            input: parsed,
        })
    }
}

pub struct XmssSignTask {
    key: Arc<xmss::SecretKey>,
    input: Result<(xmss::Message, u32)>,
}

#[napi]
impl Task for XmssSignTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let (message, leaf_index) = match &self.input {
                Ok(v) => *v,
                Err(err) => return Err(Error::new(err.status, err.reason.clone())),
            };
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
pub fn xmss_verify(
    public_key: Uint8Array,
    message: Uint8Array,
    signature: Uint8Array,
) -> Result<bool> {
    native_work(|| {
        let public_key = xmss::PublicKey::from_bytes(&public_key).map_err(api_error)?;
        let message: xmss::Message = array(&message, "message")?;
        let signature = xmss::Signature::from_bytes(&signature).map_err(api_error)?;
        match proved_xmss::verify(&public_key, &message, &signature) {
            Ok(()) => Ok(true),
            Err(CoreError::VerificationFailed { .. }) => Ok(false),
            Err(error) => Err(api_error(error)),
        }
    })
}

// ---------------------------------------------------------------------------
// leanVRF
// ---------------------------------------------------------------------------

/// A leanVRF secret key over a range of slots (the whole tree unless pruned).
#[napi]
pub struct VrfSecretKey {
    inner: Arc<vrf::SecretKey>,
}

fn wrap_vrf(key: vrf::SecretKey) -> VrfSecretKey {
    VrfSecretKey {
        inner: Arc::new(key),
    }
}

#[napi]
impl VrfSecretKey {
    /// Generates a full VRF key from OS randomness. Slow: keep its cache.
    #[napi(ts_return_type = "Promise<VrfSecretKey>")]
    pub fn generate<'a>(env: &'a Env) -> Result<Object<'a>> {
        spawn_key(env, || Ok(vrf::SecretKey::generate()), wrap_vrf)
    }

    /// Generates a pruned VRF key over inclusive slots `[first, last]` from OS randomness.
    #[napi(ts_return_type = "Promise<VrfSecretKey>")]
    pub fn generate_pruned<'a>(env: &'a Env, first: f64, last: f64) -> Result<Object<'a>> {
        let parsed = (|| -> Result<(u32, u32)> {
            Ok((uint32(first, "first")?, uint32(last, "last")?))
        })();
        let (first, last) = match parsed {
            Ok(v) => v,
            Err(err) => return reject_promise(env, err),
        };
        spawn_key(
            env,
            move || vrf::SecretKey::generate_pruned(first..=last).map_err(api_error),
            wrap_vrf,
        )
    }

    /// Derives a full VRF key from its 32-byte seed.
    #[napi(ts_return_type = "Promise<VrfSecretKey>")]
    pub fn from_seed<'a>(env: &'a Env, seed: Uint8Array) -> Result<Object<'a>> {
        let seed = match array(&seed, "seed").map(ZeroizingSeed) {
            Ok(s) => s,
            Err(err) => return reject_promise(env, err),
        };
        spawn_key(env, move || Ok(vrf::SecretKey::from_seed(seed.0)), wrap_vrf)
    }

    /// Derives a pruned VRF key over inclusive slots `[first, last]`.
    #[napi(ts_return_type = "Promise<VrfSecretKey>")]
    pub fn from_seed_pruned<'a>(
        env: &'a Env,
        seed: Uint8Array,
        first: f64,
        last: f64,
    ) -> Result<Object<'a>> {
        let parsed = (|| -> Result<(ZeroizingSeed, u32, u32)> {
            let first = uint32(first, "first")?;
            let last = uint32(last, "last")?;
            let seed = ZeroizingSeed(array(&seed, "seed")?);
            Ok((seed, first, last))
        })();
        let (seed, first, last) = match parsed {
            Ok(v) => v,
            Err(err) => return reject_promise(env, err),
        };
        spawn_key(
            env,
            move || vrf::SecretKey::from_seed_pruned(seed.0, first..=last).map_err(api_error),
            wrap_vrf,
        )
    }

    /// Decodes a full VRF key from its 32-byte seed (alias of `fromSeed`).
    #[napi(ts_return_type = "Promise<VrfSecretKey>")]
    pub fn from_bytes<'a>(env: &'a Env, data: Uint8Array) -> Result<Object<'a>> {
        Self::from_seed(env, data)
    }

    /// Loads a VRF key from its 32-byte seed, authentic 40-byte public key (root), and cache.
    #[napi(ts_return_type = "Promise<VrfSecretKey>")]
    pub fn from_cache_bytes<'a>(
        env: &'a Env,
        seed: Uint8Array,
        public_key: Uint8Array,
        cache: Uint8Array,
    ) -> Result<Object<'a>> {
        let parsed = (|| -> Result<(ZeroizingSeed, vrf::PublicKey)> {
            let public_key = vrf::PublicKey::from_bytes(&public_key).map_err(api_error)?;
            let seed = ZeroizingSeed(array(&seed, "seed")?);
            Ok((seed, public_key))
        })();
        let (seed, public_key) = match parsed {
            Ok(v) => v,
            Err(err) => return reject_promise(env, err),
        };
        let cache = cache.to_vec();
        spawn_key(
            env,
            move || vrf::SecretKey::from_cache_bytes(seed.0, &public_key, &cache).map_err(api_error),
            wrap_vrf,
        )
    }

    /// SECRET KEY MATERIAL: the 32-byte seed.
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        let seed = ZeroizingSeed(self.inner.to_bytes());
        seed.0.to_vec().into()
    }

    /// The key's cache, without any secret material.
    #[napi]
    pub fn cache_to_bytes(&self) -> Buffer {
        self.inner.cache_to_bytes().into()
    }

    /// The 40-byte VRF public key (Merkle root).
    #[napi(getter)]
    pub fn public_key(&self) -> Buffer {
        self.inner.public_key().to_bytes().to_vec().into()
    }

    /// The first slot covered by this key (inclusive).
    #[napi(getter)]
    pub fn first_slot(&self) -> u32 {
        *self.inner.slots().start()
    }

    /// The last slot covered by this key (inclusive).
    #[napi(getter)]
    pub fn last_slot(&self) -> u32 {
        *self.inner.slots().end()
    }

    /// Resolves to a 1320-byte VRF proof (40-byte output followed by 32 siblings).
    #[napi(ts_return_type = "Promise<Buffer>")]
    pub fn prove(&self, slot: f64) -> AsyncTask<VrfProveTask> {
        AsyncTask::new(VrfProveTask {
            key: self.inner.clone(),
            slot,
        })
    }
}

pub struct VrfProveTask {
    key: Arc<vrf::SecretKey>,
    slot: f64,
}

#[napi]
impl Task for VrfProveTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let slot = uint32(self.slot, "slot")?;
            let proof = self.key.prove(slot).map_err(api_error)?;
            Ok(proof.to_bytes().to_vec())
        })
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output.into())
    }
}

/// Returns `true` if `proof` opens `slot` under `publicKey`.
///
/// The 40-byte VRF output is the first 40 bytes of `proof`. Throws on wrong byte lengths.
#[napi]
pub fn vrf_verify(
    public_key: Uint8Array,
    slot: Either<f64, BigInt>,
    proof: Uint8Array,
) -> Result<bool> {
    native_work(|| {
        let public_key = vrf::PublicKey::from_bytes(&public_key).map_err(api_error)?;
        let slot = uint64(slot, "slot")?;
        let proof = vrf::Proof::from_bytes(&proof).map_err(api_error)?;
        match public_key.verify(slot, &proof) {
            Ok(_) => Ok(true),
            Err(CoreError::VrfVerificationFailed { .. }) => Ok(false),
            Err(error) => Err(api_error(error)),
        }
    })
}
