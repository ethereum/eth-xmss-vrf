//! Internal bridge to the formally verified leanXMSS verifier assembly on Linux (`x86_64` and
//! `aarch64`), falling back to safe Rust on other targets.

use eth_xmss_vrf::Error;
use eth_xmss_vrf::xmss::{
    MESSAGE_LEN, Message, PUBLIC_KEY_LEN, PublicKey, SIGNATURE_LEN, Signature,
};

const _: () = assert!(PUBLIC_KEY_LEN == 40);
const _: () = assert!(MESSAGE_LEN == 40);
const _: () = assert!(SIGNATURE_LEN == 2264);

/// Whether this target links and runs the formally verified `xmss_verify` assembly.
pub const USING_PROVED_ASM: bool = cfg!(proved_xmss_asm);

/// Outcome of checking raw C-ABI pointer/length arguments and verifying a leanXMSS signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RawVerifyResult {
    /// All pointers were non-null and all lengths matched, and the signature verified. The caller
    /// supplies readability and lifetime under the safety contract of [`verify_raw`].
    Valid,
    /// All pointers were non-null and all lengths matched, and the signature did not verify. The
    /// caller supplies readability and lifetime under the safety contract of [`verify_raw`].
    InvalidSignature,
    /// The public key pointer was null with a non-zero length.
    PkNull,
    /// The public key length was not `PUBLIC_KEY_LEN` (40 bytes).
    PkLen,
    /// The message pointer was null with a non-zero length.
    MsgNull,
    /// The message length was not `MESSAGE_LEN` (40 bytes).
    MsgLen,
    /// The signature pointer was null with a non-zero length.
    SigNull,
    /// The signature length was not `SIGNATURE_LEN` (2264 bytes).
    SigLen,
}

#[cfg(proved_xmss_asm)]
unsafe extern "C" {
    #[link_name = "__eth_xmss_proved_xmss_verify_checked"]
    fn xmss_verify_checked(
        pk: *const u8,
        pk_len: usize,
        msg: *const u8,
        msg_len: usize,
        sig: *const u8,
        sig_len: usize,
    ) -> i32;
}

/// Verifies a leanXMSS signature over raw public key, message, and signature bytes.
///
/// On Linux (`x86_64` and `aarch64`), this calls the formally verified `xmss_verify_checked`
/// wrapper, which requires at least `7344` bytes of stack below the entry stack pointer on
/// x86-64 (`7216` bytes on `AArch64`; `16 + xmssStackSize`).
#[must_use]
pub fn verify_bytes(
    pk: &[u8; PUBLIC_KEY_LEN],
    msg: &[u8; MESSAGE_LEN],
    sig: &[u8; SIGNATURE_LEN],
) -> bool {
    #[cfg(proved_xmss_asm)]
    {
        // SAFETY: `pk`, `msg`, and `sig` are non-null pointers to 40, 40, and 2264 readable
        // bytes respectively. `xmss_verify_checked` requires at least 7344 bytes of stack on
        // x86-64 (7216 bytes on AArch64); standard OS thread stacks provide megabytes with a
        // guard page (callers on tiny custom stacks without a guard page must reserve that
        // much). `xmss_verify_checked` returns `0` on valid signatures and `1` on invalid ones.
        unsafe {
            xmss_verify_checked(
                pk.as_ptr(),
                PUBLIC_KEY_LEN,
                msg.as_ptr(),
                MESSAGE_LEN,
                sig.as_ptr(),
                SIGNATURE_LEN,
            ) == 0
        }
    }
    #[cfg(not(proved_xmss_asm))]
    {
        let pk = PublicKey::from(*pk);
        let sig = Signature::from(*sig);
        pk.verify(msg, &sig).is_ok()
    }
}

/// Verifies a leanXMSS signature, using the formally verified assembly on Linux (`x86_64` and
/// `aarch64`) and falling back to pure Rust on other targets.
///
/// # Errors
///
/// Fails with [`Error::VerificationFailed`] naming the signature's leaf index when invalid.
pub fn verify(public_key: &PublicKey, message: &Message, signature: &Signature) -> Result<(), Error> {
    if verify_bytes(&public_key.to_bytes(), message, &signature.to_bytes()) {
        Ok(())
    } else {
        Err(Error::VerificationFailed {
            leaf_index: signature.leaf_index(),
        })
    }
}

/// Checks raw C-ABI pointer/length arguments and verifies a leanXMSS signature via the
/// formally verified `xmss_verify_checked` wrapper on Linux (`x86_64` and `aarch64`).
///
/// # Safety
/// When `pk_len == 40`, `msg_len == 40`, `sig_len == 2264`, and all three pointers are
/// non-null, `pk`, `msg`, and `sig` must point to 40, 40, and 2264 readable bytes respectively,
/// which stay unchanged until the call returns (no other thread writes them), on every target.
/// Otherwise the input pointers are never dereferenced.
///
/// On Linux the caller must also provide at least `7344` bytes of stack below the entry stack
/// pointer on x86-64 (`7216` bytes on `AArch64`; `16 + xmssStackSize`), and each of the three
/// buffers, as the proof of the Linux verifier assumes besides their being unchanged:
/// - does not wrap around the end of the address space;
/// - does not overlap that stack region below the entry stack pointer.
#[must_use]
pub unsafe fn verify_raw(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> RawVerifyResult {
    #[cfg(proved_xmss_asm)]
    {
        // SAFETY: `xmss_verify_checked` dereferences the pointers only after its own null and
        // length checks pass; then the `# Safety` contract of this function makes them point
        // to readable buffers of those lengths that stay unchanged, provides the stack it
        // needs and upholds the two other premises of its proof.
        RawVerifyResult::from_code(unsafe {
            xmss_verify_checked(pk, pk_len, msg, msg_len, sig, sig_len)
        })
    }
    #[cfg(not(proved_xmss_asm))]
    {
        // SAFETY: the `# Safety` contract of this function is `verify_raw_rust`'s.
        unsafe { verify_raw_rust(pk, pk_len, msg, msg_len, sig, sig_len) }
    }
}

#[cfg(proved_xmss_asm)]
impl RawVerifyResult {
    fn from_code(code: i32) -> Self {
        match code {
            0 => Self::Valid,
            1 => Self::InvalidSignature,
            2 => Self::PkNull,
            3 => Self::PkLen,
            4 => Self::MsgNull,
            5 => Self::MsgLen,
            6 => Self::SigNull,
            7 => Self::SigLen,
            other => panic!("unexpected xmss_verify_checked status code: {other}"),
        }
    }
}

#[cfg(not(proved_xmss_asm))]
unsafe fn verify_raw_rust(
    pk: *const u8,
    pk_len: usize,
    msg: *const u8,
    msg_len: usize,
    sig: *const u8,
    sig_len: usize,
) -> RawVerifyResult {
    let checks = [
        (
            pk.is_null(),
            pk_len,
            PUBLIC_KEY_LEN,
            RawVerifyResult::PkNull,
            RawVerifyResult::PkLen,
        ),
        (
            msg.is_null(),
            msg_len,
            MESSAGE_LEN,
            RawVerifyResult::MsgNull,
            RawVerifyResult::MsgLen,
        ),
        (
            sig.is_null(),
            sig_len,
            SIGNATURE_LEN,
            RawVerifyResult::SigNull,
            RawVerifyResult::SigLen,
        ),
    ];
    for (is_null, len, expected, null_err, len_err) in checks {
        if len != 0 && is_null {
            return null_err;
        }
        if len != expected {
            return len_err;
        }
    }
    // SAFETY: the loop above found each pointer non-null with its expected length, and the caller's
    // `# Safety` contract makes those bytes readable and unchanged for the call.
    let (pk, msg, sig) = unsafe {
        (
            &*pk.cast::<[u8; PUBLIC_KEY_LEN]>(),
            &*msg.cast::<[u8; MESSAGE_LEN]>(),
            &*sig.cast::<[u8; SIGNATURE_LEN]>(),
        )
    };
    if verify_bytes(pk, msg, sig) {
        RawVerifyResult::Valid
    } else {
        RawVerifyResult::InvalidSignature
    }
}
