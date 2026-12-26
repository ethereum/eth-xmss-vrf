//! Internal bridge to the formally verified leanVRF verifier assembly on Linux (`x86_64` and
//! `aarch64`), falling back to safe Rust on other targets.

use eth_xmss_vrf::Error;
use eth_xmss_vrf::vrf::{Output, PROOF_LEN, PUBLIC_KEY_LEN, Proof, PublicKey};

const _: () = assert!(PUBLIC_KEY_LEN == 40);
const _: () = assert!(PROOF_LEN == 1320);

/// Whether this target links and runs the formally verified `vrf_verify` assembly.
pub const USING_PROVED_ASM: bool = cfg!(proved_vrf_asm);

/// Outcome of checking raw C-ABI pointer/length arguments and verifying a leanVRF proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RawVerifyResult {
    /// Both pointers were non-null and both lengths matched, and the proof verified. The caller
    /// supplies readability and lifetime under the safety contract of [`verify_raw`].
    Valid,
    /// Both pointers were non-null and both lengths matched, and the proof did not verify. The
    /// caller supplies readability and lifetime under the safety contract of [`verify_raw`].
    InvalidProof,
    /// The public key pointer was null with a non-zero length.
    PkNull,
    /// The public key length was not `PUBLIC_KEY_LEN` (40 bytes).
    PkLen,
    /// The proof pointer was null with a non-zero length.
    ProofNull,
    /// The proof length was not `PROOF_LEN` (1320 bytes).
    ProofLen,
}

#[cfg(proved_vrf_asm)]
unsafe extern "C" {
    #[link_name = "__eth_vrf_proved_vrf_verify_checked"]
    fn vrf_verify_checked(
        pk: *const u8,
        pk_len: usize,
        slot: u64,
        proof: *const u8,
        proof_len: usize,
    ) -> i32;
}

/// Verifies a leanVRF proof over raw public key bytes, a 64-bit slot, and raw proof bytes.
///
/// On Linux (`x86_64` and `aarch64`), this calls the formally verified `vrf_verify_checked`
/// wrapper, which requires at least `2576` bytes of stack below the entry stack pointer on
/// x86-64 (`16 + 2560`) and `2160` bytes on `AArch64` (`16 + 2144`).
#[must_use]
pub fn verify_bytes(pk: &[u8; PUBLIC_KEY_LEN], slot: u64, proof: &[u8; PROOF_LEN]) -> bool {
    #[cfg(proved_vrf_asm)]
    {
        // SAFETY: `pk` and `proof` are non-null pointers to 40 and 1320 readable bytes
        // respectively. `vrf_verify_checked` requires at least 2576 bytes of stack on x86-64
        // (`16 + 2560`) and 2160 bytes on AArch64 (`16 + 2144`); standard OS thread stacks
        // provide megabytes with a guard page (callers on tiny custom stacks without a guard page
        // must reserve that much). `vrf_verify_checked` returns `0` on valid proofs and `1` on
        // invalid ones.
        unsafe { vrf_verify_checked(pk.as_ptr(), PUBLIC_KEY_LEN, slot, proof.as_ptr(), PROOF_LEN) == 0 }
    }
    #[cfg(not(proved_vrf_asm))]
    {
        eth_xmss_vrf::vrf::verify_bytes(pk, slot, proof).is_ok()
    }
}

/// Verifies a leanVRF proof and returns its 40-byte output, using the formally verified assembly
/// on Linux (`x86_64` and `aarch64`) and falling back to pure Rust on other targets.
///
/// # Errors
///
/// Fails with [`Error::VrfVerificationFailed`] naming `slot` when invalid.
pub fn verify(public_key: &PublicKey, slot: u64, proof: &Proof) -> Result<Output, Error> {
    if verify_bytes(&public_key.to_bytes(), slot, &proof.to_bytes()) {
        Ok(proof.output())
    } else {
        Err(Error::VrfVerificationFailed { slot })
    }
}

/// Checks raw C-ABI pointer/length arguments and verifies a leanVRF proof via the
/// formally verified `vrf_verify_checked` wrapper on Linux (`x86_64` and `aarch64`).
///
/// # Safety
/// When `pk_len == 40`, `proof_len == 1320`, and both pointers are non-null, `pk` and `proof`
/// must point to 40 and 1320 readable bytes respectively, which stay unchanged until the call
/// returns (no other thread writes them), on every target. Otherwise the input pointers are never
/// dereferenced.
///
/// On Linux the caller must also provide at least `2576` bytes of stack below the entry stack
/// pointer on x86-64 (`16 + 2560`) and `2160` bytes on `AArch64` (`16 + 2144`), and each of the
/// two buffers, as the proof of the Linux verifier assumes besides their being unchanged:
/// - does not wrap around the end of the address space;
/// - does not overlap that stack region below the entry stack pointer.
#[must_use]
pub unsafe fn verify_raw(
    pk: *const u8,
    pk_len: usize,
    slot: u64,
    proof: *const u8,
    proof_len: usize,
) -> RawVerifyResult {
    #[cfg(proved_vrf_asm)]
    {
        // SAFETY: `vrf_verify_checked` dereferences the pointers only after its own null and
        // length checks pass; then the `# Safety` contract of this function makes them point
        // to readable buffers of those lengths that stay unchanged, provides the stack it
        // needs and upholds the two other premises of its proof.
        RawVerifyResult::from_code(unsafe { vrf_verify_checked(pk, pk_len, slot, proof, proof_len) })
    }
    #[cfg(not(proved_vrf_asm))]
    {
        // SAFETY: the `# Safety` contract of this function is `verify_raw_rust`'s.
        unsafe { verify_raw_rust(pk, pk_len, slot, proof, proof_len) }
    }
}

#[cfg(proved_vrf_asm)]
impl RawVerifyResult {
    fn from_code(code: i32) -> Self {
        match code {
            0 => Self::Valid,
            1 => Self::InvalidProof,
            2 => Self::PkNull,
            3 => Self::PkLen,
            4 => Self::ProofNull,
            5 => Self::ProofLen,
            other => panic!("unexpected vrf_verify_checked status code: {other}"),
        }
    }
}

#[cfg(not(proved_vrf_asm))]
unsafe fn verify_raw_rust(
    pk: *const u8,
    pk_len: usize,
    slot: u64,
    proof: *const u8,
    proof_len: usize,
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
            proof.is_null(),
            proof_len,
            PROOF_LEN,
            RawVerifyResult::ProofNull,
            RawVerifyResult::ProofLen,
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
    let (pk, proof) = unsafe {
        (
            &*pk.cast::<[u8; PUBLIC_KEY_LEN]>(),
            &*proof.cast::<[u8; PROOF_LEN]>(),
        )
    };
    if verify_bytes(pk, slot, proof) {
        RawVerifyResult::Valid
    } else {
        RawVerifyResult::InvalidProof
    }
}
