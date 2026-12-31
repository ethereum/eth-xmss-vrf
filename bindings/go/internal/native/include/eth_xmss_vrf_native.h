/*
 * Internal ABI between managed-language wrappers and the Rust `eth-xmss-vrf` implementation.
 *
 * It is not a supported public C API. Every non-empty input range must point to readable,
 * immutable memory contained within a single live allocation for the duration of the call (no
 * other thread may mutate it concurrently). Every output pointer must be writable, aligned for
 * its type, and non-aliasing with input buffers. Handles are opaque, must not be destroyed
 * concurrently with any in-flight call using them, and must be destroyed exactly once with their
 * matching destroy function.
 * Buffers returned through exv_buffer must be released with exv_buffer_free exactly once, which
 * zeroes them first, best effort: a secret key's bytes are its seed.
 *
 * XMSS: public keys and messages are 40 bytes; secret keys are 32-byte seeds; signatures are
 * 2264 bytes, their leaf index (4 bytes, big-endian) first.
 *
 * VRF: public keys (roots) and outputs are 40 bytes; secret keys are 32-byte seeds; proofs are
 * 1320 bytes (40-byte output followed by 32 x 40-byte siblings).
 */
#ifndef ETH_XMSS_VRF_NATIVE_H
#define ETH_XMSS_VRF_NATIVE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct { uint8_t *data; size_t len; } exv_buffer;
typedef struct exv_xmss_secret_key exv_xmss_secret_key;
typedef struct exv_vrf_secret_key exv_vrf_secret_key;

/*
 * Status codes returned by fallible functions:
 *   0 = success
 *   1 = checked error (invalid argument, bad log_lifetime/range/cache/slot; see exv_last_error)
 *   2 = Rust caught a panic (see exv_last_error)
 *   3 = invalid signature or VRF proof (exv_xmss_verify / exv_vrf_verify only)
 */
int32_t exv_last_error(exv_buffer *out);
void exv_buffer_free(uint8_t *data, size_t len);

/* -------------------------------------------------------------------------
 * leanXMSS
 * ------------------------------------------------------------------------- */

/* A key with leaf indices [0, 2^log_lifetime - 1] (log_lifetime = 32 for the full key). Never use one seed with two lifetimes. Fails if log_lifetime > 32. */
int32_t exv_xmss_secret_key_from_seed(const uint8_t *seed, size_t seed_len, uint32_t log_lifetime, exv_xmss_secret_key **out);
/* The key's 32-byte seed alone, whatever its log_lifetime. */
int32_t exv_xmss_secret_key_to_bytes(const exv_xmss_secret_key *key, exv_buffer *out);
/* Tree cache (no secrets) and reload from seed + authentic 40-byte public key + cache. */
int32_t exv_xmss_secret_key_cache_to_bytes(const exv_xmss_secret_key *key, exv_buffer *out);
int32_t exv_xmss_secret_key_from_cache_bytes(const uint8_t *seed, size_t seed_len, const uint8_t *public_key, size_t public_key_len, const uint8_t *cache, size_t cache_len, exv_xmss_secret_key **out);
int32_t exv_xmss_secret_key_public_key(const exv_xmss_secret_key *key, exv_buffer *out);
/* Inclusive leaf index range [first, last]: 0 to 2^log_lifetime - 1. */
int32_t exv_xmss_secret_key_leaf_indices(const exv_xmss_secret_key *key, uint32_t *first, uint32_t *last);
/* Pre-computes and caches the 2^13 bottom subtree containing leaf_index in memory (optional; sign
 * otherwise builds it lazily). Fails if leaf_index is outside the range. */
int32_t exv_xmss_secret_key_prepare_subtree(const exv_xmss_secret_key *key, uint32_t leaf_index);
/* 2264-byte signature starting with leaf_index. Fails if leaf_index is outside the range.
 * Caller-managed state: NEVER sign two different messages at the same leaf_index (caches do not
 * store signing history). */
int32_t exv_xmss_secret_key_sign(const exv_xmss_secret_key *key, const uint8_t *message, size_t message_len, uint32_t leaf_index, exv_buffer *out);
void exv_xmss_secret_key_destroy(exv_xmss_secret_key *key);

/*
 * Returns 0 when the signature verifies, 3 (with exv_last_error set) when invalid, 1 when an input
 * is null or has the wrong length, and 2 when Rust caught a panic.
 *
 * On Linux x86-64 and AArch64 the call runs the proved leanXMSS verifier, whose proof assumes
 * three premises that the caller must uphold. Each of the three input buffers stays unchanged until
 * the call returns (no other thread writes it), does not wrap around the end of the address space,
 * and does not overlap the stack that the call uses below the caller's stack pointer.
 *
 * There the proved verifier uses xmssStackSize bytes of stack below its entry stack pointer:
 * 3584 on x86-64 and 3456 on AArch64.
 */
int32_t exv_xmss_verify(const uint8_t *public_key, size_t public_key_len, const uint8_t *message, size_t message_len, const uint8_t *signature, size_t signature_len);

/* -------------------------------------------------------------------------
 * leanVRF
 * ------------------------------------------------------------------------- */

/* A VRF key over inclusive slots [first, last] (0..=UINT32_MAX for the full key). Never use one seed with two slot ranges. Fails if first > last. */
int32_t exv_vrf_secret_key_from_seed(const uint8_t *seed, size_t seed_len, uint32_t first, uint32_t last, exv_vrf_secret_key **out);
/* The key's 32-byte seed. */
int32_t exv_vrf_secret_key_to_bytes(const exv_vrf_secret_key *key, exv_buffer *out);
/* Tree cache (no secrets) and reload from seed + authentic 40-byte public key (root) + cache. */
int32_t exv_vrf_secret_key_cache_to_bytes(const exv_vrf_secret_key *key, exv_buffer *out);
int32_t exv_vrf_secret_key_from_cache_bytes(const uint8_t *seed, size_t seed_len, const uint8_t *public_key, size_t public_key_len, const uint8_t *cache, size_t cache_len, exv_vrf_secret_key **out);
/* The 40-byte VRF public key (Merkle root). */
int32_t exv_vrf_secret_key_public_key(const exv_vrf_secret_key *key, exv_buffer *out);
/* Inclusive slot range [first, last]. */
int32_t exv_vrf_secret_key_slots(const exv_vrf_secret_key *key, uint32_t *first, uint32_t *last);
/* 1320-byte VRF proof (40-byte output followed by 32 siblings). Fails if slot is outside the range. */
int32_t exv_vrf_secret_key_prove(const exv_vrf_secret_key *key, uint32_t slot, exv_buffer *out);
void exv_vrf_secret_key_destroy(exv_vrf_secret_key *key);

/*
 * Returns 0 when the proof opens `slot` under `public_key`, 3 when invalid, 1 on bad pointers or
 * lengths, and 2 on panic. The 40-byte VRF output is the first 40 bytes of `proof`.
 *
 * On Linux x86-64 and AArch64 the call runs the proved leanVRF verifier, whose proof assumes
 * three premises that the caller must uphold. Each of the two input buffers stays unchanged until
 * the call returns (no other thread writes it), does not wrap around the end of the address space,
 * and does not overlap the stack that the call uses below the caller's stack pointer.
 *
 * There the proved entry uses vrfStackSize bytes of stack below its entry stack pointer:
 * 912 on x86-64 and 816 on AArch64.
 */
int32_t exv_vrf_verify(const uint8_t *public_key, size_t public_key_len, uint64_t slot, const uint8_t *proof, size_t proof_len);

#ifdef __cplusplus
}
#endif

#endif
