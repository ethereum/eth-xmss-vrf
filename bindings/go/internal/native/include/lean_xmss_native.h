/*
 * Internal ABI between managed-language wrappers and the Rust implementation.
 *
 * It is not a supported public C API. Every non-empty input range must point to readable
 * memory. Every output pointer must be writable and aligned for its type.
 * Handles are opaque and must be destroyed exactly once with their matching destroy function.
 * Buffers returned through lxmss_buffer must be released with lxmss_buffer_free exactly once, which
 * zeroes them first, best effort: a secret key's bytes are its seed.
 *
 * Public keys and messages are 40 bytes. Secret keys are their 32-byte seed.
 * leanXMSS signatures are 2264 bytes, their leaf index (4 bytes, big-endian) first.
 */
#ifndef LEAN_XMSS_NATIVE_H
#define LEAN_XMSS_NATIVE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/*
 * The ABI revision marker: a no-op whose name carries the revision. A binding references it at load
 * or link time, so a library of another revision fails there instead of reading or writing past a
 * buffer. Bump it (rename it here, in lxmss_abi_N's definition and in every binding) whenever a
 * record's layout or a function's signature changes.
 */
void lxmss_abi_1(void);

typedef struct { uint8_t *data; size_t len; } lxmss_buffer;
typedef struct lxmss_secret_key lxmss_secret_key;

/*
 * Status codes returned by fallible functions:
 *   0 = success
 *   1 = checked error (invalid argument, bad pruning/cache/leaf index; see lxmss_last_error)
 *   2 = Rust caught a panic (see lxmss_last_error)
 *   3 = invalid signature (lxmss_verify only, when all arguments had valid pointers and lengths)
 */
int32_t lxmss_last_error(lxmss_buffer *out);
void lxmss_buffer_free(uint8_t *data, size_t len);

/* Signatures are compatible only between builds with the same protocol version. */
uint32_t lxmss_protocol_version(void);

/* The full key. Slow: it hashes all 2^32 one-time keys, so keep its cache. */
int32_t lxmss_secret_key_generate(lxmss_secret_key **out);
/* The full key from its 32-byte seed. Restore a pruned key with lxmss_secret_key_from_seed_pruned or from its cache. */
int32_t lxmss_secret_key_from_bytes(const uint8_t *data, size_t len, lxmss_secret_key **out);
/* A key with the leaf indices [0, 2^b - 1] only, for testnets. Never use one seed with two values of b. Fails if b > 32. */
int32_t lxmss_secret_key_from_seed_pruned(const uint8_t *seed, size_t seed_len, uint32_t b, lxmss_secret_key **out);
/* The key's 32-byte seed alone, whatever its b. */
int32_t lxmss_secret_key_to_bytes(const lxmss_secret_key *key, lxmss_buffer *out);
/*
 * A key's cache, without any secret: its range, then the lowest level of its tree it stores. And a key,
 * pruned or not, loaded from its seed, its 40-byte public key and those bytes in place of building the tree.
 * Loading checks the cache against the public key, and fails for any bytes that are not this key's cache.
 * The public key must be authentic, never a copy stored beside the cache: nothing ties its root to the seed,
 * and a forged root and cache make the key sign again at a one-time key it already used.
 */
int32_t lxmss_secret_key_cache_to_bytes(const lxmss_secret_key *key, lxmss_buffer *out);
int32_t lxmss_secret_key_from_cache_bytes(const uint8_t *seed, size_t seed_len, const uint8_t *public_key, size_t public_key_len, const uint8_t *cache, size_t cache_len, lxmss_secret_key **out);
int32_t lxmss_secret_key_public_key(const lxmss_secret_key *key, lxmss_buffer *out);
/* The leaf indices the key signs at, both ends included: 0 to 2^b - 1. */
int32_t lxmss_secret_key_leaf_indices(const lxmss_secret_key *key, uint32_t *first, uint32_t *last);
/* The signature's 2264 bytes, which start with leaf_index. Fails for a leaf index outside the range. */
int32_t lxmss_secret_key_sign(const lxmss_secret_key *key, const uint8_t *message, size_t message_len, uint32_t leaf_index, lxmss_buffer *out);
void lxmss_secret_key_destroy(lxmss_secret_key *key);

/*
 * Returns 0 when the signature verifies, 3 (with lxmss_last_error set) when the signature does not
 * verify, 1 (with lxmss_last_error set) when an input is null or of the wrong length, and 2 when
 * Rust caught a panic.
 *
 * On Linux x86-64 and AArch64 the call runs the proved leanXMSS verifier, whose proof assumes
 * three premises that the caller must uphold. Each of the three input buffers stays unchanged until
 * the call returns (no other thread writes it), does not wrap around the end of the address space,
 * and does not overlap the stack that the call uses below the caller's stack pointer.
 *
 * There the proved wrapper uses wrapperStackSize bytes of stack below its entry stack pointer:
 * 7344 on x86-64 and 7216 on AArch64. A caller on a custom stack reserves that, plus on x86-64
 * the 8-byte return address slot, plus headroom for its own frames and this library's Rust frames
 * between the call and the wrapper.
 */
int32_t lxmss_verify(const uint8_t *public_key, size_t public_key_len, const uint8_t *message, size_t message_len, const uint8_t *signature, size_t signature_len);

#ifdef __cplusplus
}
#endif

#endif
