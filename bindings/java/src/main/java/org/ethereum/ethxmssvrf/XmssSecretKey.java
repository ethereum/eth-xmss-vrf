package org.ethereum.ethxmssvrf;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
 * different messages at the same leaf index. Close it promptly to release its native allocation.
 */
public final class XmssSecretKey implements AutoCloseable {
    /** Inclusive range {@code [first, last]} of unsigned 32-bit leaf indices a key signs at. */
    public record LeafRange(long first, long last) {}

    private final NativeHandle handle;
    private final LeafRange leafRange;

    private XmssSecretKey(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::xmssDestroyKey);
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            leafRange = Native.xmssLeafIndices(borrowed.pointer());
        } catch (RuntimeException | Error err) {
            handle.close();
            throw err;
        }
    }

    public static XmssSecretKey fromSeed(byte[] seed, int logLifetime) {
        return new XmssSecretKey(Native.xmssFromSeed(
            Native.requireLength(seed, Native.SEED_LENGTH, "seed"), logLifetime));
    }

    /**
     * Loads a key from its seed, authenticated public key, and cache. {@code publicKey} must come from
     * a trusted source: a forged public key with a matching cache could make the key reuse a
     * one-time key.
     */
    public static XmssSecretKey fromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        Native.requireLength(seed, Native.SEED_LENGTH, "seed");
        Native.requireLength(publicKey, Native.XMSS_PUBLIC_KEY_LENGTH, "publicKey");
        return new XmssSecretKey(Native.xmssFromCacheBytes(seed, publicKey, Objects.requireNonNull(cache, "cache")));
    }

    public byte[] toBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssToBytes(borrowed.pointer());
        }
    }

    public byte[] cacheToBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssCacheToBytes(borrowed.pointer());
        }
    }

    public byte[] publicKey() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssPublicKey(borrowed.pointer());
        }
    }

    public LeafRange leafIndices() {
        return leafRange;
    }

    public long firstLeafIndex() {
        return leafRange.first();
    }

    public long lastLeafIndex() {
        return leafRange.last();
    }

    /**
     * Pre-computes and caches the {@code 2^13} bottom subtree containing {@code leafIndex} in
     * memory. Optional: {@link #sign(byte[], long)} populates the cache lazily if this is never
     * called.
     */
    public void prepareSubtree(long leafIndex) {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            Native.xmssPrepareSubtree(borrowed.pointer(), leafIndex);
        }
    }

    public byte[] sign(byte[] message, long leafIndex) {
        Native.requireLength(message, Native.XMSS_MESSAGE_LENGTH, "message");
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.xmssSign(borrowed.pointer(), message, leafIndex);
        }
    }

    @Override
    public void close() {
        handle.close();
    }
}
