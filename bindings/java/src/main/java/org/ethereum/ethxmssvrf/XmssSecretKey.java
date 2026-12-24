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

    public static XmssSecretKey generate() {
        return new XmssSecretKey(Native.xmssGenerate());
    }

    public static XmssSecretKey fromSeed(byte[] seed) {
        return new XmssSecretKey(Native.xmssFromBytes(Native.requireLength(seed, Native.SEED_LENGTH, "seed")));
    }

    public static XmssSecretKey fromSeedPruned(byte[] seed, long b) {
        return new XmssSecretKey(Native.xmssFromSeedPruned(Native.requireLength(seed, Native.SEED_LENGTH, "seed"), b));
    }

    /** Alias of {@link #fromSeed(byte[])}. */
    public static XmssSecretKey fromBytes(byte[] bytes) {
        return fromSeed(bytes);
    }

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
