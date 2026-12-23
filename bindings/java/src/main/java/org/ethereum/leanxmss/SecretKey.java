package org.ethereum.leanxmss;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
 * different messages at the same leaf index. Close it promptly to release its native allocation.
 */
public final class SecretKey implements AutoCloseable {
    /** Inclusive range {@code [first, last]} of unsigned 32-bit leaf indices a key signs at. */
    public record LeafRange(long first, long last) {}

    private final NativeHandle handle;
    private final LeafRange leafRange;

    private SecretKey(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyKey);
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            leafRange = Native.leafIndices(borrowed.pointer());
        } catch (RuntimeException | Error err) {
            handle.close();
            throw err;
        }
    }

    public static SecretKey generate() {
        return new SecretKey(Native.generate());
    }

    public static SecretKey fromSeed(byte[] seed) {
        return new SecretKey(Native.fromBytes(Native.requireLength(seed, Native.SEED_LENGTH, "seed")));
    }

    public static SecretKey fromSeedPruned(byte[] seed, long b) {
        return new SecretKey(Native.fromSeedPruned(Native.requireLength(seed, Native.SEED_LENGTH, "seed"), b));
    }

    /** Alias of {@link #fromSeed(byte[])}. */
    public static SecretKey fromBytes(byte[] bytes) {
        return fromSeed(bytes);
    }

    public static SecretKey fromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        Native.requireLength(seed, Native.SEED_LENGTH, "seed");
        Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey");
        return new SecretKey(Native.fromCacheBytes(seed, publicKey, Objects.requireNonNull(cache, "cache")));
    }

    public byte[] toBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.toBytes(borrowed.pointer());
        }
    }

    public byte[] cacheToBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.cacheToBytes(borrowed.pointer());
        }
    }

    public byte[] publicKey() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.publicKey(borrowed.pointer());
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
        Native.requireLength(message, Native.MESSAGE_LENGTH, "message");
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.sign(borrowed.pointer(), message, leafIndex);
        }
    }

    @Override
    public void close() {
        handle.close();
    }
}
