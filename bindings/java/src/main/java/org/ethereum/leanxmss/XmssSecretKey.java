package org.ethereum.leanxmss;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
 * different messages at the same leaf index. Close it promptly to release its native allocation.
 */
public final class XmssSecretKey implements AutoCloseable {
    private final NativeHandle handle;

    private XmssSecretKey(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::destroyKey);
    }

    public static XmssSecretKey generate() {
        return new XmssSecretKey(Native.generate());
    }

    public static XmssSecretKey fromSeed(byte[] seed) {
        return new XmssSecretKey(Native.fromBytes(Native.requireLength(seed, Native.SEED_LENGTH, "seed")));
    }

    public static XmssSecretKey fromSeedPruned(byte[] seed, long b) {
        return new XmssSecretKey(Native.fromSeedPruned(Native.requireLength(seed, Native.SEED_LENGTH, "seed"), b));
    }

    public static XmssSecretKey fromBytes(byte[] bytes) {
        return new XmssSecretKey(Native.fromBytes(Objects.requireNonNull(bytes, "bytes")));
    }

    public static XmssSecretKey fromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        Native.requireLength(seed, Native.SEED_LENGTH, "seed");
        Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey");
        return new XmssSecretKey(Native.fromCacheBytes(seed, publicKey, Objects.requireNonNull(cache, "cache")));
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

    public long firstLeafIndex() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.leafIndices(borrowed.pointer())[0];
        }
    }

    public long lastLeafIndex() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.leafIndices(borrowed.pointer())[1];
        }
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
