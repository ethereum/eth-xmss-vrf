package org.ethereum.ethxmssvrf;

import java.lang.foreign.MemorySegment;
import java.util.Objects;

/**
 * A leanVRF secret key over a range of unsigned 32-bit slots (the whole tree unless pruned).
 * Close it promptly to release its native allocation.
 */
public final class VrfSecretKey implements AutoCloseable {
    /** Inclusive range {@code [first, last]} of unsigned 32-bit slots covered by this key. */
    public record SlotRange(long first, long last) {}

    private final NativeHandle handle;
    private final SlotRange slotRange;

    private VrfSecretKey(MemorySegment pointer) {
        handle = new NativeHandle(pointer, Native::vrfDestroyKey);
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            slotRange = Native.vrfSlots(borrowed.pointer());
        } catch (RuntimeException | Error err) {
            handle.close();
            throw err;
        }
    }

    public static VrfSecretKey generate() {
        return new VrfSecretKey(Native.vrfGenerate());
    }

    public static VrfSecretKey fromSeed(byte[] seed) {
        return new VrfSecretKey(Native.vrfFromBytes(Native.requireLength(seed, Native.SEED_LENGTH, "seed")));
    }

    public static VrfSecretKey fromSeedPruned(byte[] seed, long first, long last) {
        return new VrfSecretKey(Native.vrfFromSeedPruned(
            Native.requireLength(seed, Native.SEED_LENGTH, "seed"), first, last));
    }

    /** Alias of {@link #fromSeed(byte[])}. */
    public static VrfSecretKey fromBytes(byte[] bytes) {
        return fromSeed(bytes);
    }

    public static VrfSecretKey fromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        Native.requireLength(seed, Native.SEED_LENGTH, "seed");
        Native.requireLength(publicKey, Native.VRF_PUBLIC_KEY_LENGTH, "publicKey");
        return new VrfSecretKey(Native.vrfFromCacheBytes(seed, publicKey, Objects.requireNonNull(cache, "cache")));
    }

    public byte[] toBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfToBytes(borrowed.pointer());
        }
    }

    public byte[] cacheToBytes() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfCacheToBytes(borrowed.pointer());
        }
    }

    public byte[] publicKey() {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfPublicKey(borrowed.pointer());
        }
    }

    public SlotRange slots() {
        return slotRange;
    }

    public long firstSlot() {
        return slotRange.first();
    }

    public long lastSlot() {
        return slotRange.last();
    }

    public byte[] prove(long slot) {
        try (NativeHandle.Borrow borrowed = handle.borrow()) {
            return Native.vrfProve(borrowed.pointer(), slot);
        }
    }

    @Override
    public void close() {
        handle.close();
    }
}
