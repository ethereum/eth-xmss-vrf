namespace Ethereum.PostQuantum.Xmss;

/// <summary>
/// A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
/// different messages at the same leaf index. Dispose promptly to release its native allocation.
/// </summary>
public sealed unsafe class XmssSecretKey : IDisposable
{
    private readonly XmssKeyHandle _handle;

    private XmssSecretKey(XmssKeyHandle handle) => _handle = handle;

    /// <summary>Generates a full key from fresh randomness. Slow: keep its cache.</summary>
    public static XmssSecretKey Generate() => new(Native.Created(Native.XmssGenerate(out XmssKeyHandle handle), handle));

    /// <summary>Derives a full key from its 32-byte seed.</summary>
    public static XmssSecretKey FromSeed(ReadOnlySpan<byte> seed)
    {
        Native.RequireLength(seed, LeanXmss.SeedLength, nameof(seed));
        return FromBytes(seed);
    }

    /// <summary>A key with leaf indices 0 to 2^b - 1 only, for testnets. Never use one seed with two values of b.</summary>
    public static XmssSecretKey FromSeedPruned(ReadOnlySpan<byte> seed, uint b)
    {
        Native.RequireLength(seed, LeanXmss.SeedLength, nameof(seed));
        fixed (byte* data = seed)
        {
            return new(Native.Created(Native.XmssFromSeedPruned(data, (nuint)seed.Length, b, out XmssKeyHandle handle), handle));
        }
    }

    /// <summary>Builds the full key from its 32-byte seed.</summary>
    public static XmssSecretKey FromBytes(ReadOnlySpan<byte> bytes)
    {
        fixed (byte* data = bytes)
        {
            return new(Native.Created(Native.XmssFromBytes(data, (nuint)bytes.Length, out XmssKeyHandle handle), handle));
        }
    }

    /// <summary>Loads a key from its 32-byte seed, authentic 40-byte public key, and tree cache.</summary>
    public static XmssSecretKey FromCacheBytes(ReadOnlySpan<byte> seed, ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> cache)
    {
        Native.RequireLength(seed, LeanXmss.SeedLength, nameof(seed));
        Native.RequireLength(publicKey, LeanXmss.PublicKeyLength, nameof(publicKey));
        fixed (byte* seedPointer = seed)
        fixed (byte* publicKeyPointer = publicKey)
        fixed (byte* cachePointer = cache)
        {
            int status = Native.XmssFromCacheBytes(
                seedPointer, (nuint)seed.Length,
                publicKeyPointer, (nuint)publicKey.Length,
                cachePointer, (nuint)cache.Length,
                out XmssKeyHandle handle);
            return new(Native.Created(status, handle));
        }
    }

    /// <summary>Returns the 32-byte secret seed.</summary>
    public byte[] ToBytes() => Native.Take(Native.XmssToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the key's cache (no secrets).</summary>
    public byte[] CacheToBytes() => Native.Take(Native.XmssCacheToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the 40-byte public key.</summary>
    public byte[] GetPublicKey() => Native.Take(Native.XmssPublicKey(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the first and last leaf indices the key signs at: 0 and 2^b - 1.</summary>
    public (uint First, uint Last) GetLeafIndices()
    {
        Native.Check(Native.XmssLeafIndices(_handle, out uint first, out uint last));
        return (first, last);
    }

    /// <summary>Signs a 40-byte message at a leaf index, returning a 2264-byte signature.</summary>
    public byte[] Sign(ReadOnlySpan<byte> message, uint leafIndex)
    {
        Native.RequireLength(message, LeanXmss.MessageLength, nameof(message));
        fixed (byte* data = message)
        {
            return Native.Take(Native.XmssSign(_handle, data, (nuint)message.Length, leafIndex, out Native.Buffer buffer), buffer);
        }
    }

    /// <inheritdoc/>
    public void Dispose() => _handle.Dispose();
}
