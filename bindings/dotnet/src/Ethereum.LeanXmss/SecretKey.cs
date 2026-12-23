namespace Ethereum.LeanXmss;

/// <summary>
/// A stateful leanXMSS secret key that signs at unsigned 32-bit leaf indices. Never sign two
/// different messages at the same leaf index. Dispose promptly to release its native allocation.
/// </summary>
public sealed unsafe class SecretKey : IDisposable
{
    private readonly SecretKeyHandle _handle;

    private SecretKey(SecretKeyHandle handle) => _handle = handle;

    /// <summary>Generates a full key from fresh randomness. Slow: keep its cache.</summary>
    public static SecretKey Generate() => new(Native.Created(Native.Generate(out SecretKeyHandle handle), handle));

    /// <summary>Derives a full key from its 32-byte seed.</summary>
    public static SecretKey FromSeed(ReadOnlySpan<byte> seed)
    {
        Native.RequireLength(seed, Xmss.SeedLength, nameof(seed));
        fixed (byte* data = seed)
        {
            return new(Native.Created(Native.FromBytes(data, (nuint)seed.Length, out SecretKeyHandle handle), handle));
        }
    }

    /// <summary>A key with leaf indices 0 to 2^b - 1 only, for testnets. Never use one seed with two values of b.</summary>
    public static SecretKey FromSeedPruned(ReadOnlySpan<byte> seed, uint b)
    {
        Native.RequireLength(seed, Xmss.SeedLength, nameof(seed));
        fixed (byte* data = seed)
        {
            return new(Native.Created(Native.FromSeedPruned(data, (nuint)seed.Length, b, out SecretKeyHandle handle), handle));
        }
    }

    /// <summary>Builds the full key from its 32-byte seed (alias of <see cref="FromSeed"/>).</summary>
    public static SecretKey FromBytes(ReadOnlySpan<byte> bytes) => FromSeed(bytes);

    /// <summary>Loads a key from its 32-byte seed, authentic 40-byte public key, and tree cache.</summary>
    public static SecretKey FromCacheBytes(ReadOnlySpan<byte> seed, ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> cache)
    {
        Native.RequireLength(seed, Xmss.SeedLength, nameof(seed));
        Native.RequireLength(publicKey, Xmss.PublicKeyLength, nameof(publicKey));
        fixed (byte* seedPointer = seed)
        fixed (byte* publicKeyPointer = publicKey)
        fixed (byte* cachePointer = cache)
        {
            int status = Native.FromCacheBytes(
                seedPointer, (nuint)seed.Length,
                publicKeyPointer, (nuint)publicKey.Length,
                cachePointer, (nuint)cache.Length,
                out SecretKeyHandle handle);
            return new(Native.Created(status, handle));
        }
    }

    /// <summary>Returns the 32-byte secret seed.</summary>
    public byte[] ToBytes() => Native.Take(Native.ToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the key's cache (no secrets).</summary>
    public byte[] CacheToBytes() => Native.Take(Native.CacheToBytes(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the 40-byte public key.</summary>
    public byte[] GetPublicKey() => Native.Take(Native.PublicKey(_handle, out Native.Buffer buffer), buffer);

    /// <summary>Returns the first and last leaf indices the key signs at: 0 and 2^b - 1.</summary>
    public (uint First, uint Last) GetLeafIndices()
    {
        Native.Check(Native.LeafIndices(_handle, out uint first, out uint last));
        return (first, last);
    }

    /// <summary>Signs a 40-byte message at a leaf index, returning a 2264-byte signature.</summary>
    public byte[] Sign(ReadOnlySpan<byte> message, uint leafIndex)
    {
        Native.RequireLength(message, Xmss.MessageLength, nameof(message));
        fixed (byte* data = message)
        {
            return Native.Take(Native.Sign(_handle, data, (nuint)message.Length, leafIndex, out Native.Buffer buffer), buffer);
        }
    }

    /// <inheritdoc/>
    public void Dispose() => _handle.Dispose();
}
