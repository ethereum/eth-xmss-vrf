using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;

namespace Ethereum.LeanXmss;

/// <summary>All P/Invoke is confined here; public types never expose native addresses.</summary>
internal static unsafe partial class Native
{
    private const string NativePathVariable = "LEAN_XMSS_NATIVE_PATH";
    private const string Library = "lean_xmss_native";
    private const int Ok = 0;
    private const int CheckedError = 1;
    private const int InvalidSignature = 3;

    [StructLayout(LayoutKind.Sequential)]
    internal struct Buffer
    {
        public byte* Data;
        public nuint Length;
    }

    static Native()
    {
        NativeLibrary.SetDllImportResolver(typeof(Native).Assembly, Resolve);
        AbiMarker();
    }

    [LibraryImport(Library, EntryPoint = "lxmss_abi_1")]
    private static partial void AbiMarker();

    private static nint Resolve(string name, Assembly assembly, DllImportSearchPath? searchPath)
    {
        if (name != Library)
        {
            return 0;
        }
        string? path = Environment.GetEnvironmentVariable(NativePathVariable);
        return string.IsNullOrEmpty(path) ? 0 : NativeLibrary.Load(Path.GetFullPath(path));
    }

    [LibraryImport(Library, EntryPoint = "lxmss_last_error")]
    private static partial int LastError(out Buffer output);

    [LibraryImport(Library, EntryPoint = "lxmss_buffer_free")]
    private static partial void BufferFree(byte* data, nuint length);

    [LibraryImport(Library, EntryPoint = "lxmss_protocol_version")]
    internal static partial uint ProtocolVersion();

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_generate")]
    internal static partial int Generate(out SecretKeyHandle output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_from_bytes")]
    internal static partial int FromBytes(byte* data, nuint length, out SecretKeyHandle output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_from_seed_pruned")]
    internal static partial int FromSeedPruned(byte* seed, nuint seedLength, uint b, out SecretKeyHandle output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_to_bytes")]
    internal static partial int ToBytes(SecretKeyHandle key, out Buffer output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_cache_to_bytes")]
    internal static partial int CacheToBytes(SecretKeyHandle key, out Buffer output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_from_cache_bytes")]
    internal static partial int FromCacheBytes(
        byte* seed, nuint seedLength, byte* publicKey, nuint publicKeyLength, byte* cache, nuint cacheLength, out SecretKeyHandle output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_public_key")]
    internal static partial int PublicKey(SecretKeyHandle key, out Buffer output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_leaf_indices")]
    internal static partial int LeafIndices(SecretKeyHandle key, out uint first, out uint last);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_sign")]
    internal static partial int Sign(SecretKeyHandle key, byte* message, nuint messageLength, uint leafIndex, out Buffer output);

    [LibraryImport(Library, EntryPoint = "lxmss_secret_key_destroy")]
    internal static partial void Destroy(nint key);

    [LibraryImport(Library, EntryPoint = "lxmss_verify")]
    internal static partial int Verify(byte* publicKey, nuint publicKeyLength, byte* message, nuint messageLength, byte* signature, nuint signatureLength);

    internal static void RequireLength(ReadOnlySpan<byte> bytes, int expected, string name)
    {
        if (bytes.Length != expected)
        {
            throw new ArgumentException($"{name} must be exactly {expected} bytes, got {bytes.Length}", name);
        }
    }

    internal static void Check(int status)
    {
        if (status != Ok)
        {
            throw StatusException(status);
        }
    }

    private static Exception StatusException(int status)
    {
        string message = ReadLastError(status);
        return status == CheckedError
            ? new LeanXmssException(message)
            : new InvalidOperationException(message);
    }

    internal static bool VerifyStatus(int status)
    {
        if (status == Ok)
        {
            return true;
        }
        if (status == InvalidSignature)
        {
            return false;
        }
        throw StatusException(status);
    }

    internal static T Created<T>(int status, T handle) where T : SafeHandle
    {
        if (status == Ok)
        {
            if (handle.IsInvalid)
            {
                handle.Dispose();
                throw new LeanXmssException("native operation returned an invalid handle");
            }
            return handle;
        }
        handle.Dispose();
        throw StatusException(status);
    }

    internal static byte[] Take(int status, Buffer buffer)
    {
        Check(status);
        return TakeBuffer(buffer);
    }

    private static string ReadLastError(int status)
    {
        if (LastError(out Buffer buffer) == Ok)
        {
            byte[] bytes = TakeBuffer(buffer);
            if (bytes.Length > 0)
            {
                return Encoding.UTF8.GetString(bytes);
            }
        }
        return $"native lean-xmss operation failed with status {status}";
    }

    private static byte[] TakeBuffer(Buffer buffer)
    {
        try
        {
            if (buffer.Length == 0)
            {
                return [];
            }
            if (buffer.Data == null)
            {
                throw new LeanXmssException($"native operation returned a null buffer with non-zero length {buffer.Length}");
            }
            if (buffer.Length > (nuint)Array.MaxLength)
            {
                throw new LeanXmssException($"native buffer length {buffer.Length} exceeds maximum array size");
            }
            return new ReadOnlySpan<byte>(buffer.Data, (int)buffer.Length).ToArray();
        }
        finally
        {
            if (buffer.Data != null && buffer.Length != 0)
            {
                BufferFree(buffer.Data, buffer.Length);
            }
        }
    }
}
