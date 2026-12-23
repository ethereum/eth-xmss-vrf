namespace Ethereum.LeanXmss;

/// <summary>Entry points for leanXMSS verification and protocol metadata.</summary>
public static unsafe class Xmss
{
    /// <summary>Byte length of a leanXMSS public key.</summary>
    public const int PublicKeyLength = 40;

    /// <summary>Byte length of a message signed by leanXMSS.</summary>
    public const int MessageLength = 40;

    /// <summary>Byte length of a leanXMSS secret seed.</summary>
    public const int SeedLength = 32;

    /// <summary>Byte length of an encoded leanXMSS signature.</summary>
    public const int SignatureLength = 2264;

    /// <summary>Wire-format protocol version.</summary>
    public static uint ProtocolVersion => Native.ProtocolVersion();

    /// <summary>
    /// Returns whether the 2264-byte leanXMSS signature is valid for the public key and message.
    /// </summary>
    /// <exception cref="ArgumentException">Thrown when any argument has the wrong byte length.</exception>
    public static bool Verify(ReadOnlySpan<byte> publicKey, ReadOnlySpan<byte> message, ReadOnlySpan<byte> signature)
    {
        Native.RequireLength(publicKey, PublicKeyLength, nameof(publicKey));
        Native.RequireLength(message, MessageLength, nameof(message));
        Native.RequireLength(signature, SignatureLength, nameof(signature));
        fixed (byte* pkPtr = publicKey)
        fixed (byte* msgPtr = message)
        fixed (byte* sigPtr = signature)
        {
            return Native.VerifyStatus(Native.Verify(
                pkPtr, (nuint)publicKey.Length,
                msgPtr, (nuint)message.Length,
                sigPtr, (nuint)signature.Length));
        }
    }
}
