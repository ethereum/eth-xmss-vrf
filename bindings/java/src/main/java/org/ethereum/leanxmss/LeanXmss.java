package org.ethereum.leanxmss;

/** Entry points for leanXMSS signature verification and protocol metadata. */
public final class LeanXmss {
    public static final int PUBLIC_KEY_LENGTH = Native.PUBLIC_KEY_LENGTH;
    public static final int MESSAGE_LENGTH = Native.MESSAGE_LENGTH;
    public static final int SEED_LENGTH = Native.SEED_LENGTH;
    public static final int SIGNATURE_LENGTH = Native.SIGNATURE_LENGTH;

    private LeanXmss() {}

    /** Wire-format protocol version. */
    public static int protocolVersion() {
        return Native.protocolVersion();
    }

    /**
     * Returns whether the 2264-byte leanXMSS signature is valid for the public key and message.
     *
     * @throws IllegalArgumentException if any argument is null or has the wrong byte length
     */
    public static boolean verify(byte[] publicKey, byte[] message, byte[] signature) {
        return Native.verify(
            Native.requireLength(publicKey, Native.PUBLIC_KEY_LENGTH, "publicKey"),
            Native.requireLength(message, Native.MESSAGE_LENGTH, "message"),
            Native.requireLength(signature, Native.SIGNATURE_LENGTH, "signature"));
    }
}
