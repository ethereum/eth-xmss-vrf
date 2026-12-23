package org.ethereum.leanxmss;

/** A checked native validation or cryptographic error from lean-xmss. */
public final class LeanXmssException extends RuntimeException {
    LeanXmssException(String message) {
        super(message);
    }
}
