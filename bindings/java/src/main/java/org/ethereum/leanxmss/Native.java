package org.ethereum.leanxmss;

import java.io.IOException;
import java.io.InputStream;
import java.io.UncheckedIOException;
import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.Objects;

/**
 * All FFM interaction is confined here; public binding classes never expose native addresses.
 *
 * <p>Note: native error messages are stored in OS thread-local storage ({@code lxmss_last_error}).
 * On Java 25 virtual threads, if a virtual thread is rescheduled onto a different carrier OS thread
 * between a failed downcall and reading {@code lxmss_last_error}, the error text may fall back to a
 * generic status message; the failure status itself is unaffected.
 */
final class Native {
    static final int PUBLIC_KEY_LENGTH = 40;
    static final int MESSAGE_LENGTH = 40;
    static final int SEED_LENGTH = 32;
    static final int SIGNATURE_LENGTH = 2264;

    private static final int OK = 0;
    private static final int CHECKED_ERROR = 1;
    private static final int INVALID_SIGNATURE = 3;
    private static final long U32_MAX = 0xffff_ffffL;
    private static final Linker LINKER = Linker.nativeLinker();
    private static final ValueLayout.OfLong SIZE = sizeLayout();
    private static final MemoryLayout BUFFER = MemoryLayout.structLayout(ValueLayout.ADDRESS, SIZE);
    private static final Arena LIBRARY_ARENA = Arena.ofShared();
    private static final String NATIVE_PATH_PROPERTY = "lean.xmss.native.path";
    private static final SymbolLookup LIBRARY = loadLibrary();

    private static final FunctionDescriptor HANDLE_TO_BUFFER =
        FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS);
    private static final FunctionDescriptor BYTES_TO_HANDLE =
        FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS);
    private static final FunctionDescriptor DESTROY = FunctionDescriptor.ofVoid(ValueLayout.ADDRESS);
    private static final FunctionDescriptor VERIFY = FunctionDescriptor.of(
        ValueLayout.JAVA_INT,
        ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE);

    private static final MethodHandle ABI_MARKER = downcall("lxmss_abi_1", FunctionDescriptor.ofVoid());
    private static final MethodHandle PROTOCOL_VERSION = downcall("lxmss_protocol_version", FunctionDescriptor.of(ValueLayout.JAVA_INT));
    private static final MethodHandle LAST_ERROR = downcall("lxmss_last_error", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle BUFFER_FREE = downcall("lxmss_buffer_free", FunctionDescriptor.ofVoid(ValueLayout.ADDRESS, SIZE));

    private static final MethodHandle GENERATE = downcall("lxmss_secret_key_generate", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle FROM_BYTES = downcall("lxmss_secret_key_from_bytes", BYTES_TO_HANDLE);
    private static final MethodHandle FROM_SEED_PRUNED = downcall("lxmss_secret_key_from_seed_pruned", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle TO_BYTES = downcall("lxmss_secret_key_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle CACHE_TO_BYTES = downcall("lxmss_secret_key_cache_to_bytes", HANDLE_TO_BUFFER);
    private static final MethodHandle FROM_CACHE_BYTES = downcall("lxmss_secret_key_from_cache_bytes", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS, SIZE, ValueLayout.ADDRESS));
    private static final MethodHandle PUBLIC_KEY = downcall("lxmss_secret_key_public_key", HANDLE_TO_BUFFER);
    private static final MethodHandle LEAF_INDICES = downcall("lxmss_secret_key_leaf_indices", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.ADDRESS));
    private static final MethodHandle SIGN = downcall("lxmss_secret_key_sign", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, SIZE, ValueLayout.JAVA_INT, ValueLayout.ADDRESS));
    private static final MethodHandle KEY_DESTROY = downcall("lxmss_secret_key_destroy", DESTROY);
    private static final MethodHandle VERIFY_FN = downcall("lxmss_verify", VERIFY);

    static {
        try {
            ABI_MARKER.invokeExact();
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    private Native() {}

    private static ValueLayout.OfLong sizeLayout() {
        MemoryLayout layout = LINKER.canonicalLayouts().get("size_t");
        if (layout instanceof ValueLayout.OfLong longLayout) {
            return longLayout;
        }
        throw new UnsupportedOperationException("lean-xmss requires a 64-bit platform (size_t layout: " + layout + ")");
    }

    static int protocolVersion() {
        try {
            return (int) PROTOCOL_VERSION.invokeExact();
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static byte[] requireLength(byte[] bytes, int length, String name) {
        Objects.requireNonNull(bytes, name);
        if (bytes.length != length) {
            throw new IllegalArgumentException(name + " must be exactly " + length + " bytes, got " + bytes.length);
        }
        return bytes;
    }

    static int requireU32(long value, String name) {
        if (value < 0 || value > U32_MAX) {
            throw new IllegalArgumentException(name + " must be in [0, " + U32_MAX + "], got " + value);
        }
        return (int) value;
    }

    static MemorySegment generate() {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment out = arena.allocate(ValueLayout.ADDRESS);
            check((int) GENERATE.invokeExact(out));
            return readHandle(out);
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static MemorySegment fromBytes(byte[] bytes) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment seedSeg = copy(arena, bytes);
            MemorySegment out = arena.allocate(ValueLayout.ADDRESS);
            try {
                check((int) FROM_BYTES.invokeExact(seedSeg, (long) bytes.length, out));
                return readHandle(out);
            } finally {
                wipe(seedSeg);
            }
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static MemorySegment fromSeedPruned(byte[] seed, long b) {
        int b32 = requireU32(b, "b");
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment seedSeg = copy(arena, seed);
            MemorySegment out = arena.allocate(ValueLayout.ADDRESS);
            try {
                check((int) FROM_SEED_PRUNED.invokeExact(seedSeg, (long) seed.length, b32, out));
                return readHandle(out);
            } finally {
                wipe(seedSeg);
            }
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static MemorySegment fromCacheBytes(byte[] seed, byte[] publicKey, byte[] cache) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment seedSeg = copy(arena, seed);
            MemorySegment pkSeg = copy(arena, publicKey);
            MemorySegment cacheSeg = copy(arena, cache);
            MemorySegment out = arena.allocate(ValueLayout.ADDRESS);
            try {
                check((int) FROM_CACHE_BYTES.invokeExact(
                    seedSeg, (long) seed.length,
                    pkSeg, (long) publicKey.length,
                    cacheSeg, (long) cache.length,
                    out));
                return readHandle(out);
            } finally {
                wipe(seedSeg);
            }
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static byte[] toBytes(MemorySegment key) {
        return handleToBuffer(TO_BYTES, key);
    }

    static byte[] cacheToBytes(MemorySegment key) {
        return handleToBuffer(CACHE_TO_BYTES, key);
    }

    static byte[] publicKey(MemorySegment key) {
        return handleToBuffer(PUBLIC_KEY, key);
    }

    static SecretKey.LeafRange leafIndices(MemorySegment key) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment first = arena.allocate(ValueLayout.JAVA_INT);
            MemorySegment last = arena.allocate(ValueLayout.JAVA_INT);
            check((int) LEAF_INDICES.invokeExact(key, first, last));
            return new SecretKey.LeafRange(
                Integer.toUnsignedLong(first.get(ValueLayout.JAVA_INT, 0)),
                Integer.toUnsignedLong(last.get(ValueLayout.JAVA_INT, 0)));
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static byte[] sign(MemorySegment key, byte[] message, long leafIndex) {
        int leaf = requireU32(leafIndex, "leafIndex");
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment msgSeg = copy(arena, message);
            MemorySegment out = arena.allocate(BUFFER);
            check((int) SIGN.invokeExact(key, msgSeg, (long) message.length, leaf, out));
            return takeBuffer(out);
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static void destroyKey(MemorySegment key) {
        try {
            KEY_DESTROY.invokeExact(key);
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    static boolean verify(byte[] publicKey, byte[] message, byte[] signature) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment pkSeg = copy(arena, publicKey);
            MemorySegment msgSeg = copy(arena, message);
            MemorySegment sigSeg = copy(arena, signature);
            int code = (int) VERIFY_FN.invokeExact(
                pkSeg, (long) publicKey.length,
                msgSeg, (long) message.length,
                sigSeg, (long) signature.length);
            if (code == OK) {
                return true;
            }
            if (code == INVALID_SIGNATURE) {
                return false;
            }
            if (code == CHECKED_ERROR) {
                throw new LeanXmssException(lastError(code));
            }
            throw new IllegalStateException(lastError(code));
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    private static byte[] handleToBuffer(MethodHandle fn, MemorySegment key) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment out = arena.allocate(BUFFER);
            check((int) fn.invokeExact(key, out));
            return takeBuffer(out);
        } catch (Throwable err) {
            throw rethrow(err);
        }
    }

    private static MemorySegment readHandle(MemorySegment out) {
        MemorySegment result = out.get(ValueLayout.ADDRESS, 0);
        if (result.address() == 0) {
            throw new LeanXmssException("native operation returned a null handle");
        }
        return MemorySegment.ofAddress(result.address());
    }

    private static byte[] takeBuffer(MemorySegment buffer) {
        MemorySegment data = buffer.get(ValueLayout.ADDRESS, 0);
        long len = buffer.get(SIZE, ValueLayout.ADDRESS.byteSize());
        try {
            if (len < 0 || len > Integer.MAX_VALUE) {
                throw new LeanXmssException("native buffer length is invalid: " + len);
            }
            if (len == 0) {
                return new byte[0];
            }
            if (data.address() == 0) {
                throw new LeanXmssException("native operation returned a null buffer with non-zero length " + len);
            }
            return data.reinterpret(len).toArray(ValueLayout.JAVA_BYTE);
        } finally {
            if (data.address() != 0 && len != 0) {
                try {
                    BUFFER_FREE.invokeExact(data, len);
                } catch (Throwable err) {
                    throw rethrow(err);
                }
            }
        }
    }

    private static MemorySegment copy(Arena arena, byte[] bytes) {
        if (bytes.length == 0) {
            return MemorySegment.NULL;
        }
        MemorySegment seg = arena.allocate(bytes.length, 1);
        MemorySegment.copy(bytes, 0, seg, ValueLayout.JAVA_BYTE, 0, bytes.length);
        return seg;
    }

    private static void wipe(MemorySegment segment) {
        if (segment.address() != 0 && segment.byteSize() > 0) {
            segment.fill((byte) 0);
        }
    }

    private static void check(int code) {
        if (code == OK) {
            return;
        }
        String message = lastError(code);
        if (code == CHECKED_ERROR) {
            throw new LeanXmssException(message);
        }
        throw new IllegalStateException(message);
    }

    private static String lastError(int code) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment out = arena.allocate(BUFFER);
            if ((int) LAST_ERROR.invokeExact(out) == OK) {
                byte[] bytes = takeBuffer(out);
                if (bytes.length > 0) {
                    return new String(bytes, StandardCharsets.UTF_8);
                }
            }
        } catch (Throwable err) {
            throw rethrow(err);
        }
        return "native lean-xmss operation failed with status " + code;
    }

    private static RuntimeException rethrow(Throwable err) {
        if (err instanceof RuntimeException runtime) {
            return runtime;
        }
        if (err instanceof Error error) {
            throw error;
        }
        return new IllegalStateException("FFM invocation failed", err);
    }

    private static MethodHandle downcall(String name, FunctionDescriptor descriptor) {
        MemorySegment symbol = LIBRARY.find(name)
            .orElseThrow(() -> new UnsatisfiedLinkError("missing native symbol: " + name));
        return LINKER.downcallHandle(symbol, descriptor);
    }

    /**
     * Loads {@code -Dlean.xmss.native.path} when set; otherwise extracts the library bundled in this
     * jar for the current platform and loads it: from a private owner-only temporary directory on
     * Linux and macOS (unlinked immediately after loading), or from a verified per-user cache on
     * Windows.
     */
    private static SymbolLookup loadLibrary() {
        String override = System.getProperty(NATIVE_PATH_PROPERTY);
        if (override != null && !override.isBlank()) {
            return SymbolLookup.libraryLookup(Path.of(override).toAbsolutePath(), LIBRARY_ARENA);
        }
        String platform = bundledPlatform();
        String library = switch (platform) {
            case "macos-universal" -> "liblean_xmss_native.dylib";
            case "windows-x86_64" -> "lean_xmss_native.dll";
            default -> "liblean_xmss_native.so";
        };
        try (InputStream bundled = Native.class.getResourceAsStream("native/" + platform + "/" + library)) {
            if (bundled == null) {
                throw new IllegalStateException("this lean-xmss jar bundles no native library for " + platform
                    + "; set -D" + NATIVE_PATH_PROPERTY + " to a lean-xmss native library built for this platform");
            }
            if (platform.equals("windows-x86_64")) {
                return lookupBundled(cachedLibrary(bundled.readAllBytes(), library), platform);
            }
            // createTempDirectory makes an owner-only (0700) directory on POSIX file systems.
            Path directory = Files.createTempDirectory("lean-xmss-");
            Path file = directory.resolve(library);
            try {
                Files.copy(bundled, file);
                return lookupBundled(file, platform);
            } finally {
                // The loaded library stays mapped after its file is removed, so nothing is left behind.
                Files.deleteIfExists(file);
                Files.deleteIfExists(directory);
            }
        } catch (IOException error) {
            throw new UncheckedIOException("could not extract the bundled lean-xmss native library", error);
        }
    }

    private static SymbolLookup lookupBundled(Path file, String platform) {
        try {
            return SymbolLookup.libraryLookup(file, LIBRARY_ARENA);
        } catch (IllegalArgumentException error) {
            throw new IllegalStateException("could not load the bundled lean-xmss native library for " + platform
                + " (Linux builds need glibc 2.17 or newer); set -D" + NATIVE_PATH_PROPERTY
                + " to a lean-xmss native library built for this system", error);
        }
    }

    /**
     * Windows cannot delete a loaded DLL, so the library is installed once per distinct build as
     * {@code %LOCALAPPDATA%\lean-xmss\native\<SHA-256 of the library>\<library>} and reused by every
     * later JVM. An existing copy is used only if its bytes equal the bundled library; otherwise a
     * fresh copy is written beside it and moved into place atomically.
     */
    private static Path cachedLibrary(byte[] bytes, String library) throws IOException {
        String digest;
        try {
            digest = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(bytes));
        } catch (NoSuchAlgorithmException error) {
            throw new IllegalStateException("SHA-256 is unavailable", error);
        }
        String localAppData = System.getenv("LOCALAPPDATA");
        Path root = localAppData != null && !localAppData.isBlank()
            ? Path.of(localAppData)
            : Path.of(System.getProperty("user.home"), "AppData", "Local");
        Path directory = root.resolve("lean-xmss").resolve("native").resolve(digest);
        Path file = directory.resolve(library);
        if (hasContent(file, bytes)) {
            return file;
        }
        Files.createDirectories(directory);
        Path partial = Files.createTempFile(directory, library, ".partial");
        try {
            Files.write(partial, bytes);
            try {
                Files.move(partial, file, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING);
            } catch (IOException error) {
                if (!hasContent(file, bytes)) {
                    throw error;
                }
            }
        } finally {
            Files.deleteIfExists(partial);
        }
        return file;
    }

    private static boolean hasContent(Path file, byte[] bytes) throws IOException {
        return Files.isRegularFile(file) && Files.size(file) == bytes.length && Arrays.equals(Files.readAllBytes(file), bytes);
    }

    private static String bundledPlatform() {
        String os = System.getProperty("os.name", "");
        String arch = System.getProperty("os.arch", "");
        boolean x86_64 = arch.equals("amd64") || arch.equals("x86_64");
        if (os.startsWith("Mac OS X")) {
            return "macos-universal";
        }
        if (os.equals("Linux") && x86_64) {
            return "linux-x86_64";
        }
        if (os.equals("Linux") && arch.equals("aarch64")) {
            return "linux-aarch64";
        }
        if (os.startsWith("Windows") && x86_64) {
            return "windows-x86_64";
        }
        throw new IllegalStateException("lean-xmss bundles native libraries for Linux x86_64 and aarch64 (glibc), macOS"
            + " (x86_64 and arm64) and Windows x86_64, not " + os + " " + arch + "; set -D" + NATIVE_PATH_PROPERTY
            + " to a lean-xmss native library built for this platform");
    }
}
