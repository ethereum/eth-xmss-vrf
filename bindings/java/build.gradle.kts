plugins {
    `java-library`
}

group = "org.ethereum"
version = providers.gradleProperty("version").getOrElse("0.1.0-SNAPSHOT")

repositories {
    mavenCentral()
}

java {
    toolchain {
        languageVersion = JavaLanguageVersion.of(25)
    }
    modularity.inferModulePath = true
}

dependencies {
    testImplementation(platform("org.junit:junit-bom:5.12.2"))
    testImplementation("org.junit.jupiter:junit-jupiter")
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

val osName = System.getProperty("os.name")
val nativeLibraryName = when {
    osName.startsWith("Mac") -> "libeth_xmss_vrf_native.dylib"
    osName.startsWith("Windows") -> "eth_xmss_vrf_native.dll"
    else -> "libeth_xmss_vrf_native.so"
}
val nativeLibrary = rootProject.projectDir.resolve("../target/release/$nativeLibraryName")

val buildNative by tasks.registering(Exec::class) {
    workingDir(rootProject.projectDir.parentFile)
    commandLine("cargo", "build", "-p", "eth-xmss-vrf-native", "--release")
}

tasks.test {
    dependsOn(buildNative)
    useJUnitPlatform()
    systemProperty("eth.xmss.vrf.native.path", nativeLibrary.absolutePath)
    jvmArgs("--enable-native-access=ALL-UNNAMED")
}

val prebuiltNativeDir = providers.gradleProperty("ethXmssVrfNativeDir").map { file(it) }
val hostArch = System.getProperty("os.arch")
val hostPlatform = when {
    osName == "Linux" -> when (hostArch) {
        "amd64", "x86_64" -> "linux-x86_64"
        "aarch64" -> "linux-aarch64"
        else -> null
    }
    osName.startsWith("Mac OS X") -> "macos-universal"
    osName.startsWith("Windows") && hostArch in setOf("amd64", "x86_64") -> "windows-x86_64"
    else -> null
}

tasks.jar {
    from(files("../../LICENSE-APACHE", "../../LICENSE-MIT")) { into("META-INF") }
    if (prebuiltNativeDir.isPresent) {
        from(prebuiltNativeDir) { into("org/ethereum/ethxmssvrf/native") }
    } else {
        val platform = hostPlatform ?: throw GradleException(
            "eth-xmss-vrf bundles no native library for $osName $hostArch; pass -PethXmssVrfNativeDir")
        dependsOn(buildNative)
        from(nativeLibrary) { into("org/ethereum/ethxmssvrf/native/$platform") }
    }
}
