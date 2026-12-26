import java.io.File

plugins {
    `java-library`
    `maven-publish`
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
    withSourcesJar()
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
val cargoTargetDir = System.getenv("CARGO_TARGET_DIR")
    ?.takeIf { it.isNotBlank() }
    ?.let { raw ->
        val dir = File(raw)
        if (dir.isAbsolute) dir else rootProject.projectDir.parentFile.resolve(raw)
    }
    ?: rootProject.projectDir.resolve("../target")
val nativeLibrary = cargoTargetDir.resolve("release/$nativeLibraryName")

val buildNative by tasks.registering(Exec::class) {
    workingDir(rootProject.projectDir.parentFile)
    environment("CARGO_TARGET_DIR", cargoTargetDir.absolutePath)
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
    osName.startsWith("Mac OS X") -> when (hostArch) {
        "amd64", "x86_64" -> "macos-x86_64"
        "aarch64", "arm64" -> "macos-aarch64"
        else -> null
    }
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

publishing {
    publications {
        create<MavenPublication>("mavenJava") {
            from(components["java"])
            pom {
                name.set("eth-xmss-vrf")
                description.set("Java bindings for Ethereum post-quantum leanXMSS signatures and leanVRF")
                url.set("https://github.com/ethereum/eth-xmss-vrf")
                licenses {
                    license {
                        name.set("MIT License")
                        url.set("https://opensource.org/licenses/MIT")
                    }
                    license {
                        name.set("Apache License, Version 2.0")
                        url.set("https://www.apache.org/licenses/LICENSE-2.0")
                    }
                }
            }
        }
    }
    repositories {
        maven {
            name = "localRepo"
            url = uri(layout.buildDirectory.dir("maven-repo"))
        }
    }
}
