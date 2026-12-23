# .NET bindings (`Ethereum.LeanXmss`)

.NET 10 P/Invoke bindings for leanXMSS post-quantum signatures. On Linux (`x64` and `arm64`),
verification runs the formally verified `xmss_verify` assembly.

## Build and test

Building automatically compiles `lean-xmss-native` and copies the host native library alongside
the assembly:

```sh
dotnet test bindings/dotnet/Ethereum.LeanXmss.slnx
```

To pack a multi-platform NuGet package from prebuilt libraries laid out as
`DIR/<platform>/<library>`:

```sh
dotnet pack bindings/dotnet/src/Ethereum.LeanXmss/Ethereum.LeanXmss.csproj -c Release -p:LeanXmssNativeDir=/abs/path/to/native
```
