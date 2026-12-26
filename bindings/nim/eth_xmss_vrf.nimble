mode = ScriptMode.Verbose

from std/os import quoteShell
from std/strutils import startsWith

packageName   = "eth_xmss_vrf"
version       = "0.2.0" # x-release-please-version
author        = "The eth-xmss-vrf contributors"
description   = "Ethereum post-quantum leanXMSS signatures and leanVRF"
license       = "MIT or Apache License 2.0"
installFiles  = @["eth_xmss_vrf.nim"]
installDirs   = @["eth_xmss_vrf", "include"]

requires "nim >= 2.4.4"
requires "results"

taskRequires "test", "unittest2"

task test, "Run the tests under refc and orc":
  var archive = ""
  for param in commandLineParams:
    if param.startsWith("-d:ethXmssVrfNative") or param.startsWith("--define:ethXmssVrfNative"):
      archive.add " " & quoteShell(param)
  for mm in ["refc", "orc"]:
    exec "nim c -r -d:release --mm:" & mm & archive & " --nimcache:nimcache/" & mm &
      " --outdir:nimcache tests/test_eth_xmss_vrf.nim"
