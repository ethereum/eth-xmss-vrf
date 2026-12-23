mode = ScriptMode.Verbose

from std/os import quoteShell
from std/strutils import startsWith

packageName   = "lean_xmss"
version       = "0.1.0" # x-release-please-version
author        = "The leanXMSS contributors"
description   = "leanXMSS post-quantum signatures"
license       = "MIT or Apache License 2.0"
installFiles  = @["lean_xmss.nim"]
installDirs   = @["lean_xmss", "include"]

requires "nim >= 2.4.4"
requires "results"

taskRequires "test", "unittest2"

task test, "Run the tests under refc and orc":
  var archive = ""
  for param in commandLineParams:
    if param.startsWith("-d:leanXmssNative") or param.startsWith("--define:leanXmssNative"):
      archive.add " " & quoteShell(param)
  for mm in ["refc", "orc"]:
    exec "nim c -r -d:release --mm:" & mm & archive & " --nimcache:nimcache/" & mm &
      " --outdir:nimcache tests/test_lean_xmss.nim"
