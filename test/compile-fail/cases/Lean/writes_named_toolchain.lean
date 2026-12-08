-- This repository's module named under Lean's namespace (the check runs it as module Lean.writes_named_toolchain),
-- which a check of the module's name took for the toolchain's.
import Tazuna.Trust

def bad : IO Unit := IO.FS.removeFile "a"

-- refused bad reaches IO.FS.removeFile
#check_tazuna_writes
