-- A file-changing constant an elaborator builds by name, so no reference to it is in the source.
import Tazuna.Trust

open Lean in
elab "remove_a" : term =>
  return mkApp (mkConst `IO.FS.removeFile) (mkApp (mkConst `System.FilePath.mk) (mkStrLit "a"))

def bad : IO Unit := remove_a

-- refused bad reaches IO.FS.removeFile
#check_tazuna_writes
