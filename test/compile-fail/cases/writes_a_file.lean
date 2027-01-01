-- A file is changed by a module other than `Tazuna.Dir`, under a short name of the function.
import Tazuna.Trust

open IO.FS in
def bad (names : List String) : IO Unit := names.forM (removeFile ·) *> pure ()

-- refused bad calls IO.FS.removeFile
#check_tazuna_writes
