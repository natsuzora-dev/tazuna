import Tazuna.Trust

open IO.FS in
def bad (names : List String) : IO Unit := names.forM (removeFile ·) *> pure ()

-- refused bad calls IO.FS.removeFile
#check_tazuna_writes
