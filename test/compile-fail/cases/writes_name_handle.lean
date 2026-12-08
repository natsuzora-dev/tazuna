-- A writer named under IO.FS.Handle, which an allow-list by name prefix let through.
import Tazuna.Trust

def IO.FS.Handle.evil : IO Unit := IO.FS.removeFile "a"

-- refused IO.FS.Handle.evil reaches IO.FS.removeFile
#check_tazuna_writes
