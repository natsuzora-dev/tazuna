-- A writer named under IO.Promise, which an allow-list by name prefix let through.
import Tazuna.Trust

def IO.Promise.evil : IO Unit := IO.FS.removeFile "a"

-- refused reaches IO.FS.removeFile
#check_tazuna_writes
