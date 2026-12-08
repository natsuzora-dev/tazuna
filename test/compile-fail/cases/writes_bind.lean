-- A file-changing call on the left of `>>=`.
import Tazuna.Trust

def bad : IO Unit := IO.FS.createDirAll "a" >>= fun _ => pure ()

-- refused bad reaches IO.FS.createDir
#check_tazuna_writes
