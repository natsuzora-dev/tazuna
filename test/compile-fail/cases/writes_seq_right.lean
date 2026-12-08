-- A file-changing call on the left of `*>`.
import Tazuna.Trust

def bad : IO Unit := IO.FS.removeFile "a" *> pure ()

-- refused bad reaches IO.FS.removeFile
#check_tazuna_writes
