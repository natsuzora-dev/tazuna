-- A writer named as a compiler's copy of an allowed function, which an allow-list read without such components let
-- through.
import Tazuna.Trust

def IO.getEnv._evil : IO Unit := IO.FS.removeFile "a"

-- refused reaches IO.FS.removeFile
#check_tazuna_writes
