-- A file-changing function of Lake's, outside the toolchain the linter it replaced read.
import Tazuna.Trust
import Lake.Util.IO

def bad : IO Unit := Lake.createParentDirs "a/b"

-- refused bad reaches IO.FS.createDir
#check_tazuna_writes
