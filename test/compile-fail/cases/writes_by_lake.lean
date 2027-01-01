import Tazuna.Trust
import Lake.Util.IO

def bad : IO Unit := Lake.createParentDirs "a/b"

-- refused bad calls Lake.createParentDirs
#check_tazuna_writes
