-- A function that no list names: what is not known to be harmless is refused.
import Tazuna.Trust
import Lake.Util.IO

def bad : IO Unit := Lake.createParentDirs "a/b"

-- refused bad calls Lake.createParentDirs
#check_tazuna_writes
