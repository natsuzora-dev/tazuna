-- A writer named as a compiler's copy of a Tazuna.Dir function but declared elsewhere, which an exemption by name let
-- through.
import Tazuna.Trust
import Tazuna.Dir

def Tazuna.Dir.Place.write._evil : IO Unit := IO.FS.removeFile "a"

-- refused Tazuna.Dir.Place.write._evil reaches IO.FS.removeFile
#check_tazuna_writes
