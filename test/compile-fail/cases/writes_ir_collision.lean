-- A writer declared under a name Tazuna.Dir's compiler made, imported after Tazuna.Dir, which a lookup of the name
-- took for Tazuna.Dir's code.
import Tazuna.Dir
import Tazuna.Trust

def Tazuna.Dir.Place.fitsWhole._closed_0 : IO Unit := IO.FS.removeFile "a"

def bad : IO Unit := Tazuna.Dir.Place.fitsWhole._closed_0

-- refused Tazuna.Dir.Place.fitsWhole._closed_0 is compiled in each of
#check_tazuna_writes
