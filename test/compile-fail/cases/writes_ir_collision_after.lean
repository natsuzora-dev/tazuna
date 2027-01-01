-- The same writer with Tazuna.Dir imported last.
import Tazuna.Trust
import Tazuna.Dir

def Tazuna.Dir.Place.fitsWhole._closed_0 : IO Unit := IO.FS.removeFile "a"

def bad : IO Unit := Tazuna.Dir.Place.fitsWhole._closed_0

-- refused Tazuna.Dir.Place.fitsWhole._closed_0 is compiled in each of
#check_tazuna_writes
