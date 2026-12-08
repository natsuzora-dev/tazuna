-- Loading native code, which can do anything.
import Tazuna.Trust
import Lean.LoadDynlib

def bad : IO Unit := Lean.loadDynlib "a.so"

-- refused bad reaches Lean.Dynlib.load
#check_tazuna_writes
