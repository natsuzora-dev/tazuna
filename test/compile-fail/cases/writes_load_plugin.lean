-- Loading a plugin, native code whose initializer can do anything.
import Tazuna.Trust
import Lean.LoadDynlib

def bad : IO Unit := Lean.loadPlugin "a.so"

-- refused bad reaches Lean.Dynlib.Symbol.runAsInit
#check_tazuna_writes
