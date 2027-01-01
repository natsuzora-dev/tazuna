-- A z3 that `Z3.beside` did not read: any program at all.
import Tazuna.Z3

-- refused private
def bad : Tazuna.Z3 := ⟨"/bin/sh", ""⟩
