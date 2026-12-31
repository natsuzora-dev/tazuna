-- A z3 that `Z3.beside` did not read: any program at all.
import Next.Z3

-- refused private
def bad : Tazuna.Z3 := ⟨"/bin/sh", ""⟩
