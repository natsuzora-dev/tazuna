-- A native writer bound outside the toolchain with a type that does not spell IO, which a check of the type's head
-- let through.
import Tazuna.Trust

abbrev MyIO := IO

@[extern "lean_io_remove_file"]
opaque rm : @& System.FilePath → MyIO Unit

def bad : IO Unit := rm "a"

-- refused bad reaches rm
#check_tazuna_writes
