-- A process started on the left of `>>=`, which can write files of its own.
import Tazuna.Trust

def bad : IO UInt32 := IO.Process.spawn { cmd := "touch", args := #["a"] } >>= (·.wait)

-- refused bad reaches IO.Process.spawn
#check_tazuna_writes
