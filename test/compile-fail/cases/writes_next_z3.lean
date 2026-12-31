-- What `Next.Z3` may do, no other module may, though it imports it.
import Tazuna.Trust
import Next.Z3

def bad : IO Unit := do discard <| IO.Process.spawn { cmd := "sh" }

-- refused bad reaches IO.Process.spawn
#check_tazuna_writes
