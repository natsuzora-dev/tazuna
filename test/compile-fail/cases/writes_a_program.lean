import Tazuna.Trust
import Tazuna.Z3

def bad : IO Unit := do discard <| IO.Process.spawn { cmd := "sh" }

-- refused bad calls IO.Process.spawn
#check_tazuna_writes
