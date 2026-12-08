-- A toolchain native function whose C code is a Lean @[export], where the walk stopped instead of reading that code.
import Tazuna.Trust

def bad : Lean.MetaM Unit := discard <| Lean.Meta.Match.getEquationsFor `x

-- refused bad reaches BaseIO.bindTask
#check_tazuna_writes
