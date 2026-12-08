-- A safe definition the compiler replaces with evalConst.
import Tazuna.Trust

open Lean

@[implemented_by Lean.Environment.evalConst]
def run (α : Type) (env : @& Environment) (opts : @& Options) (constName : @& Name) (checkMeta := true) :
    Except String α :=
  .error ""

def bad (env : Environment) : Except String Nat := run Nat env {} `x

-- refused bad reaches _private.Lean.Environment.0.Lean.Environment.evalConstCore
#check_tazuna_writes
