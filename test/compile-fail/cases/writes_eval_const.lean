-- Running compiled code looked up by name, through a native function whose type is pure.
import Tazuna.Trust

open Lean

def bad (env : Environment) : Except String Nat := unsafe env.evalConst Nat {} `x

-- refused bad reaches _private.Lean.Environment.0.Lean.Environment.evalConstCore
#check_tazuna_writes
