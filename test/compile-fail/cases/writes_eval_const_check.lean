-- Running compiled code looked up by name after checking its type.
import Tazuna.Trust

open Lean

def bad (env : Environment) : Except String Nat := unsafe env.evalConstCheck Nat {} ``Nat `x

-- refused bad reaches _private.Lean.Environment.0.Lean.Environment.evalConstCore
#check_tazuna_writes
