import Tazuna.Ir.Load
import Tazuna.Semantics.Eval
import Tazuna.Trace.Wire

/-! Prints each case of the meaning corpus (gleam/test/corpus/meaning.gleam) with the value the engine computes for
it from the IR, one line per case, in the form `gleam run -m corpus_ir` writes for the value BEAM computes, so that
scripts/check compares Lean's meaning of the Gleam a spec writes with Gleam on Erlang. -/

open Tazuna Tazuna.Ir Tazuna.Trace

/-- A list of the corpus: `<name>() -> List(#(String, t))`. -/
structure CaseList where
  name : String
  t : Ty
  structureFree : ∀ T, (Ty.list (.tuple [.str, t])).isStructureFree T = true
  within : t.within prelude.length = true

def caseLists : List CaseList := [⟨"ints", .int, fun _ => rfl, rfl⟩, ⟨"strings", .str, fun _ => rfl, rfl⟩, ⟨"bools", .bool, fun _ => rfl, rfl⟩]

def lines {p : Surface.Program} (n : Load.Numbered p) (module : String) (l : CaseList) : Except String
    (List String) := do
  let rootTy : Ty := .fn [] (.list (.tuple [.str, l.t]))
  let loaded ← (Load.loadRoot rootTy n s!"{module}.{l.name}" (by simpa [rootTy] using l.within)).mapError fun es =>
    "\n".intercalate (es.map (·.message))
  let some (.arr cases) := enc (fun _ => none) _ (Ty.down _ (l.structureFree _) (loaded.program.eval ()))
    | throw s!"{l.name}: a value has no JSON form"
  cases.mapM fun
    | .arr [c, v] => pure (Wire.obj [("case", c), ("list", .str l.name), ("value", v)]).print
    | _ => throw s!"{l.name}: a case is not a pair"

def main (args : List String) : IO UInt32 := do
  let [path, module] := args | IO.eprintln "usage: gleam-meaning <the meaning corpus's IR> <its module>"; return 2
  let text ← IO.FS.readFile path
  let result : Except String (List String) := do
    let w ← Wire.parse text
    let n ← (Load.number (← (Load.read w).mapError (·.message))).mapError (·.message)
    return (← caseLists.mapM (lines n module)).flatten
  match result with
  | .ok ls => ls.forM IO.println; return 0
  | .error e => IO.eprintln s!"gleam-meaning: {e}"; return 1
