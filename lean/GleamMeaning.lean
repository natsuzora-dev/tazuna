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
  structureFree : (Ty.list (.tuple [.str, t])).isStructureFree = true
  within : t.within prelude.length = true

def caseLists : List CaseList := [⟨"ints", .int, rfl, rfl⟩, ⟨"strings", .str, rfl, rfl⟩, ⟨"bools", .bool, rfl, rfl⟩]

def lines (p : Surface.Program) (module : String) (l : CaseList) : Except String (List String) := do
  let rootTy : Ty := .fn [] (.list (.tuple [.str, l.t]))
  let prog ← (Load.loadRoot rootTy { p with root := s!"{module}.{l.name}" } (by simpa [rootTy] using l.within)).mapError fun es =>
    "\n".intercalate (es.map (·.message))
  let some (.arr cases) := enc (fun _ => none) _ (Ty.down _ l.structureFree (prog.eval ()))
    | throw s!"{l.name}: a value has no JSON form"
  cases.mapM fun
    | .arr [c, v] => pure (Wire.obj [("case", c), ("list", .str l.name), ("value", v)]).print
    | _ => throw s!"{l.name}: a case is not a pair"

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: gleam-meaning <the meaning corpus's IR>"; return 2
  let text ← IO.FS.readFile path
  let result : Except String (List String) := do
    let w ← Wire.parse text
    let p ← (Load.read w).mapError (·.message)
    let module := Load.moduleOf p.root
    return (← caseLists.mapM (lines p module)).flatten
  match result with
  | .ok ls => ls.forM IO.println; return 0
  | .error e => IO.eprintln s!"gleam-meaning: {e}"; return 1
