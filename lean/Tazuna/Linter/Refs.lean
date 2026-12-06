import Lean.Elab.Command
import Lean.Elab.InfoTree.Util
import Lean.Linter.Basic

namespace Tazuna.Linter

open Lean Elab Command

/-- A linter that flags each reference to a constant `flag?` picks. With `macros`, it also flags references a macro
wrote, at the macro's position, such as the `getElem!` that `xs[i]!` expands to. -/
def refLinter (opt : Lean.Option Bool) (flag? : Name → Bool) (msg : Name → MessageData) (macros := false) : Linter where
  run := withSetOptionIn fun _ => do
    unless Linter.getLinterValue opt (← Linter.getLinterOptions) do return
    if (← MonadLog.hasErrors) then return
    let mut seen : Std.HashSet String.Pos.Raw := {}
    for tree in ← getInfoTrees do
      let refs : Array (Syntax × Name) := tree.foldInfo (init := #[]) fun _ info acc =>
        match info with
        | .ofTermInfo ti =>
          match ti.expr with
          | .const n _ => if flag? n then acc.push (ti.stx, n) else acc
          | _ => acc
        | _ => acc
      for (stx, n) in refs do
        let some pos := stx.getPos? (canonicalOnly := !macros) | continue
        if seen.contains pos then continue
        seen := seen.insert pos
        Linter.logLint opt stx (msg n)

end Tazuna.Linter
