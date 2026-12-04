import Lean.Elab.Command
import Lean.Elab.InfoTree.Util
import Lean.Linter.Basic

/-! The shape every tazuna linter shares: flag each reference to a constant a rule picks, once per source position. -/

namespace Tazuna.Linter

open Lean Elab Command

/-- The linter that flags, while the option `opt` is on, every reference to a constant `flag?` picks, with `msg`. -/
def refLinter (opt : Lean.Option Bool) (flag? : Name → Bool) (msg : Name → MessageData) : Linter where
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
        let some pos := stx.getPos? (canonicalOnly := true) | continue
        if seen.contains pos then continue
        seen := seen.insert pos
        Linter.logLint opt stx (msg n)

end Tazuna.Linter
