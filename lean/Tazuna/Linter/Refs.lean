import Lean.Elab.Command
import Lean.Elab.InfoTree.Util
import Lean.Linter.Basic

namespace Tazuna.Linter

open Lean Elab Command

/-- `n` is declared by Lean's toolchain: a module of `Init`, `Std` or `Lean`. -/
def toolchain (env : Environment) (n : Name) : Bool :=
  ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).any (·.getRoot ∈ [`Init, `Std, `Lean])

/-- Each reference in the command just elaborated to a constant `flag?` picks, once per position. With `macros`, it
also takes references a macro wrote, at the macro's position, such as the `getElem!` that `xs[i]!` expands to. -/
def flaggedRefs (flag? : Name → Bool) (macros := false) : CommandElabM (Array (Syntax × Name)) := do
  let mut seen : Std.HashSet String.Pos.Raw := {}
  let mut found := #[]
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
      found := found.push (stx, n)
  return found

/-- A linter that flags each reference to a constant `flag?` picks, as `flaggedRefs` finds them. -/
def refLinter (opt : Lean.Option Bool) (flag? : Name → Bool) (msg : Name → MessageData) (macros := false) : Linter where
  run := withSetOptionIn fun _ => do
    unless Linter.getLinterValue opt (← Linter.getLinterOptions) do return
    if (← MonadLog.hasErrors) then return
    for (stx, n) in ← flaggedRefs flag? macros do
      Linter.logLint opt stx (msg n)

end Tazuna.Linter
