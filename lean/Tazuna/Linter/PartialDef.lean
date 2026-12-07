import Lean.Elab.Command
import Lean.Linter.Basic

/-! The `partialDef` linter flags every `partial def`. A partial definition is opaque to proofs, so a value it computes
rests on no theorem; a total one states its termination. The engine links none, whatever the linter says, since
`#check_tazuna_links` rejects every opaque declaration it links; a developer tool's stays behind
`set_option linter.tazuna.partialDef false in` with a comment that gives the reason. -/

namespace Tazuna.Linter

open Lean Elab Command

register_option linter.tazuna.partialDef : Bool := {
  defValue := true
  descr := "flag partial definitions, which proofs cannot see into"
}

def partialDefLinter : Linter where
  run := withSetOptionIn fun stx => do
    unless Linter.getLinterValue linter.tazuna.partialDef (← Linter.getLinterOptions) do return
    if (← MonadLog.hasErrors) then return
    if let some p := stx.find? (·.isOfKind ``Lean.Parser.Command.partial) then
      Linter.logLint linter.tazuna.partialDef p
        m!"A partial definition is opaque to proofs. Make it total (structural recursion, or `termination_by` with \
        its measure), or say why non-termination is its behavior."

initialize addLinter partialDefLinter

end Tazuna.Linter
