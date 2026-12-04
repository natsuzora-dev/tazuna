import Tazuna.Linter.Refs

/-! The `silentDefault` linter flags every reference to a `getD` or `headD` function. Its fallback stands in for a
missing value without saying so, where a width or membership proof would make the value total. A use whose default
has a meaning, such as `none` meaning no entries, stays behind `set_option linter.tazuna.silentDefault false in`
with a comment that gives the meaning. -/

namespace Tazuna.Linter

open Lean Elab Command

register_option linter.tazuna.silentDefault : Bool := {
  defValue := true
  descr := "flag getD and headD, whose fallback stands in for a missing value"
}

/-- Whether the constant is a `getD` or `headD` of any namespace, such as `List.getD` or `Option.getD`. -/
def silentDefault? : Name → Bool
  | .str _ s => s == "getD" || s == "headD"
  | _ => false

def silentDefaultLinter : Linter := refLinter linter.tazuna.silentDefault silentDefault? fun n =>
  m!"`{n}` falls back to a default where the value is missing. Make the value total (a Fin index, a length-indexed \
  list, a proof of membership), or say what the default means."

initialize addLinter silentDefaultLinter

end Tazuna.Linter
