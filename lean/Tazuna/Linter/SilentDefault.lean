import Tazuna.Linter.Refs

/-! The `silentDefault` linter flags every reference to an accessor that falls back where the value is missing: a
default (`getD`, `headD`, `getLastD`) or a panic and `default` (`head!`, `getLast!`, `get!`, `xs[i]!`, ...). Its fallback
stands in for a missing value without saying so, where a width or membership proof would make the value total. A use whose default
has a meaning, such as `none` meaning no entries, stays behind `set_option linter.tazuna.silentDefault false in`
with a comment that gives the meaning. -/

namespace Tazuna.Linter

open Lean Elab Command

register_option linter.tazuna.silentDefault : Bool := {
  defValue := true
  descr := "flag getD, headD, head! and the like, whose fallback stands in for a missing value"
}

def silentDefault? : Name → Bool
  | .str _ s => ["getD", "headD", "getLastD", "head!", "tail!", "getLast!", "get!", "getElem!", "back!"].contains s
  | _ => false

def silentDefaultLinter : Linter := refLinter linter.tazuna.silentDefault silentDefault? (macros := true) fun n =>
  m!"`{n}` falls back to a default where the value is missing. Make the value total (a Fin index, a length-indexed \
  list, a proof of membership), or say what the default means."

initialize addLinter silentDefaultLinter

end Tazuna.Linter
