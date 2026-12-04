import Tazuna.Cli.Check

/-! The `explain` command: what each kind of line means (`Kind.explanation`). -/

namespace Tazuna

open Lean (Json)

namespace Cli

def explain : Option String → CliM Unit
  | none => Kind.all.forM fun k => printLine .explainKind k.explainFields
  | some name => match Kind.all.find? (·.name == name) with
    | some k => printLine .explainKind k.explainFields
    | none => printLine (.usage .arguments)
      [(.message, Json.str s!"no kind is named {name}; explain with no kind prints every kind")]

end Cli

end Tazuna
