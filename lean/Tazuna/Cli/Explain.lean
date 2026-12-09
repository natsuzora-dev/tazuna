import Tazuna.Cli.Output
import Tazuna.Cli.Command

namespace Tazuna

open Trace (Wire)

namespace Cli

def explain : Option String → CliM Unit
  | none => Kind.all.forM fun k => emit (LineOf.explainKind k)
  | some name => match Kind.all.find? (·.name == name) with
    | some k => emit (LineOf.explainKind k)
    | none => emit (LineOf.usage .arguments s!"no kind is named {name}; explain with no kind prints every kind")

end Cli

end Tazuna
