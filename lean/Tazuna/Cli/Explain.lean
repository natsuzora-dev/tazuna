import Tazuna.Cli.Output
import Tazuna.Cli.Command

namespace Tazuna

open Trace (Wire)

namespace Cli

def explain : Option String → CliM Unit
  | none => Kind.all.forM fun k => printLine .explainKind k.explainFields
  | some name => match Kind.all.find? (·.name == name) with
    | some k => printLine .explainKind k.explainFields
    | none => printLine (.usage .arguments)
      [(.message, Wire.str s!"no kind is named {name}; explain with no kind prints every kind")]

end Cli

end Tazuna
