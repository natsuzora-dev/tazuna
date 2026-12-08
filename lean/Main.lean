import Tazuna.Cli.Verify
import Tazuna.Cli.Final
import Tazuna.Cli.Explain
import Tazuna.Version

namespace Tazuna.Cli

def Command.run : Command → CliM Unit
  | .check root ir => CheckedRoot.run root ir Tazuna.Cli.check
  | .test root update ir => CheckedRoot.run root ir (Tazuna.Cli.test root update)
  | .verify root dir model ir => CheckedRoot.run root ir (Tazuna.Cli.verify root dir model)
  | .prove root opts ir => CheckedRoot.run root ir (Tazuna.Cli.prove root opts)
  | .explore root dir opts ir => CheckedRoot.run root ir (Tazuna.Cli.explore root dir opts)
  | .search root dir opts ir => CheckedRoot.run root ir (Tazuna.Cli.search root dir opts)
  | .explain kind => Tazuna.Cli.explain kind
  | .version => printLine .engineVersion [(.version, Lean.Json.str Tazuna.version)]

end Tazuna.Cli

def main (args : List String) : IO Unit :=
  Tazuna.Cli.CliM.exit <| match Tazuna.Cli.Command.parse args with
    | some c => c.run
    | none =>
      let message := match args with
        | word :: _ =>
          if Tazuna.Cli.Command.Tag.named.any (·.name == word) then Tazuna.Cli.usage
          else s!"no command is named {word}; {Tazuna.Cli.usage}"
        | [] => Tazuna.Cli.usage
      Tazuna.Cli.printLine (.usage .arguments) [(.message, Lean.Json.str message)]
