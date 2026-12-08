import Tazuna.Cli.Verify
import Tazuna.Cli.Final
import Tazuna.Cli.Explain
import Tazuna.Version

namespace Tazuna.Cli

def Command.run : Command → CliM Unit
  | .check root ir => CheckedRoot.run root ir Tazuna.Cli.check
  | .test root update ir => CheckedRoot.run root ir (Tazuna.Cli.test root update)
  | .verify root dir model ir => CheckedRoot.run root ir (Tazuna.Cli.verify root dir model)
  | .staged s opts ir => CheckedRoot.run s.root ir (Tazuna.Cli.staged s opts)
  | .explain kind => Tazuna.Cli.explain kind
  | .version => printLine .engineVersion [(.version, Lean.Json.str Tazuna.version)]

end Tazuna.Cli

def main (args : List String) : IO Unit :=
  Tazuna.Cli.CliM.exit <| match Tazuna.Cli.Command.parse args with
    | some c => c.run
    | none =>
      let message := match args with
        | word :: _ =>
          if Tazuna.Cli.words.any (·.name == word) then Tazuna.Cli.usage
          else s!"no command is named {word}; {Tazuna.Cli.usage}"
        | [] => Tazuna.Cli.usage
      Tazuna.Cli.printLine (.usage .arguments) [(.message, Lean.Json.str message)]
