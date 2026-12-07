import Tazuna.Cli.Test
import Tazuna.Cli.Lifecycle
import Tazuna.Cli.Explain
import Tazuna.Version

open Tazuna.Cli in
def commandOf : List String → Option (CliM Unit)
  | [] => some (printLine .engineVersion [(.version, Lean.Json.str Tazuna.version)])
  | ["check", root, "--ir", path] => some (CheckedRoot.run root path check)
  | ["test", root, "--ir", path] => some (CheckedRoot.run root path (test root false))
  | ["test", root, "--update", "--ir", path] => some (CheckedRoot.run root path (test root true))
  | ["verify", root, dir, "--ir", path] => some (CheckedRoot.run root path (verify root dir none))
  | ["verify", root, dir, "--model", m, "--ir", path] => some (CheckedRoot.run root path (verify root dir (some m)))
  | "prove" :: root :: rest => (optionsOf rest).map fun (opts, path) => CheckedRoot.run root path (prove root opts)
  | "explore" :: root :: dir :: rest => (optionsOf rest).map fun (opts, path) => CheckedRoot.run root path (explore root dir opts)
  | "search" :: root :: dir :: rest => (optionsOf rest).map fun (opts, path) => CheckedRoot.run root path (search root dir opts)
  | ["explain"] => some (explain none)
  | ["explain", kind] => some (explain (some kind))
  | _ => none

def main (args : List String) : IO Unit :=
  Tazuna.Cli.CliM.exit <| match commandOf args with
    | some c => c
    | none =>
      let message := match args with
        | command :: _ =>
          if command ∈ Tazuna.Cli.rootCommands || command == "explain" then Tazuna.Cli.usage
          else s!"no command is named {command}; {Tazuna.Cli.usage}"
        | [] => Tazuna.Cli.usage
      Tazuna.Cli.printLine (.usage .arguments) [(.message, Lean.Json.str message)]
