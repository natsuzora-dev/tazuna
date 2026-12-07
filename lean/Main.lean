import Tazuna.Cli.Test
import Tazuna.Cli.Lifecycle
import Tazuna.Cli.Explain
import Tazuna.Version

open Tazuna.Cli in
def commandOf : List String → Option (CliM Unit)
  | [] => some (printLine .engineVersion [(.version, Lean.Json.str Tazuna.version)])
  | ["check", root, "--ir", path] => some (check root path)
  | ["test", root, "--ir", path] => some (test root path false)
  | ["test", root, "--update", "--ir", path] => some (test root path true)
  | ["verify", root, dir, "--ir", path] => some (verify root dir path none)
  | ["verify", root, dir, "--model", m, "--ir", path] => some (verify root dir path (some m))
  | "prove" :: root :: rest => (optionsOf rest).map fun (opts, path) => prove root path opts
  | "explore" :: root :: dir :: rest => (optionsOf rest).map fun (opts, path) => explore root dir path opts
  | "search" :: root :: dir :: rest => (optionsOf rest).map fun (opts, path) => search root dir path opts
  | ["explain"] => some (explain none)
  | ["explain", kind] => some (explain (some kind))
  | _ => none

def usage : String :=
  "usage: check <root> | test <root> [--update] | verify <root> <traces-dir> [--model <name>] | " ++
    "prove <root> [--model <name>] [--only <prefix>] [--jobs <n>] [--timeout <seconds>] | " ++
    "explore <root> <traces-dir> [--model <name>] [--only <prefix>] [--jobs <n>] [--timeout <seconds>] | " ++
    "search <root> <traces-dir> [--model <name>] [--only <prefix>] [--jobs <n>] [--timeout <seconds>] | " ++
    "explain [<kind>]"

def main (args : List String) : IO UInt32 :=
  Tazuna.Cli.CliM.exitCode <| match commandOf args with
    | some c => c
    | none =>
      let message := match args with
        | command :: _ =>
          if command ∈ Tazuna.Cli.rootCommands || command == "explain" then usage
          else s!"no command is named {command}; {usage}"
        | [] => usage
      Tazuna.Cli.printLine (.usage .arguments) [(.message, Lean.Json.str message)]
