import Tazuna.Linter

namespace Tazuna.Cli

/-- The commands that read a spec. Each takes the spec's root module first, which the launcher converts to the IR
before it runs the engine with `--ir`; it hands every other command line to the engine as it is. -/
def rootCommands : List String := ["check", "test", "verify", "prove", "explore", "search"]

def usage : String :=
  "usage: check <root> | test <root> [--update] | verify <root> <traces-dir> [--model <name>] | " ++
    "prove <root> [--model <name>] [--only <prefix>] [--jobs <n>] | " ++
    "explore <root> <traces-dir> [--model <name>] [--only <prefix>] [--jobs <n>] | " ++
    "search <root> <traces-dir> [--model <name>] [--only <prefix>] [--jobs <n>] | " ++
    "explain [<kind>]"

structure Options where
  model : Option String := none
  only : Option String := none
  /-- The solver questions run at once; 0 would run none, so it is positive. -/
  jobs : { n : Nat // 0 < n } := ⟨4, by decide⟩

def optionsOf : List String → Option (Options × String) :=
  go {}
where
  go (o : Options) : List String → Option (Options × String)
    | ["--ir", path] => some (o, path)
    | "--model" :: m :: rest => go { o with model := some m } rest
    | "--only" :: p :: rest => go { o with only := some p } rest
    | "--jobs" :: n :: rest => n.toNat?.bind fun j => if h : 0 < j then go { o with jobs := ⟨j, h⟩ } rest else none
    | _ => none

end Tazuna.Cli
