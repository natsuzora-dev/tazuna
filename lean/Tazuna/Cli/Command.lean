import Tazuna.Linter

namespace Tazuna.Cli

/-- The commands that read a spec. Each takes the spec's root module first, which the launcher converts to the IR
before it runs the engine with `--ir`; it hands every other command line to the engine as it is. -/
def rootCommands : List String := ["check", "test", "verify", "prove", "explore", "search"]

def usage : String :=
  "usage: check <root> | test <root> [--update] | verify <root> <traces-dir> [--model <name>] | " ++
    "prove <root> [--model <name>] [--only <prefix>] [--jobs <n>] [--timeout <seconds>] | " ++
    "explore <root> <traces-dir> [--model <name>] [--only <prefix>] [--jobs <n>] [--timeout <seconds>] | " ++
    "search <root> <traces-dir> [--model <name>] [--only <prefix>] [--jobs <n>] [--timeout <seconds>] | " ++
    "explain [<kind>]"

end Tazuna.Cli
