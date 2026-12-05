import Tazuna.Linter

namespace Tazuna.Cli

/-- The commands that read a spec. Each takes the spec's root module first, which the launcher converts to the IR
before it runs the engine with `--ir`; it hands every other command line to the engine as it is. -/
def rootCommands : List String := ["check", "test", "verify", "prove", "explore", "search"]

end Tazuna.Cli
