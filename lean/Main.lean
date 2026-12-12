import Tazuna.Cli.Verify
import Tazuna.Cli.Final
import Tazuna.Cli.Explain
import Tazuna.Version

namespace Tazuna.Cli

/-- Runs a command on the spec of the root module `root`, read from the IR at `ir`, which the launcher converted the
module to. -/
def SpecCommand.run (root ir : String) (c : SpecCommand) : CliM Unit :=
  CheckedRoot.run root ir <| match c with
    | .check => Tazuna.Cli.check
    | .verify dir model => Tazuna.Cli.verify dir model
    | .staged route model opts => Tazuna.Cli.staged route model opts

/-- The line a command line no command takes prints. -/
def badLine (args : List String) : CliM Unit :=
  emit (LineOf.usageArguments (match args with
    | word :: _ =>
      if words.any (·.name == word) then usage
      else s!"no command is named {word}; {usage}"
    | [] => usage))

/-- What the engine is run for: its version, the root module a command line reads, or the command line. The launcher
passes `--ir <path>` before a line that reads a spec, and before no other; a run that breaks this is no user's. -/
def engine (args : List String) : CliM Unit :=
  if args == [versionFlag] then IO.println Tazuna.version
  else match args with
    | flag :: rest =>
      if flag == parseFlag then parsed rest fun
        -- Empty for a line that reads no spec, which the launcher hands on as it is.
        | .onSpec root _ => IO.println root
        | .explain _ => IO.println ""
      else if flag == irFlag then
        match rest with
        | ir :: line => parsed line fun
          | .onSpec root c => c.run root ir
          | .explain _ => internal s!"the launcher passed {irFlag} <path> to explain, which reads no spec"
        | [] => badLine args
      else parsed args fun
        | .explain kind => explain kind
        | .onSpec .. => internal s!"the launcher passed no {irFlag} <path> to {flag}, which reads a spec"
    | [] => badLine []
where
  parsed (line : List String) (run : Command → CliM Unit) : CliM Unit :=
    match Command.parse line with
    | some c => run c
    | none => badLine line

end Tazuna.Cli

def main (args : List String) : IO Unit := Tazuna.Cli.CliM.exit (Tazuna.Cli.engine args)
