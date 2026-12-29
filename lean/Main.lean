import Tazuna.Cli.Verify
import Tazuna.Cli.Final
import Tazuna.Cli.Generate
import Tazuna.Cli.Explain
import Tazuna.Version

namespace Tazuna.Cli

def SpecCommand.run (root ir : String) (c : SpecCommand) : CliM Unit := do
  let run ← match c with
    | .check => pure Tazuna.Cli.check
    | .verify dir model => pure (Tazuna.Cli.verify dir model)
    | .generate model seed => pure (Tazuna.Cli.generate model seed)
    | .prove model opts => pure (Tazuna.Cli.prove (← findSolver) model opts)
    | .explore model opts => pure (Tazuna.Cli.explore (← findSolver) model opts)
  CheckedRoot.run root ir run
where
  /-- Finds the solver while the spec loads, as that hashes z3, a file of many megabytes. -/
  findSolver := IO.asTask (prio := .dedicated) Smt.Solver.find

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
