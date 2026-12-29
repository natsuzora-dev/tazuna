import Tazuna.Cli.Verify
import Tazuna.Cli.Final
import Tazuna.Cli.Generate
import Tazuna.Cli.Explain
import Tazuna.Version

namespace Tazuna.Cli

/-- Ends the process once the launcher is gone, such as by Ctrl-C or a closed terminal, with every z3 it runs: nobody
would read the rest of the run. Erlang starts the engine in a session of its own, so no signal of the terminal reaches
it, and the end of its standard input is what tells it. -/
def watchLauncher (solver : IO (Option Smt.Solver)) : IO Unit := do
  let stdin ← IO.getStdin
  let _ ← IO.asTask (prio := .dedicated) do
    repeat if (← stdin.read 1).isEmpty then break
    if let some s := ← solver then s.stop
    IO.Process.forceExit (α := Unit) Kind.systemError.info.exit.code.toUInt8

def SpecCommand.run (root ir : String) (watched : Bool) (c : SpecCommand) : CliM Unit := do
  let run ← match c with
    | .check => start Tazuna.Cli.check
    | .verify dir model => start (Tazuna.Cli.verify dir model)
    | .generate model seed => start (Tazuna.Cli.generate model seed)
    | .prove model opts => solving (Tazuna.Cli.prove · model opts)
    | .explore model opts => solving (Tazuna.Cli.explore · model opts)
  CheckedRoot.run root ir run
where
  start {α : Type} (run : α) (solver : IO (Option Smt.Solver) := pure none) : IO α := do
    if watched then watchLauncher solver
    return run
  /-- Finds the solver while the spec loads, as that hashes z3, a file of many megabytes. -/
  solving {α : Type} (run : Task (Except IO.Error Smt.Solver) → α) : IO α := do
    let solver ← IO.asTask (prio := .dedicated) Smt.Solver.find
    start (run solver) (return (← IO.wait solver).toOption)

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
        | ir :: line =>
          let watched := line.head? == some watchFlag
          parsed (if watched then line.tail else line) fun
          | .onSpec root c => c.run root ir watched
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
