import Tazuna.Cli.Fields
import Tazuna.Cli.LineValid
import Tazuna.Trace.Line

namespace Tazuna.Cli

open Trace (Wire)

/-- The worst exit of the lines a command printed, which is its exit code. -/
abbrev CliM := ReaderT (IO.Ref Exit) IO

/-- Prints a line of the kind, which carries exactly the fields its slots give it and so reads as its kind explains
(`Kind.line_print`). -/
def emit {kind : Kind} (line : LineOf kind) : CliM Unit := do
  IO.println (kind.line line).1.print
  (← read).modify (·.max kind.info.exit)

/-- Runs a command and ends the process with the code of its worst line: the one way a run that is not stopped exits.
Where no line can be printed, as nothing reads the output any more, only the code says so.
`forceExit` skips C's own exit, which on some systems waits for a thread that is reading standard input. -/
def CliM.exit (c : CliM Unit) : IO Unit := do
  let worst ← IO.mkRef Exit.ok
  try
    try c.run worst
    catch e => (emit (LineOf.systemError (toString e))).run worst
    (← IO.getStdout).flush
  catch _ => worst.modify (·.max Kind.systemError.info.exit)
  IO.Process.forceExit (← worst.get).code.toUInt8

def internal (message : String) : CliM Unit := emit (LineOf.internalError message)

def stop {α : Type} (message : String) : CliM (Option α) := do
  internal message
  pure none

end Tazuna.Cli
