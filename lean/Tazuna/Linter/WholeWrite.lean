import Tazuna.Linter.Refs

/-! The `wholeWrite` linter flags every reference to a function that writes a file in place. A file a later run reads
(cache files, traces, snapshots) is written through `Smt.writeWhole`, renamed over its name once whole, so a killed or
concurrent run never leaves part of one for the next run to read. `writeWhole` itself stays behind
`set_option linter.tazuna.wholeWrite false in`. -/

namespace Tazuna.Linter

open Lean Elab Command

register_option linter.tazuna.wholeWrite : Bool := {
  defValue := true
  descr := "flag functions that write a file in place instead of through Smt.writeWhole"
}

/-- Whether the constant writes a file in place. -/
def inPlaceWrite? (n : Name) : Bool :=
  n == ``IO.FS.writeFile || n == ``IO.FS.writeBinFile || n == ``IO.FS.withFile || n == ``IO.FS.Handle.mk

def wholeWriteLinter : Linter := refLinter linter.tazuna.wholeWrite inPlaceWrite? fun n =>
  m!"`{n}` writes the file in place, so a killed or concurrent run can leave part of it. Write through Smt.writeWhole."

initialize addLinter wholeWriteLinter

end Tazuna.Linter
