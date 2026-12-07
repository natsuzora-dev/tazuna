import Tazuna.Linter.Refs

/-! The `oneWriter` linter flags every reference to a function that creates, overwrites or deletes a file or directory.
The engine changes files only through `Tazuna.Dir`, whose operations take a place under a write target and never follow
a symbolic link; those operations stay behind `set_option linter.tazuna.oneWriter false in`, and so does a developer
tool's own writing, which is no part of the engine. -/

namespace Tazuna.Linter

open Lean Elab Command

register_option linter.tazuna.oneWriter : Bool := {
  defValue := true
  descr := "flag functions that change the file system outside Tazuna.Dir"
}

def changesFiles? (n : Name) : Bool :=
  [``IO.FS.writeFile, ``IO.FS.writeBinFile, ``IO.FS.withFile, ``IO.FS.Handle.mk, ``IO.FS.createDir,
    ``IO.FS.createDirAll, ``IO.FS.removeFile, ``IO.FS.removeDir, ``IO.FS.removeDirAll, ``IO.FS.rename,
    ``IO.FS.createTempFile, ``IO.FS.withTempFile, ``IO.FS.createTempDir, ``IO.FS.withTempDir,
    ``IO.setAccessRights].contains n

def oneWriterLinter : Linter := refLinter linter.tazuna.oneWriter changesFiles? fun n =>
  m!"`{n}` changes the file system. The engine writes and deletes only through Tazuna.Dir, under a write target."

initialize addLinter oneWriterLinter

end Tazuna.Linter
