import Tazuna.Linter.Refs

/-! The `oneWriter` linter flags every reference to a function that creates, overwrites or deletes a file or directory,
starts a process, which can write files of its own, or moves the working directory every write target is relative to.
Only the modules in `writers` may make such references, and no option turns the linter off elsewhere: the engine
changes files only through `Tazuna.Dir`, whose operations take a place under a write target and never follow a symbolic
link. -/

namespace Tazuna.Linter

open Lean Elab Command

def changesFiles? (n : Name) : Bool :=
  [``IO.FS.writeFile, ``IO.FS.writeBinFile, ``IO.FS.withFile, ``IO.FS.Handle.mk, ``IO.FS.createDir,
    ``IO.FS.createDirAll, ``IO.FS.removeFile, ``IO.FS.removeDir, ``IO.FS.removeDirAll, ``IO.FS.rename,
    ``IO.FS.hardLink, ``IO.FS.createTempFile, ``IO.FS.withTempFile, ``IO.FS.createTempDir, ``IO.FS.withTempDir,
    ``IO.setAccessRights, ``IO.Process.spawn, ``IO.Process.output, ``IO.Process.run,
    ``IO.Process.setCurrentDir].contains n

/-- The modules that change files themselves. `Tazuna.Dir` is the engine's writer. The other two are developer tools, no
part of the engine: gen-dsl rewrites the repository's generated files, and smt-check runs its fake solvers and answer
caches in temporary directories it makes the working directory. -/
def writers : List Name := [`Tazuna.Dir, `GenDsl, `SmtCheck]

def oneWriterLinter : Linter where
  run _ := do
    if writers.contains (← getMainModule) || (← MonadLog.hasErrors) then return
    for (stx, n) in ← flaggedRefs changesFiles? do
      logErrorAt stx m!"`{n}` changes the file system or starts a process. The engine does both only through \
        Tazuna.Dir, under a write target."

initialize addLinter oneWriterLinter

end Tazuna.Linter
