import Lean.Compiler.IR.CompilerM
import Lean.Compiler.IR.EmitUtil
import Tazuna.Linter.Refs

/-! The `oneWriter` linter flags every reference to a toolchain function that can create, overwrite or delete a file or
directory, start a process, which can write files of its own, or move the working directory every write target is
relative to. Only the modules in `writers` may make such references, and no option turns the linter off elsewhere: the
engine changes files only through `Tazuna.Dir`, whose operations take a place under a write target and never follow a
symbolic link. -/

namespace Tazuna.Linter

open Lean Elab Command

/-- An action of the toolchain's file system, process or code-emitting functions, or one of the two others that change
files or the working directory: every function that does either is one of these or calls one. A function generic in
its monad acts through the actions it calls. -/
def primitive (env : Environment) (n : Name) : Bool :=
  ([`IO.FS, `IO.Prim, `IO.Process, `LLVM].any (·.isPrefixOf n) && action ||
    [``Lean.CompactedRegion.save, `Std.Internal.UV.System.chdir].contains n)
where
  action := match env.find? n with
    | some ci => [``IO, ``BaseIO, ``EIO].any ci.type.getForallBody.getAppFn.isConstOf
    | none => false

/-- The actions among `primitive`'s that change no file, directory or working directory and start nothing: they read,
or they act on a stream, a handle or a child process, which only a flagged function makes. -/
def readOnly (n : Name) : Bool :=
  [`IO.FS.Stream, `IO.FS.Handle, `IO.Process.Child].any (·.isPrefixOf n) && n != ``IO.FS.Handle.mk ||
  [``IO.FS.readFile, ``IO.FS.readBinFile, ``IO.FS.lines, ``IO.FS.realPath, ``IO.Process.getPID,
    ``IO.Process.getCurrentDir, ``IO.Process.exit, ``IO.Process.forceExit].contains n

/-- The declaration the compiler made `n` from: `n` without the components it adds to its copies and specializations,
such as `f._redArg`, `f._boxed` or `f._at_.g.spec_1`, and without a private prefix. -/
def compiledBase (n : Name) : Name :=
  ((privateToUserName n).components.takeWhile fun c => !c.toString.startsWith "_").foldl (· ++ ·) .anonymous

/-- A `primitive` that is not `readOnly`, reached from the toolchain function `n` through its compiled code and the
toolchain functions that code calls, but read-only ones; or none. `IO.setAccessRights` reaches
`IO.Prim.setAccessRights`, and `Lean.saveModuleData` reaches `Lean.CompactedRegion.save`. -/
def reachedWriter (env : Environment) (n : Name) : Option Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [n]
  repeat
    let m :: rest := todo | break
    todo := rest
    let b := compiledBase m
    if seen.contains m || readOnly b || !toolchain env b then continue
    seen := seen.insert m
    if primitive env b then return some b
    if let some d := IR.findEnvDecl env m then todo := (IR.collectUsedDecls env [d]).toList ++ todo
  return none

/-- The modules that change files themselves. `Tazuna.Dir` is the engine's writer. The other two are developer tools, no
part of the engine: gen-dsl rewrites the repository's generated files, and smt-check runs its fake solvers and answer
caches in temporary directories it makes the working directory. -/
def writers : List Name := [`Tazuna.Dir, `GenDsl, `SmtCheck]

def oneWriterLinter : Linter where
  run _ := do
    if writers.contains (← getMainModule) || (← MonadLog.hasErrors) then return
    let env ← getEnv
    let mut reached : NameMap (Option Name) := {}
    for (stx, n) in ← flaggedRefs (toolchain env) (macros := true) do
      let w ← match reached.find? n with
        | some w => pure w
        | none => pure (reachedWriter env n)
      reached := reached.insert n w
      let some w := w | continue
      logErrorAt stx m!"`{n}` changes the file system or starts a process, through `{w}`. The engine does both only \
        through Tazuna.Dir, under a write target."

initialize addLinter oneWriterLinter

end Tazuna.Linter
