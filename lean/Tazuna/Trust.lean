-- All of the toolchain, so that each `@[export]` an `@[extern]` may bind is here to be read, wherever the root imports.
import Lean
import Std
import Tazuna.Linter

/-! The trusted base is Lean's kernel, compiler and library (the modules `Init`, `Std` and `Lean`), and nothing this
package declares adds to it, whatever its name or namespace, private ones included. A module that imports an
executable's root runs these checks on it: `Tazuna.Axioms` for the engine, and `Trust/<root>.lean` for each developer
tool. -/

namespace Tazuna.Trust

open Lean

/-- The initializer of `n` (or `n` itself, an initializer) only registers a linter or an option, which
`register_option` declares: the elaborator runs it, and at the engine's startup it adds to a table the engine never
reads. -/
def registers (env : Environment) (n : Name) : Bool :=
  let init := match getInitFnNameFor? env n with
    | some f => f
    | none => n
  ((env.find? init).bind (·.value?)).any fun v =>
    [``Lean.Elab.Command.addLinter, ``Lean.Option.register].any v.getAppFn.isConstOf

/-- The modules that change files themselves. `Tazuna.Dir` is the engine's writer, whose operations take a place under a
write target and never follow a symbolic link. The other two are developer tools, no part of the engine: gen-dsl
rewrites the repository's generated files, and smt-check runs its fake solvers and answer caches in temporary
directories it makes the working directory. -/
def writers : List Name := [`Tazuna.Dir, `GenDsl, `SmtCheck]

/-- The declaration the compiler made the compiled function `n` from: `n` without the components it adds to its copies
and specializations, such as `f._redArg`, `f._boxed` or `f._at_.g.spec_1`. Only for naming `n` in a message: the
module `n`'s compiled code is in says what it is. -/
def compiledBase (n : Name) : Name :=
  let strip (n : Name) := (n.components.takeWhile fun c => !c.toString.startsWith "_").foldl (· ++ ·) .anonymous
  match privatePrefix? n with
  | some p => p ++ strip (privateToUserName n)
  | none => strip n

/-- `n` binds native code with `@[extern]` and may act on the world: compiled code acts on it only through these. The
type of a native function is only a claim about its C code, so only the toolchain's are believed: one declared
elsewhere may act whatever its type says, and a toolchain one acts when its type is an action. -/
def nativeAction (env : Environment) (n : Name) : Bool :=
  isExtern env n && (!Tazuna.Linter.toolchain env n ||
    (env.find? n).any fun ci => [``IO, ``BaseIO, ``EIO].any ci.type.getForallBody.getAppFn.isConstOf)

/-- The toolchain's native actions that create, overwrite or delete no file or directory, move no working directory
(every write target is relative to it), start no process (which can write files of its own) and load no code, and its
functions that open a file only to read it, which stop the walk before the `IO.FS.Handle.mk` they call: an allow-list
of exact declarations, so a native action a new toolchain adds counts as a writer until it is read and listed here. A
handle or a child process comes only from a writer, or from a reading function that keeps it. -/
def harmless : List Name :=
  [``IO.FS.Handle.read, ``IO.Process.Child.wait, ``IO.Process.Child.kill, ``IO.Promise.new, ``IO.Promise.resolve,
    ``Std.BaseMutex.new, ``Std.BaseMutex.lock, ``Std.BaseMutex.unlock,
    ``IO.FS.readFile, ``IO.FS.readBinFile, ``IO.FS.lines, ``IO.FS.realPath, ``System.FilePath.metadata,
    ``System.FilePath.readDir, ``IO.appPath, ``IO.getEnv, ``IO.getStdout, ``IO.getStderr, ``IO.setStdout,
    ``IO.setStderr, ``IO.setStdin, ``IO.getNumHeartbeats, ``IO.setNumHeartbeats, ``IO.getTID, ``IO.getTaskState,
    ``IO.initializing, ``IO.monoMsNow, ``IO.monoNanosNow, ``IO.wait, ``IO.Process.exit, ``BaseIO.asTask,
    ``BaseIO.mapTask, ``Runtime.markPersistent]

/-- The toolchain declaration whose Lean `@[export]` gives each C name, so that an `@[extern]` binding that name runs it. -/
def exporters (env : Environment) : Std.HashMap String Name := Id.run do
  let mut found := {}
  for hi : i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i].getRoot ∈ [`Init, `Std, `Lean] then
      for (n, e) in exportAttr.ext.getModuleEntries env i do
        if let .str _ c := e then found := found.insert c n
  return found

/-- For each compiled function `roots` reach that reaches a native action not `harmless`, or a function whose
compiled code is nowhere, through compiled code entering no code of `Tazuna.Dir`, that function and the calls to it.
A compiled function is the module its compiled code is in, whatever its name, so neither a name under `Tazuna.Dir` nor
a toolchain name declared elsewhere passes; and an `@[extern]` whose C name a toolchain `@[export]` gives is that Lean
code, walked on. The paths are found backwards, so a cycle of calls costs nothing extra, and each path is a shortest
one. -/
def nativePaths (env : Environment) (roots : List Name) : NameMap (Name × List Name) := Id.run do
  let exported := exporters env
  let mut calls : NameMap (Array Name) := {}
  let mut actions : List Name := []
  let mut todo := roots
  repeat
    let m :: rest := todo | break
    todo := rest
    if calls.contains m then continue
    let module := (env.getModuleIdxFor? m).bind (env.header.moduleNames[·.toNat]?)
    let mut next := #[]
    if module == some `Tazuna.Dir || harmless.contains m && Tazuna.Linter.toolchain env m then
      pure ()
    else if let some e := (getExternNameFor env `c m).bind exported.get? then
      next := #[e]
    else if nativeAction env m then
      actions := m :: actions
    else if isExtern env m then
      pure ()
    else if let some d := IR.findEnvDecl env m then
      next := IR.collectUsedDecls env [d]
    else
      actions := m :: actions
    calls := calls.insert m next
    todo := next.toList ++ todo
  let callers : NameMap (List Name) := calls.foldl (init := {}) fun acc m ns =>
    ns.foldl (init := acc) fun acc n => acc.alter n (some <| m :: ·.toList.flatten)
  let mut paths : NameMap (Name × List Name) := actions.foldl (init := {}) fun acc a => acc.insert a (a, [])
  let mut reached := actions
  repeat
    if reached.isEmpty then break
    let mut next := []
    for n in reached do
      let some (a, p) := paths.find? n | continue
      for m in (callers.find? n).toList.flatten do
        unless paths.contains m do
          paths := paths.insert m (a, n :: p)
          next := m :: next
    reached := next
  return paths

/-- `root` and the modules it imports, directly or not. -/
def importClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let imports : NameMap (Array Import) := (env.header.moduleNames.zip env.header.moduleData).foldl
    (init := {}) fun m (n, d) => m.insert n d.imports
  let mut found : NameSet := {}
  let mut todo := [root]
  repeat
    let m :: rest := todo | break
    todo := rest
    if found.contains m then continue
    found := found.insert m
    let some is := imports.find? m | continue
    todo := (is.map (·.module)).toList ++ todo
  return found

end Tazuna.Trust

open Lean Elab Command Tazuna.Trust Tazuna.Linter

/-- The kernel accepts every declaration of a module of this package, but those under the prefixes after `except`,
which `Tazuna.Axioms` checks, and none rests on an axiom beyond Lean's standard three. Elaboration adds a declaration
without the kernel under `debug.skipKernelTC`, or through `addDeclWithoutChecking` in a metaprogram, and the axioms
read off such a declaration mean nothing; so this sends each one to the kernel again, onto the modules the checked ones
import, as `leanchecker` does. Each of those modules also runs tazuna's linters, by importing `Tazuna.Linter`, whose
initializers add them. -/
syntax "#check_tazuna_axioms" (" except" ident+)? : command

elab_rules : command
  | `(#check_tazuna_axioms $[except $done*]?) => do
  let env ← getEnv
  let done : Array Name := match done with
    | some d => d.map TSyntax.getId
    | none => #[]
  let skipped (m : Name) := m.getRoot ∈ [`Init, `Std, `Lean] || done.any (·.isPrefixOf m)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in env.constants.map₁.toList do
    let some m := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) | continue
    unless skipped m do decls := decls.insert n ci
  if decls.isEmpty then throwError "no module this one imports declares anything to check"
  let base ← importModules (env.header.moduleNames.filter skipped |>.map ({ module := · })) {}
  try discard <| base.toKernelEnv.replay decls
  catch e => throwError "the kernel rejects a declaration it did not check during elaboration: {e.toMessageData}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, _) in decls do
    for a in ← liftCoreM (collectAxioms n) do
      unless allowed.contains a do throwError "{n} depends on the axiom {a}"
  let linters := importClosure env `Tazuna.Linter
  let unlinted := env.header.moduleNames.filter fun m =>
    !skipped m && !linters.contains m && !(importClosure env m).contains `Tazuna.Linter
  unless unlinted.isEmpty do
    throwError "these modules do not import Tazuna.Linter, so its linters skip them: {unlinted.toList}"

/-- No compiled code that `root` links (without a root, this module's own), but the `writers`', reaches a native action
that may change files, start a process or load code, but through `Tazuna.Dir`, and none is an `@[export]`, which the
walk would not see called. It reads the code that runs, after macros, elaborators and the compiler, so no spelling of
the source hides a call. -/
elab "#check_tazuna_writes" root:(ppSpace ident)? : command => do
  let env ← getEnv
  let mut compiled := []
  if let some r := root then
    unless env.header.moduleNames.contains r.getId do throwError "this module does not import {r.getId}"
    let linked := importClosure env r.getId
    for hi : i in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[i]
      if linked.contains m && m.getRoot ∉ [`Init, `Std, `Lean] && !writers.contains m then
        compiled := (IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i).toList.map (·.name)
          ++ compiled
  else
    compiled := (IR.declMapExt.getState env).toList.map (·.1)
  let paths := nativePaths env compiled
  let mut writing := #[]
  let mut named : NameSet := {}
  for n in compiled do
    if let some c := getExportNameFor? env n then
      writing := writing.push m!"{n} is exported as {c}, so it may stand in for the toolchain's C code of that name"
    let some (a, p) := paths.find? n | continue
    if named.contains (compiledBase n) then continue
    named := named.insert (compiledBase n)
    writing := writing.push <| m!"{n} reaches {a}" ++ if p.length > 1 then m!" through {p.dropLast}" else m!""
  unless writing.isEmpty do
    throwError "only Tazuna.Dir changes files, starts a process or loads code, but this compiled code may too: \
      {MessageData.joinSep writing.toList ", "}"

/-- No declaration of a module the executable `root` links (the root and what it imports) runs code no proof sees:
none is `unsafe`, `implemented_by` or `extern`, none is opaque (a `partial def` is, and so is a value an initializer
sets), and none is an initializer, which runs at startup outside any proof, but one that only registers a linter or an
option. -/
elab "#check_tazuna_links " root:ident : command => do
  let env ← getEnv
  unless env.header.moduleNames.contains root.getId do throwError "this module does not import {root.getId}"
  let linked := importClosure env root.getId
  let mut bad : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    let some module := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) | continue
    unless linked.contains module && !toolchain env n do continue
    if ci.isUnsafe then bad := bad.push m!"{n} is unsafe"
    if let some i := Compiler.getImplementedBy? env n then bad := bad.push m!"{n} is implemented by {i}"
    if isExtern env n then bad := bad.push m!"{n} is extern"
    if registers env n then continue
    if ci matches .opaqueInfo _ then bad := bad.push m!"{n} is opaque, as a partial def or an initialized value is"
    if isIOUnitInitFn env n || hasInitAttr env n then bad := bad.push m!"{n} is an initializer"
  unless bad.isEmpty do throwError "{root.getId} links code no proof sees: {MessageData.joinSep bad.toList ", "}"
