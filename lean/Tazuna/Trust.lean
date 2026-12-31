-- All of the toolchain, so that each `@[export]` an `@[extern]` may bind is here to be read, wherever the root imports.
import Lean
import Std
import Tazuna.Linter

/-! The trusted base is Lean's kernel, compiler and library (the modules the toolchain's own library directory holds),
and nothing this package declares adds to it, whatever its name or namespace, private ones included. A module that imports an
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
directories it makes the working directory. Their compiled code may reach a native action; what it calls outside them
may not. -/
def writers : List Name := [`Tazuna.Dir, `GenDsl, `SmtCheck]

/-- The module of the engine of 0.10.0 that starts z3, and the native actions its own code may call: it starts a
process, writes to its pipe and reads a line from it. It may do nothing else, so what else it reaches is refused as in
any other module. That it starts one file only is said by its text, as what `Tazuna.Dir` writes is. -/
def starter : Name × List Name :=
  (`Next.Z3, [``IO.Process.spawn, ``IO.FS.Handle.putStr, ``IO.FS.Handle.flush, ``IO.FS.Handle.getLine])

/-- The declaration the compiler made the compiled function `n` from: `n` without the components it adds to its copies
and specializations, such as `f._redArg`, `f._boxed` or `f._at_.g.spec_1`. Only for naming `n` in a message: the
module `n`'s compiled code is in says what it is. -/
def compiledBase (n : Name) : Name :=
  let strip (n : Name) := (n.components.takeWhile fun c => !c.toString.startsWith "_").foldl (· ++ ·) .anonymous
  match privatePrefix? n with
  | some p => p ++ strip (privateToUserName n)
  | none => strip n

/-- Each compiled function, with the modules whose own compiled code defines it and that code: this module and each
module it imports. A name says nothing of where its code is: the compiler names a copy after the declaration it
copies and the one it copies it for (`List.forIn'.loop._at_.Tazuna.Dir.Place.clear.spec_2` is `Tazuna.Dir`'s), and
a module may declare a name another module's compiler made, so a function is a module's only when no other module
defines it. -/
def compiledCode (env : Environment) : Std.HashMap Name (Array (Name × IR.Decl)) := Id.run do
  let mut code : Std.HashMap Name (Array (Name × IR.Decl)) := {}
  for hi : i in [:env.header.moduleNames.size] do
    let mut own : NameSet := {}
    -- The full code first, then the stand-ins a module's olean keeps in place of the code it does not export.
    for d in IR.declMapExt.getModuleIREntries env i ++ IR.declMapExt.getModuleEntries env i do
      if own.contains d.name then continue
      own := own.insert d.name
      code := add code d.name (env.header.moduleNames[i], d)
  return (IR.declMapExt.getState env).foldl (init := code) fun code n d => add code n (env.mainModule, d)
where
  add code n o := code.alter n fun
    | some os => some (os.push o)
    | none => some #[o]

/-- The one module whose compiled code defines `n`, and that code. -/
def owner (code : Std.HashMap Name (Array (Name × IR.Decl))) (n : Name) : Option (Name × IR.Decl) :=
  match code.get? n with
  | some #[o] => some o
  | _ => none

/-- The modules `env` imports that are Lean's toolchain: those whose `.olean` an import reads from the toolchain's own
library directory. A module's name says nothing of where it comes from: a package may name one `Lean.Foo`, and the
package builds it into a directory of its own. -/
def toolchainModules (env : Environment) : IO NameSet := do
  let lib := (← IO.FS.realPath (← getLibDir (← getBuildDir))).components
  env.header.moduleNames.foldlM (init := {}) fun found m => do
    let olean ← IO.FS.realPath (← findOLean m)
    return if lib.isPrefixOf olean.components then found.insert m else found

/-- `n` binds native code with `@[extern]` and may act on the world: compiled code acts on it only through these. The
type of a native function is only a claim about its C code, so only the toolchain's are believed: one declared
elsewhere may act whatever its type says, and a toolchain one acts when its type is an action, or when it runs
compiled code it looks up by name (`lean_eval_const`, which `Lean.Environment.evalConst` calls), whatever that code
does. -/
def nativeAction (env : Environment) (toolchain : NameSet) (code : Std.HashMap Name (Array (Name × IR.Decl)))
    (n : Name) : Bool :=
  isExtern env n && (!(owner code n).any (toolchain.contains ·.1) ||
    getExternNameFor env `c n == some "lean_eval_const" ||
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
    ``System.FilePath.readDir, ``IO.appPath, ``IO.getEnv, ``IO.getStdin, ``IO.getStdout, ``IO.getStderr, ``IO.setStdout,
    ``IO.setStderr, ``IO.setStdin, ``IO.getNumHeartbeats, ``IO.setNumHeartbeats, ``IO.getTID, ``IO.getTaskState,
    ``IO.initializing, ``IO.monoMsNow, ``IO.monoNanosNow, ``IO.wait, ``IO.Process.exit, ``IO.Process.forceExit,
    ``BaseIO.asTask, ``BaseIO.mapTask, ``Runtime.markPersistent]

/-- The toolchain declaration whose Lean `@[export]` gives each C name, so that an `@[extern]` binding that name runs it. -/
def exporters (env : Environment) (toolchain : NameSet) : Std.HashMap String Name := Id.run do
  let mut found := {}
  for hi : i in [:env.header.moduleNames.size] do
    if toolchain.contains env.header.moduleNames[i] then
      for (n, e) in exportAttr.ext.getModuleEntries env i do
        if let .str _ c := e then found := found.insert c n
  return found

/-- The compiled functions to answer for, and for each compiled function that reaches a native action not `harmless`,
or a function no one module's compiled code defines, the action and the calls to it: the walk starts at `roots` and
follows every call and every function a closure is made of. A function is the module whose compiled code defines it,
whatever its name, and an `@[extern]` whose C name a toolchain `@[export]` gives is that Lean code, walked on. The
walk goes on through the `writers`' code, but no path goes through it, and each function outside them and the
toolchain that the writers call is answered for, as each root outside the writers is. What the `starter` may call
leads nowhere from its own code. The paths are found backwards,
so a cycle of calls costs nothing extra, and each path is a shortest one. -/
def nativePaths (env : Environment) (toolchain : NameSet) (code : Std.HashMap Name (Array (Name × IR.Decl)))
    (roots : List Name) : List Name × NameMap (Name × List Name) := Id.run do
  let exported := exporters env toolchain
  let module (n : Name) := (owner code n).map (·.1)
  let written (n : Name) := (module n).any writers.contains
  let mut calls : NameMap (Array Name) := {}
  let mut actions : List Name := []
  let mut answered := roots.filter (!written ·)
  let mut todo := roots
  repeat
    let m :: rest := todo | break
    todo := rest
    if calls.contains m then continue
    let mut next := #[]
    if harmless.contains m && (module m).any toolchain.contains then
      pure ()
    else if let some e := (getExternNameFor env `c m).bind exported.get? then
      next := #[e]
    else if nativeAction env toolchain code m then
      actions := m :: actions
    else if isExtern env m then
      pure ()
    else if let some (_, d) := owner code m then
      next := IR.collectUsedDecls env [d]
    else
      actions := m :: actions
    if module m == some starter.1 then next := next.filter (!starter.2.contains ·)
    if written m then
      answered := next.toList.filter (fun n => !written n && !(module n).any toolchain.contains) ++ answered
    calls := calls.insert m next
    todo := next.toList ++ todo
  let callers : NameMap (List Name) := calls.foldl (init := {}) fun acc m ns =>
    if written m then acc else ns.foldl (init := acc) fun acc n => acc.alter n (some <| m :: ·.toList.flatten)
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
  return (answered.eraseDups, paths)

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
  let toolchain ← toolchainModules env
  let skipped (m : Name) := toolchain.contains m || done.any (·.isPrefixOf m)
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

/-- No compiled code that runs when the executable `root` runs, outside the `writers`, reaches a native action that may
change files, start a process or load code, but through `Tazuna.Dir`, or `Next.Z3` to start z3; none is an
`@[export]`, which the walk would not see called; and no two modules' compiled code defines one name. What runs is the
`main` of whichever module `root` links defines it and, at startup, each initializer and each constant of a module
`root` links, and what they reach: an elaborator or a macro the root's modules declare runs only while they build. The toolchain's own initializers and constants are the trusted base's.
Without a root, it is all of this module's compiled code. It reads the code that runs, after macros, elaborators and
the compiler, so no spelling of the source hides a call. A root it passes is recorded, for
`#tazuna_writes_checked`. -/
syntax "#check_tazuna_writes" (ppSpace ident)? : command

/-- The roots `#check_tazuna_writes` passed in the modules this one imports. -/
initialize writesChecked : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun es => es.foldl (fun s ns => ns.foldl NameSet.insert s) {} }

elab_rules : command
  | `(#check_tazuna_writes $[$root]?) => do
  let env ← getEnv
  let code := compiledCode env
  let toolchain ← toolchainModules env
  let linked ← match root with
    | some r =>
      unless env.header.moduleNames.contains r.getId do throwError "this module does not import {r.getId}"
      pure (importClosure env r.getId)
    | none => pure (NameSet.empty.insert env.mainModule)
  let mut compiled := #[]
  let mut roots := []
  let mut writing := #[]
  for (n, ds) in code do
    let ms := ds.map (·.1)
    unless ms.any fun m => linked.contains m && !toolchain.contains m do continue
    if ms.size > 1 then
      writing := writing.push m!"{n} is compiled in each of {ms.toList}, so its name says not which code runs"
      continue
    let some (_, d) := ds[0]? | continue
    compiled := compiled.push n
    if root.isNone || n == `main ||
        (d matches .fdecl .. && d.params.isEmpty) || isIOUnitInitFn env n then
      roots := n :: roots
    if let some f := getInitFnNameFor? env n then roots := f :: roots
  let (answered, paths) := nativePaths env toolchain code roots
  let mut named : NameSet := {}
  for n in compiled do
    if let some c := getExportNameFor? env n then
      writing := writing.push m!"{n} is exported as {c}, so it may stand in for the toolchain's C code of that name"
  -- A function before its copies, such as `f` before `f._boxed`, so that a message names the one the source declares.
  for n in answered.toArray.qsort (·.toString < ·.toString) do
    let some (a, p) := paths.find? n | continue
    if named.contains (compiledBase n) then continue
    named := named.insert (compiledBase n)
    writing := writing.push <| m!"{n} reaches {a}" ++ if p.length > 1 then m!" through {p.dropLast}" else m!""
  unless writing.isEmpty do
    throwError "only Tazuna.Dir changes files, starts a process or loads code, and Next.Z3 starts z3, but this \
      compiled code may too: \
      {MessageData.joinSep writing.toList ", "}"
  if let some r := root then modifyEnv (writesChecked.addEntry · r.getId)

/-- `#check_tazuna_writes` passed `root` in a module this one imports. -/
elab "#tazuna_writes_checked " root:ident : command => do
  unless (writesChecked.getState (← getEnv)).contains root.getId do
    throwError "no module this one imports passes #check_tazuna_writes {root.getId}"

/-- The toolchain's primitive tests of pointer identity, whose answer depends on how values happen to be laid out in
memory: a speed that rests on them rests on no proof. Every other test (`ptrEq`, `withPtrEq`, `List.mapMono`, ...) is
built on one of these. -/
def pointerPrimitive (n : Name) : Bool :=
  n.components.contains `ShareCommon || [``ptrAddrUnsafe, ``ST.Prim.Ref.ptrEq].contains n

/-- `ci` is an action of Lean's elaborator, a macro or a linter: it runs only while Lean elaborates a file, never in a
compiled executable's run. -/
def elaborates (ci : ConstantInfo) : Bool :=
  [``Lean.Elab.Command.CommandElabM, ``Lean.Elab.Command.CommandElab, ``Lean.Elab.TermElabM, ``Lean.Elab.Term.TermElab,
    ``Lean.Meta.MetaM, ``Lean.CoreM, ``Lean.Elab.Tactic.TacticM, ``Lean.Elab.Tactic.Tactic, ``Lean.MacroM, ``Lean.Macro,
    ``Lean.Elab.Command.Linter].any ci.type.getForallBody.getAppFn.isConstOf

/-- What running constant `c` may run: the constants its value names and its `implemented_by` code. A theorem
runs nothing. -/
def mayRun (env : Environment) (c : Name) : List Name :=
  let value := match env.find? c with
    | some (.thmInfo _) | none => []
    | some ci => match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.toList
      | none => []
  match Compiler.getImplementedBy? env c with
  | some i => i :: value
  | none => value

/-- Each constant reached from `seeds` through `mayRun` that may run a pointer primitive, with the constant it runs
next on the way there (none for a primitive). -/
def pointerTests (env : Environment) (seeds : List Name) : NameMap (Option Name) := Id.run do
  -- A constant no visited constant runs has no entry.
  let mut users : NameMap (List Name) := {}
  let usersOf (users : NameMap (List Name)) (d : Name) : List Name := match users.get? d with
    | some cs => cs
    | none => []
  let mut seen : NameSet := {}
  let mut todo := seeds
  repeat
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    for d in mayRun env c do
      users := users.insert d (c :: usersOf users d)
      unless seen.contains d do todo := d :: todo
  let mut found : NameMap (Option Name) := {}
  let mut queue : List Name := []
  for c in seen do
    if pointerPrimitive c then
      found := found.insert c none
      queue := c :: queue
  repeat
    let d :: rest := queue | break
    queue := rest
    for c in usersOf users d do
      unless found.contains c do
        found := found.insert c (some d)
        queue := c :: queue
  return found

/-- The way from `c` to the pointer primitive it may run, no longer than `found` is large. -/
def pointerPath (found : NameMap (Option Name)) (c : Name) : List Name := go found.size c
where
  go : Nat → Name → List Name
    | k + 1, c => match found.find? c with
      | some (some d) => c :: go k d
      | _ => [c]
    | 0, c => [c]

/-- No declaration of a module the executable `root` links (the root and what it imports) runs code no proof sees:
none is `unsafe`, `implemented_by` or `extern`, none is a `csimp` lemma (compiled code would run another definition
than the one proofs read), none outside the elaborator uses a test of pointer identity (Lean's elaborator runs them
itself, as `Name.quickCmp` does), none is opaque (a `partial def` is, and so is a value
an initializer sets), and none is an initializer, which runs at startup outside any proof, but one that only registers
a linter or an option. -/
elab "#check_tazuna_links " root:ident : command => do
  let env ← getEnv
  unless env.header.moduleNames.contains root.getId do throwError "this module does not import {root.getId}"
  let linked := importClosure env root.getId
  let toolchain ← toolchainModules env
  let csimps := (Compiler.CSimp.ext.getState env).map.fold (init := ({} : NameSet)) fun acc _ e => acc.insert e.thmName
  let own := env.constants.toList.filter fun (n, _) =>
    ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).any fun m =>
      linked.contains m && !toolchain.contains m
  let pointer := pointerTests env (own.flatMap fun (_, ci) => ci.getUsedConstantsAsSet.toList)
  let mut bad : Array MessageData := #[]
  for (n, ci) in own do
    if ci.isUnsafe then bad := bad.push m!"{n} is unsafe"
    if let some i := Compiler.getImplementedBy? env n then bad := bad.push m!"{n} is implemented by {i}"
    if isExtern env n then bad := bad.push m!"{n} is extern"
    if csimps.contains n then bad := bad.push m!"{n} is a csimp lemma"
    if registers env n then continue
    unless elaborates ci do
      for c in ci.getUsedConstantsAsSet.toList do
        if pointer.contains c then
          bad := bad.push m!"{n} uses {c}, which tests pointer identity through {pointerPath pointer c}"
    if ci matches .opaqueInfo _ then bad := bad.push m!"{n} is opaque, as a partial def or an initialized value is"
    if isIOUnitInitFn env n || hasInitAttr env n then bad := bad.push m!"{n} is an initializer"
  unless bad.isEmpty do throwError "{root.getId} links code no proof sees: {MessageData.joinSep bad.toList ", "}"
