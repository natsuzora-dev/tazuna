import Lean
import Std
import Tazuna.Linter

/-! The trusted base is Lean's kernel, compiler and library (the modules the toolchain's own library directory holds),
and nothing this package declares adds to it, whatever its name or namespace, private ones included.
`Tazuna.Axioms` runs these checks on the engine, all of its modules and its executable, and `Trust/<root>.lean` on each
developer tool. -/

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

/-- What the code of any module may call in Lean's library that acts: it reads files, prints, waits, takes the time, and
ends this process. It is a list of what is known to change no file, start no program and load no code, so whatever
else a module calls is refused until somebody reads it and writes it here. -/
def harmless : List Name :=
  [``IO.FS.readFile, ``IO.FS.readBinFile, ``IO.FS.realPath, ``IO.FS.Stream.read, ``IO.FS.Stream.flush, ``IO.appDir,
    ``System.FilePath.isDir, ``System.FilePath.pathExists, ``System.FilePath.walkDir,
    ``IO.print, ``IO.println, ``IO.eprintln, ``IO.getStdin, ``IO.getStdout,
    ``IO.monoMsNow, ``IO.monoNanosNow, ``IO.sleep, ``IO.asTask, ``IO.wait, ``IO.Promise.new, ``IO.Promise.resolve,
    ``IO.mkRef, ``ST.Ref.get, ``ST.Ref.set, ``ST.Ref.modify, ``ST.Ref.modifyGet, ``Std.Mutex.new, ``Std.Mutex.atomically,
    ``IO.ofExcept, ``IO.Process.forceExit, ``Runtime.forget, ``Lean.Elab.Command.addLinter, ``Lean.Option.register]

/-- What one module alone may call besides: `Tazuna.Dir` changes files, and `Tazuna.Z3` starts z3 and writes to it. -/
def mayCall : Name → Name → Bool
  | `Tazuna.Dir, n => !(`IO.Process).isPrefixOf n
  | `Tazuna.Z3, n => [``IO.Process.spawn, ``IO.Process.Child.kill, ``IO.Process.Child.wait, ``IO.FS.Handle.putStr,
      ``IO.FS.Handle.flush, ``IO.FS.Handle.getLine].contains n
  | _, _ => false

/-- The modules `env` imports that are Lean's toolchain: those whose `.olean` an import reads from the toolchain's own
library directory. A module's name says nothing of where it comes from: a package may name one `Lean.Foo`, and the
package builds it into a directory of its own. -/
def toolchainModules (env : Environment) : IO NameSet := do
  let lib := (← IO.FS.realPath (← getLibDir (← getBuildDir))).components
  env.header.moduleNames.foldlM (init := {}) fun found m => do
    let olean ← IO.FS.realPath (← findOLean m)
    return if lib.isPrefixOf olean.components then found.insert m else found

def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).elim env.mainModule id

/-- Its type speaks of actions on the world, and it is no instance, such as `Monad IO`. -/
def acts (env : Environment) (n : Name) : Bool :=
  !Meta.isInstanceCore env n && (env.find? n).any fun ci =>
    ci.type.getUsedConstants.any [``IO, ``BaseIO, ``EIO, ``EST, ``ST].contains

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

/-- The declarations of this package in this module and in those that it imports, each with its module, but for those
under the prefixes `done`, and for those of `Tazuna.Trust`, which runs only while Lean builds. -/
def declared (env : Environment) (toolchain : NameSet) (done : List Name) : List (Name × ConstantInfo × Name) :=
  env.constants.toList.filterMap fun (n, ci) =>
    let m := moduleOf env n
    if toolchain.contains m || m == `Tazuna.Trust || done.any (·.isPrefixOf m) then none else some (n, ci, m)

end Tazuna.Trust

open Lean Elab Command Tazuna.Trust Tazuna.Linter

private def names : Option (TSyntaxArray `ident) → List Name
  | some ids => ids.toList.map (·.getId)
  | none => []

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
  let done := names done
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

/-- What this package calls of the toolchain that acts is `harmless`, or is for the module that calls it (`mayCall`). So
only `Tazuna.Dir` changes files and only `Tazuna.Z3` starts a program. It reads the declarations as Lean elaborated
them, so a macro or an `open` hides nothing. Who hides a write on purpose is not found: that takes `unsafe`, `extern`
or the like, which `#check_tazuna_links` refuses. -/
syntax "#check_tazuna_writes" (" except" ident+)? : command

elab_rules : command
  | `(#check_tazuna_writes $[except $done*]?) => do
  let env ← getEnv
  let toolchain ← toolchainModules env
  let mut bad : Array MessageData := #[]
  let mut fine : NameSet := {}
  for (n, ci, m) in declared env toolchain (names done) do
    for c in ci.getUsedConstantsAsSet.toList do
      if fine.contains c then continue
      if harmless.contains c || !toolchain.contains (moduleOf env c) || !acts env c then fine := fine.insert c
      else if !mayCall m c then bad := bad.push m!"{n} calls {c}"
  unless bad.isEmpty do
    throwError "only Tazuna.Dir changes files and only Tazuna.Z3 starts a program. If what is called here does neither, \
      add it to Tazuna.Trust.harmless: {MessageData.joinSep bad.toList ", "}"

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

/-- No declaration of this package runs code no proof sees: none is `unsafe`, `implemented_by` or `extern`, none is a `csimp` lemma (compiled code would run another definition
than the one proofs read), none outside the elaborator uses a test of pointer identity (Lean's elaborator runs them
itself, as `Name.quickCmp` does), none is opaque (a `partial def` is, and so is a value
an initializer sets), and none is an initializer, which runs at startup outside any proof, but one that only registers
a linter or an option. -/
syntax "#check_tazuna_links" (" except" ident+)? : command

elab_rules : command
  | `(#check_tazuna_links $[except $done*]?) => do
  let env ← getEnv
  let toolchain ← toolchainModules env
  let csimps := (Compiler.CSimp.ext.getState env).map.fold (init := ({} : NameSet)) fun acc _ e => acc.insert e.thmName
  let own := declared env toolchain (names done)
  let pointer := pointerTests env (own.flatMap fun (_, ci, _) => ci.getUsedConstantsAsSet.toList)
  let mut bad : Array MessageData := #[]
  for (n, ci, _) in own do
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
  unless bad.isEmpty do throwError "there is code that no proof sees: {MessageData.joinSep bad.toList ", "}"
