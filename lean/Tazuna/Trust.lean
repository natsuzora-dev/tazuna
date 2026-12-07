import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Replay
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr
import Tazuna.Linter

/-! The trusted base is Lean's kernel, compiler and library (the modules `Init`, `Std` and `Lean`), and nothing this
package declares adds to it, whatever its name or namespace, private ones included. A module that imports an
executable's root runs these checks on it: `Tazuna.Axioms` for the engine, and `Trust/<root>.lean` for each developer
tool. -/

namespace Tazuna.Trust

open Lean

def toolchain (env : Environment) (n : Name) : Bool :=
  ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).any (·.getRoot ∈ [`Init, `Std, `Lean])

/-- The initializer of `n` (or `n` itself, an initializer) only registers a linter or an option, which
`register_option` declares: the elaborator runs it, and at the engine's startup it adds to a table the engine never
reads. -/
def registers (env : Environment) (n : Name) : Bool :=
  let init := match getInitFnNameFor? env n with
    | some f => f
    | none => n
  ((env.find? init).bind (·.value?)).any fun v =>
    [``Lean.Elab.Command.addLinter, ``Lean.Option.register].any v.getAppFn.isConstOf

end Tazuna.Trust

open Lean Elab Command Tazuna.Trust

/-- The kernel accepts every declaration of a module of this package, but those under the prefixes after `except`,
which `Tazuna.Axioms` checks, and none rests on an axiom beyond Lean's standard three. Elaboration adds a declaration
without the kernel under `debug.skipKernelTC`, or through `addDeclWithoutChecking` in a metaprogram, and the axioms
read off such a declaration mean nothing; so this sends each one to the kernel again, onto the modules the checked ones
import, as `leanchecker` does. -/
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

/-- No declaration of a module the executable `root` links (the root and what it imports) runs code no proof sees:
none is `unsafe`, `implemented_by` or `extern`, none is opaque (a `partial def` is, and so is a value an initializer
sets), and none is an initializer, which runs at startup outside any proof, but one that only registers a linter or an
option. -/
elab "#check_tazuna_links " root:ident : command => do
  let env ← getEnv
  let imports : NameMap (Array Import) := (env.header.moduleNames.zip env.header.moduleData).foldl
    (init := {}) fun m (n, d) => m.insert n d.imports
  unless imports.contains root.getId do throwError "this module does not import {root.getId}"
  let mut linked : NameSet := {}
  let mut todo := [root.getId]
  repeat
    let m :: rest := todo | break
    todo := rest
    if linked.contains m then continue
    linked := linked.insert m
    let some is := imports.find? m | throwError "{m} is imported but has no module data"
    todo := (is.map (·.module)).toList ++ todo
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
