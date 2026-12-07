import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Meta.Tactic.Simp.SimpTheorems
import Main
import Tazuna.Cli.Test
import Tazuna.Cli.Prove
import Tazuna.Cli.Lifecycle
import Tazuna.Explore.Sound
import Tazuna.Cli.Explain
import Tazuna.Semantics.After
import Tazuna.Smt.Prove
import Tazuna.Smt.Reached
import Tazuna.Smt.Cti
import Tazuna.Semantics.LoadExamples
import Tazuna.Semantics.Eval
import Tazuna.Semantics.StepExamples
import Tazuna.Semantics.RunExamples
import Tazuna.Semantics.Reach
import Tazuna.Semantics.PendingInv
import Tazuna.Semantics.Settle
import Tazuna.Semantics.TargetsCover
import Tazuna.Semantics.StepReorder
import Tazuna.Semantics.StepSame
import Tazuna.Smt.ResponseVerdict
import Tazuna.Smt.Sorts
import Tazuna.Smt.DecodeTotal
import Tazuna.Smt.UnrollSorts
import Tazuna.Smt.SearchGoal
import Tazuna.Semantics.Fire
import Tazuna.Smt.Step
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.CheckedState
import Tazuna.Smt.LayoutCovers
import Tazuna.Smt.StepNoGap
import Tazuna.Smt.Solver
import Tazuna.Trace.Line
import Tazuna.Trace.WireThm
import Tazuna.Wire.Thm
import Tazuna.Ir.SurfaceThm
import Tazuna.Trace.Examples
import Tazuna.Version

/-! The build's whole-program checks, here because this module reaches every module of the engine through its
imports (scripts/layers), `Main` included: the trusted base, the order of the `csimp` lemmas against their callers,
and that every theorem is used by a root. -/

/-! The engine's trusted base is Lean's kernel, compiler and library (the modules `Init`, `Std` and `Lean`), and
nothing this package declares adds to it, whatever its name or namespace, private ones included. So no declaration of a
module of this package rests on an axiom beyond Lean's standard three, and no declaration of a module the executable
links (`Main` and what it imports) is `unsafe`, `implemented_by` or `extern`: each would run code no proof sees. -/

open Lean Elab Command in
elab "#check_tazuna_trust" : command => do
  let env ← getEnv
  let imports : NameMap (Array Import) := (env.header.moduleNames.zip env.header.moduleData).foldl
    (init := {}) fun m (n, d) => m.insert n d.imports
  unless imports.contains `Main do throwError "this module does not import Main"
  let mut linked : NameSet := {}
  let mut todo := [`Main]
  repeat
    let m :: rest := todo | break
    todo := rest
    if linked.contains m then continue
    linked := linked.insert m
    let some is := imports.find? m | throwError "{m} is imported but has no module data"
    todo := (is.map (·.module)).toList ++ todo
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, ci) in env.constants.toList do
    let module := (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)
    if module.any (·.getRoot ∈ [`Init, `Std, `Lean]) then continue
    for a in ← liftCoreM (collectAxioms n) do
      unless allowed.contains a do throwError "{n} depends on the axiom {a}"
    unless module.any linked.contains do continue
    if ci.isUnsafe then throwError "the engine links {n}, which is unsafe"
    if let some i := Compiler.getImplementedBy? env n then
      throwError "the engine links {n}, which is implemented by {i}"
    if isExtern env n then throwError "the engine links {n}, which is extern"

#check_tazuna_trust

/-! Compiled code runs a `csimp` lemma's fast side only where it was compiled after the lemma: a definition compiled
before it keeps calling the slow side, with nothing to show for it but time (a constant test defined before
`const?_eq_constFast` once took the determinism check from 3 s to over 300 s). So no compiled tazuna code calls the slow side
of a tazuna `csimp` lemma, but the slow side's own mutual block and the fast side, which may fall back to the slow
side where it is cheap (`Term.beqS` on leaves). -/

open Lean Elab Command in
elab "#check_tazuna_csimp" : command => do
  let env ← getEnv
  -- A compiled call may name a copy the compiler made, such as `f._redArg` with fewer arguments or `f._boxed`.
  let rec base : Name → Name
    | .str p s => if s.startsWith "_" then base p else .str p s
    | n => n
  let calls (n : Name) : Array Name := match IR.findEnvDecl env n with
    | some d => IR.collectUsedDecls env [d]
    | none => #[]
  let reach (g : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := [g]
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n || !(`Tazuna).isPrefixOf (privateToUserName n) then continue
      seen := seen.insert n
      todo := (calls n).toList ++ todo
    return seen
  let entries := (Compiler.CSimp.ext.getState env).map.fold (init := #[]) fun acc _ e =>
    if (`Tazuna).isPrefixOf e.thmName then acc.push e else acc
  if entries.isEmpty then throwError "no Tazuna csimp lemmas found"
  let allowed : NameMap (List Name) := entries.foldl (init := {}) fun m e =>
    let block := match env.find? e.fromDeclName with
      | some (.defnInfo d) => d.all
      | _ => [e.fromDeclName]
    m.insert e.fromDeclName (block ++ (reach e.toDeclName).toList)
  let mut checked := 0
  let mut early := #[]
  for hi : i in [:env.header.moduleNames.size] do
    unless (`Tazuna).isPrefixOf env.header.moduleNames[i] do continue
    for d in IR.declMapExt.getModuleEntries env i do
      checked := checked + 1
      for c in IR.collectUsedDecls env [d] do
        let some ok := allowed.find? (base c) | continue
        unless ok.any (·.isPrefixOf d.name) do early := early.push m!"{d.name} calls {c}"
  if checked == 0 then throwError "no compiled Tazuna declarations found"
  unless early.isEmpty do
    throwError "these were compiled before the csimp lemma of what they call, so they run its slow definition; \
      move each after the lemma, or make a proof-only definition noncomputable: {early.toList}"

#check_tazuna_csimp

def generatedTheorem (env : Lean.Environment) : Lean.Name → Bool
  | n@(.str p s) => s.startsWith "eq_" ||
    s ∈ ["eq", "inj", "injEq", "sizeOf_spec", "congr_simp", "brecOn", "ofNat_ctorIdx"] || n.isInternal ||
    (Lean.getStructureInfo? env p).any (·.fieldNames.contains (.mkSimple s))
  | _ => true

/-! `simp` uses a lemma proved
by `rfl` without naming it in the proof, so those are not checked. -/

open Lean Elab Command in
elab "#check_tazuna_reach" : command => do
  let env ← getEnv
  let roots := [
    ``Tazuna.Cli.CheckedRoot.run, ``Tazuna.Cli.check, ``Tazuna.Cli.test, ``Tazuna.Cli.verify, ``Tazuna.Cli.prove, ``Tazuna.Cli.optionsOf,
    ``Tazuna.Cli.explore, ``Tazuna.Cli.search, ``Tazuna.Cli.explain,
    ``Tazuna.Kind.mem_all, ``Tazuna.Ir.Prim.mem_all, ``Tazuna.Ir.DslModule.mem_all, ``Tazuna.Ir.PreludeTy.mem_all,
    ``Tazuna.Ir.Measure.mem_all, ``Tazuna.Smt.StateField.mem_all,
    ``Tazuna.Gleam.div_zero, ``Tazuna.Gleam.mod_zero, ``Tazuna.Gleam.div_add_mod, ``Tazuna.Gleam.mod_neg_left,
    ``Tazuna.Gleam.mod_neg_right, ``Tazuna.Gleam.div_neg_right, ``Tazuna.Gleam.length_eq_codepoints,
    ``Tazuna.Ir.Ty.deq_bag_perm, ``Tazuna.Ir.Literal.parseStr_printStr,
    ``Tazuna.Trace.TraceFile.read_wires, ``Tazuna.Trace.Line.parse_print, ``Tazuna.Trace.Line.ofWire_unique,
    ``Tazuna.Trace.dec_parse_print_enc,
    ``Tazuna.Ir.Surface.readProgram_print, ``Tazuna.Ir.Surface.readProgram_unique, ``Tazuna.Cli.irWire_readProgram,
    ``Tazuna.Trace.replayAt_iff,
    ``Tazuna.Ir.Load.loadModel_spec,
    ``Tazuna.Ir.step_settled,
    ``Tazuna.Ir.targets_cover,
    ``Tazuna.Cli.traceFile_inj,
    ``Tazuna.Cli.finalKind_isSome, ``Tazuna.Cli.finalKind_inconclusive,
    ``Tazuna.Ir.rootFuns_eq,
    ``Tazuna.Smt.decode_run,
    ``Tazuna.Smt.STerm.parse_print, ``Tazuna.Smt.shared_agrees,
    ``Tazuna.Smt.atMost_le_count,
    ``Tazuna.Smt.embedState_ofService,
    ``Tazuna.Cli.Answered.faultLine_within, ``Tazuna.Cli.Answered.faultLine_proved,
    ``Tazuna.Cli.Answered.within_fault,
    ``Tazuna.Cli.Answered.proves_fault,
    ``Tazuna.Ir.faultTargets_cover,
    ``Tazuna.Cli.Answered.dead_within, ``Tazuna.Cli.Answered.dead_sound,
    ``Tazuna.Smt.cti_sound,
    ``Tazuna.Smt.resp_cti,
    ``Tazuna.Smt.TypedScript.exact_text, ``Tazuna.Smt.TypedScript.abs_text, ``Tazuna.Smt.whole_exact_text,
    ``Tazuna.Smt.whole_abs_text,
    ``Tazuna.Smt.questions_sorts, ``Tazuna.Smt.resp_sorts, ``Tazuna.Smt.cube_sorts,
    ``Tazuna.Smt.questions_decode, ``Tazuna.Smt.resp_decode,
    ``Tazuna.Cli.reach_trace,
    ``Tazuna.Cli.NoModel.reach_sound,
    ``Tazuna.Cli.break_trace,
    ``Tazuna.Cli.response_trace,
    ``Tazuna.Cli.scenarioTrace_reads,
    ``Tazuna.Cli.pair_trace,
    ``Tazuna.Cli.BfsRun.unreached_sound, ``Tazuna.Cli.BfsRun.notBroken_sound,
    ``Tazuna.Cli.BfsRun.respNotViolated_sound,
    ``Tazuna.Explore.times_cover, ``Tazuna.Explore.clockTimes_cover,
    ``Tazuna.Cli.BfsRun.pairUnreached_sound,
    ``Tazuna.Cli.NoModel.break_sound, ``Tazuna.Cli.Target.route_open,
    ``Tazuna.Cli.Answered.respLine_within, ``Tazuna.Cli.Answered.respLine_proved,
    ``Tazuna.Cli.Answered.within_response, ``Tazuna.Cli.Answered.proves_response,
    ``Tazuna.Ir.wireTys_wire,
    ``Tazuna.Trace.Wire.parse_reprint, ``Tazuna.Trace.Wire.print_inj, ``Tazuna.Kind.line_print] ++
    -- Every tazuna `csimp` lemma: compiled code runs its fast side, so the theorems about the slow side are about what
    -- runs only through it.
    ((Compiler.CSimp.ext.getState env).map.fold (init := []) fun acc _ e =>
      if (`Tazuna).isPrefixOf e.thmName then e.thmName :: acc else acc)
  let backing ← match unsafe env.evalConst (List Name) (← getOptions) ``Tazuna.Kind.backing with
    | .ok b => pure b
    | .error e => throwError "could not read the theorems explain names: {e}"
  let notRoots := backing.eraseDups.filter (!roots.contains ·)
  unless notRoots.isEmpty do throwError "explain names theorems that are no roots: {notRoots}"
  let misplaced := backing.eraseDups.filter fun n =>
    match n.components, (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?) |>.map (·.components) with
    | `Tazuna :: ns :: _, some (`Tazuna :: d :: _ :: _) =>
      !(d == ns || (ns == `Ir && d == `Semantics))
    | _, _ => true
  unless misplaced.isEmpty do throwError "explain names theorems outside the directory their name says: {misplaced}"
  let bare ← match unsafe env.evalConst (List String) (← getOptions) ``Tazuna.Kind.bare with
    | .ok b => pure b
    | .error e => throwError "could not read which kinds explain backs with nothing: {e}"
  unless bare.isEmpty do
    throwError "these kinds name no theorem and no reason, or judge nothing while exiting as a violation: {bare}"
  let mut used : NameSet := {}
  let mut usedByOther : NameSet := {}
  let mut todo := roots
  repeat
    let n :: rest := todo | break
    todo := rest
    if used.contains n then continue
    used := used.insert n
    let some ci := env.find? n | throwError "{n} is missing"
    -- A theorem proved in a mutual block uses the block's other theorems; that use is not another root's.
    let block := match ci with
      | .thmInfo t => t.all
      | _ => [n]
    let uses := ci.getUsedConstantsAsSet.toList
    usedByOther := uses.foldl (fun acc m => if !block.contains m && roots.contains m then acc.insert m else acc)
      usedByOther
    todo := (uses ++ block).filter (!used.contains ·) ++ todo
  let inner := roots.filter usedByOther.contains
  unless inner.isEmpty do
    throwError "another root uses these roots, so they are not tops; drop them from the roots: {inner}"
  let mut unused := #[]
  for (n, ci) in env.constants.toList do
    unless (`Tazuna).isPrefixOf n && ci matches .thmInfo _ do continue
    if used.contains n || generatedTheorem env n then continue
    if (← liftCoreM (Meta.isRflTheorem n)) then continue
    unused := unused.push n
  unless unused.isEmpty do
    throwError "no root uses these theorems; delete them or name their user: {unused.qsort (·.toString < ·.toString)}"

#check_tazuna_reach
