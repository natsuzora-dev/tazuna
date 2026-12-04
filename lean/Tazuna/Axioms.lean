import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Meta.Tactic.Simp.SimpTheorems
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
import Tazuna.Smt.Commute
import Tazuna.Smt.CommuteLine
import Tazuna.Smt.CommuteCti
import Tazuna.Smt.CommuteVerdict
import Tazuna.Smt.ResponseVerdict
import Tazuna.Smt.Lines
import Tazuna.Smt.Runs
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
import Tazuna.Trace.Examples
import Tazuna.Version

/-! Every declaration of the engine rests on Lean's standard axioms only, so no `sorry` or added axiom hides a gap. The
build fails otherwise. -/

open Lean Elab Command in
elab "#check_tazuna_axioms" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (n, _) in env.constants.toList do
    unless (`Tazuna).isPrefixOf n do continue
    checked := checked + 1
    for a in ← liftCoreM (collectAxioms n) do
      unless allowed.contains a do throwError "{n} depends on the axiom {a}"
  if checked == 0 then throwError "no Tazuna declarations found"

#check_tazuna_axioms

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
  -- The compiled declarations the fast side reaches, its auxiliaries included.
  let reach (g : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := [g]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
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
  for i in [:env.header.moduleNames.size] do
    unless (`Tazuna).isPrefixOf env.header.moduleNames[i]! do continue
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

/-- Whether a theorem is one Lean generates for a definition, an inductive type or a structure, rather than one written
in the source. -/
def generatedTheorem (env : Lean.Environment) : Lean.Name → Bool
  | n@(.str p s) => s.startsWith "eq_" ||
    s ∈ ["eq", "inj", "injEq", "sizeOf_spec", "congr_simp", "brecOn", "ofNat_ctorIdx"] || n.isInternal ||
    (Lean.getStructureInfo? env p).any (·.fieldNames.contains (.mkSimple s))
  | _ => true

/-! Every theorem of tazuna is used by a root: what the engine runs, a theorem its answers rest on, or a statement of
meaning a reader checks the definitions against. A theorem nothing uses is dead or has lost its user. A root another root uses is not a root: listing it
would keep it alive after the top statement stops using it, so the check fails on it too. `simp` uses a lemma proved
by `rfl` without naming it in the proof, so those are not checked. -/

open Lean Elab Command in
elab "#check_tazuna_reach" : command => do
  let env ← getEnv
  let roots := [
    -- What the engine runs: each command, the kinds the e2e harness checks and the lists gen-dsl prints, which
    -- hold every output kind, built-in and DSL module, the prelude, which holds every type Lean owns, and the
    -- measures whose budgets every run reports.
    ``Tazuna.Cli.check, ``Tazuna.Cli.test, ``Tazuna.Cli.verify, ``Tazuna.Cli.prove, ``Tazuna.Cli.optionsOf,
    ``Tazuna.Cli.explore, ``Tazuna.Cli.search, ``Tazuna.Cli.explain,
    ``Tazuna.Kind.mem_all, ``Tazuna.Ir.Prim.mem_all, ``Tazuna.Ir.DslModule.mem_all, ``Tazuna.Ir.PreludeTy.mem_all,
    ``Tazuna.Ir.Measure.mem_all, ``Tazuna.Smt.StateField.mem_all,
    -- Gleam's meaning where languages differ, and String literals: reading back a printed one gives it back.
    ``Tazuna.Gleam.div_zero, ``Tazuna.Gleam.mod_zero, ``Tazuna.Gleam.div_add_mod, ``Tazuna.Gleam.mod_neg_left,
    ``Tazuna.Gleam.mod_neg_right, ``Tazuna.Gleam.div_neg_right, ``Tazuna.Gleam.length_eq_codepoints,
    ``Tazuna.Ir.Ty.deq_bag_perm, ``Tazuna.Ir.Literal.parseStr_printStr,
    -- Traces: reading back a written trace's header and lines gives them back. (Reading back a written value,
    -- `dec_enc`, is `reach_trace`'s.)
    ``Tazuna.Trace.TraceFile.read_wires,
    -- verify, unless out of tries, passes a trace exactly when one bijection of ids reads every window as the spec's
    -- from the initial state at the trace's first time, each out line decoding to the spec's (a date label and its day
    -- number being one value, `render_parse`).
    ``Tazuna.Trace.replayAt_iff,
    -- One spec for every command: a model's program extends `spec()`'s own, so the `spec()` prove, explore and search
    -- judge is the one test and verify judge, and verify replays their traces against it.
    ``Tazuna.Ir.Load.loadModel_spec,
    -- A counterexample's `after` is the state the step reaches before its invariant check.
    ``Tazuna.Ir.step_settled,
    -- The behavior targets, from the checked IR's rule names and the rejections each `decide`'s source may return, miss
    -- no class of out line a step can show.
    ``Tazuna.Ir.targets_cover,
    -- explore and search write distinct targets of distinct services to distinct files, so none overwrites or removes another's.
    ``Tazuna.Cli.traceFile_inj,
    ``Tazuna.Cli.finalKind_isSome, ``Tazuna.Cli.finalKind_inconclusive,
    -- The layout's roots read every kept function of a service: its structures are matched whole, field by field.
    ``Tazuna.Ir.rootFuns_eq,
    -- Completeness (`decode_run`): every state a run reaches, within the bounds, is the decoding of any model holding its values,
    -- so an unsat question loses no reachable state. (A model's state need not be one a run reaches.)
    ``Tazuna.Smt.decode_run,
    -- SMT-LIB text: printing then parsing gives the terms back, and shared definitions keep the meaning.
    ``Tazuna.Smt.STerm.parse_print, ``Tazuna.Smt.shared_agrees,
    -- The compiled printer appends to a string in place; it is the printer the theorems above are about.
    ``Tazuna.Smt.SExp.print_eq_printFast,
    -- Compiled code evaluates a term and reads its constant value with each shared term once, and compares terms
    -- stopping at shared terms that are one object; they are the evaluation, reading and equality the theorems are
    -- about.
    ``Tazuna.Smt.Term.denote_eq_denoteFast, ``Tazuna.Smt.Term.const?_eq_constFast, ``Tazuna.Smt.Term.beq_eq_beqFast,
    -- Compiled code extends a script's shared definitions in place; it is the extension the sharing theorems are about.
    ``Tazuna.Smt.Defs.add_eq_addFast,
    -- Compiled code compares terms of the canonical order without serializing them; it is the order the theorems are
    -- about.
    ``Tazuna.Ir.ErlangTerm.cmp_eq_cmpFast,
    -- Compiled code gathers an expression's uses and types by direct walks; they are the `collect` the theorems are
    -- about.
    ``Tazuna.Ir.ExprAt.handles_eq_handlesFast, ``Tazuna.Ir.ExprAt.sites_eq_sitesFast,
    ``Tazuna.Ir.ExprAt.globals_eq_globalsFast, ``Tazuna.Ir.ExprAt.sends_eq_sendsFast, ``Tazuna.Smt.ExprAt.tys_eq_tysFast,
    -- The service's layout, derived from its program: every bound fits its collection's slots. (The commands read every
    -- script builder through `Sound.get` with its no-gap theorem, so those are the commands' own: `unrollBase_ofService`,
    -- `questions_ofService`, `commuteQuestions_ofService`, `respQuestions_ofService`.)
    ``Tazuna.Smt.atMost_le_count,
    -- In a checked service's layout, a state within the bounds embeds, so a script without a model has no state within
    -- the bounds.
    ``Tazuna.Smt.embedState_ofService,
    -- Per line (Prove.proved and Prove.withinBounds of a target a fault breaks): one input kind's lines speak of
    -- the steps its questions cover, from a state a run on valid inputs reaches from an initial state whose invariants
    -- hold (`kind_fault`, as `fault_sound` uses it), and of every such state where every bound question is unsat and
    -- every input and the initial state fit (`run_within`).
    ``Tazuna.Smt.line_within, ``Tazuna.Smt.line_proved,
    -- Target.final's within the bounds of a target a fault breaks, read from the answers: where `faultVerdict` reads a target as proved or
    -- within the bounds from statuses that read the service's questions, every input kind's question about a rule
    -- that meets it is unsat or false by its terms (`questions_decided`), and no step within the bounds of a run on valid inputs
    -- from an initial state whose invariants hold faults naming it (`fault_sound`). Valid inputs keep every name below
    -- the counter (`Step.run_supp`), and every step keeps each machine's instances at the keys `instances` gives at
    -- the records (`Step.KeysOk`), as the questions assume of their state.
    ``Tazuna.Smt.faultVerdict_within,
    -- Target.final's proved of a target a fault breaks, for every run, read from the answers: where `faultVerdict` reads a target as proved,
    -- every bound question is unsat and every input and the initial state fit, so no step of any run on valid inputs
    -- from an initial state whose invariants hold faults naming it (`proved_sound`; the bound questions keep every reached
    -- state within the bounds, `run_within`, by induction over the run).
    ``Tazuna.Smt.faultVerdict_proved,
    -- Target.final's within the bounds of a commute target, read from the answers: where `commuteVerdict` reads a
    -- commute target within the bounds from statuses that read every commute place's questions and every input kind's,
    -- every place's line holds or the place gets no question (`CommuteOk`) and every kind's step question was built,
    -- which is what `cascade_lines` takes, so every order of a cascade a run starts ends as the semantics' order does.
    ``Tazuna.Smt.commuteVerdict_within,
    -- The targets a fault breaks, read off the declarations, miss no rule a step's fault names, nor the cascade bound.
    ``Tazuna.Ir.faultTargets_cover,
    -- Dead targets: where every input kind's question whether its step, from a state of the right shape whose
    -- invariants hold, shows a behavior target's class is unsat, no step of a run on valid inputs that faults nowhere
    -- shows it: within the bounds (Prove.unreachableWithinBounds), and at any depth where the bound questions read
    -- proved and every input and the initial state fit (Prove.unreachable).
    ``Tazuna.Smt.unshown_within, ``Tazuna.Smt.unshown_sound,
    -- A counterexample is honest: a model of a target question decodes to a state with the step invariant and every
    -- invariant holding, whose step in Lean is the one the terms say.
    ``Tazuna.Smt.cti_sound,
    -- Commute targets for runs, scoped to the slots: from the initial state on valid inputs, where each step and commute line reads
    -- proved, or within the bounds where the steps it names fit (a commute target no input kind's cascade can have
    -- waiting together needs no question), every order of every cascade a step starts ends as the semantics' order
    -- does, up to renaming, or both fault, wherever every order of the cascade stays within the bounds, so a commute line
    -- reads within the bounds. A clock line fires the one timer it names, so timers leave no order. Its chain: `cascade_lines` (Smt/Lines), `Step.cascade_agrees` (Semantics),
    -- `Diamond.runs_agree` (Semantics/Diamond).
    ``Tazuna.Smt.run_lines,
    -- A response line's counterexample is honest: a model of its target question decodes to a state, an input and a
    -- trigger whose step in Lean breaks a part of the response, so prove's "breaks no part" error is unreachable.
    ``Tazuna.Smt.resp_cti,
    -- A commute line's counterexample is honest: a model of its target question decodes to a state and two own effects
    -- whose orders in Lean show that they do not commute, so prove has no engine-bug branch for it.
    ``Tazuna.Smt.commute_cti,
    -- A commute line's counterexample is honest, and so is explore's: the two effects do not commute. Its orders show a
    -- disabling, a fault in one order only, or different ends under both renamings of the two effects' counters, with
    -- the wire ids they sent compared without their numbers, which meet wherever `Same` relates them (`same_meets`).
    ``Tazuna.Ir.commute_violates,
    -- No unsat answer is free and none is out of reach: `Unsat` asks that the sorts hold values, and the sorts of every
    -- question an encoder builds in a layout whose datatypes have sorts (as `Layout.ofService`'s, `sorted_ofService`) do:
    -- an input kind's step and bound questions, a commute target's, a response's and a search's cubes.
    -- What prove and search send is the text of the scripts `Unsat` names: a question's context is written once
    -- and its assertions after it (`Script.sentPrefix`), and writing a prefix then goals writes the whole script
    -- (`extend_append`); names and strings are coded with the prefix's caches as the whole script's would be.
    ``Tazuna.Smt.TypedScript.exact_text, ``Tazuna.Smt.TypedScript.abs_text, ``Tazuna.Smt.whole_exact_text,
    ``Tazuna.Smt.whole_abs_text,
    ``Tazuna.Smt.questions_sorts, ``Tazuna.Smt.commute_sorts, ``Tazuna.Smt.resp_sorts, ``Tazuna.Smt.cube_sorts,
    -- Every model a question family's report reads decodes: a model of the family's context whose variables hold values
    -- of their sorts decodes to the state, input or effects the report shows, so prove's "does not decode" lines are
    -- unreachable.
    ``Tazuna.Smt.questions_decode, ``Tazuna.Smt.commute_decode, ``Tazuna.Smt.resp_decode,
    -- A trace explore or search writes reaches its target: its lines read as the spec, so verify replays them as passed
    -- unless out of tries, and its last step answers in the target's class. search writes a solver model's run only
    -- after this Lean replay passes, as CBMC and Kani re-run a counterexample, so the model itself is not trusted. Its chain: `traceOf_reads` (Trace/ReplayOk),
    -- on `dec_enc` and `Step.step_same`.
    ``Tazuna.Cli.reach_trace,
    -- search's "unreached within k steps": where the certificate its driver writes of each depth's cubes checks
    -- (`certOk`, which recomputes every cube with the function the driver asked it with) and the solver answered
    -- unsat where it says, the cubes cover the depth (`certOk_cover`), and where its cubes at a depth cover it and
    -- have no model, no run of that many valid inputs within the bounds that faults nowhere answers at its last step
    -- in the target's class (`searchGoal_unreached` per cube, from `runs_covered`: every such run of the cube's kinds
    -- is a model of every assertion but the goal; `extendBase_ok`: a cube's script is the run on its picks). At any
    -- step of a run of at most k inputs: such a step is the last of its prefix's run, on which the assumptions still
    -- hold (`noModel_upto`).
    ``Tazuna.Smt.reachCert_sound,
    -- A run explore or search reports as breaking one of prove's targets does (Explore.violated, Search.violated): run in Lean, it faults
    -- nowhere before its last step and faults there by a fault the target covers, and verify replays the written
    -- trace to such a fault at its last line.
    ``Tazuna.Cli.break_trace,
    -- A run explore reports as breaking a response does (Explore.violated): its trace reads as the spec, its clock
    -- lines pass no waiting timer, and its steps violate the response as `ResponseV.Violated` defines it.
    ``Tazuna.Cli.response_trace,
    -- A scenario's trace, which test writes or compares (Test.written, Test.passed), reads as the spec, so verify
    -- replays it as passed unless out of tries: its inputs are each taken and carry only ids an out line showed, and
    -- `traceOf` writes them as it writes every trace.
    ``Tazuna.Cli.scenarioTrace_reads,
    -- A run explore writes for a pair of input kinds (Explore.pairReached) takes them in a row: its trace reads as the
    -- spec, no step faults, and its last two inputs are an accepted one of the first kind and one of the second; each
    -- pair has its own file.
    ``Tazuna.Cli.pair_trace,
    -- explore covers what it reports (Explore.unreached, Explore.notViolated): every transition of a run of the
    -- scope's inputs within the reported coverage shows only classes and faults the search keeps, and no such run
    -- violates a response the search did not see broken (`ResponseV.Violated`). Their chain:
    -- `key_link` (equal keys give a renaming that keeps the counters' order), `link_move` (such nodes move alike,
    -- through `step_ren`), `levels_spec` (the breadth-first levels), `watchBreaks_of` (the watch misses no violation).
    ``Tazuna.Explore.explore_sound, ``Tazuna.Explore.explore_response_sound,
    -- The times explore tries cover a step's time, an instant field's or a clock line's, as far as the step reads it
    -- by comparing it with what the node holds spread by a written length: some tried time lies on the same side of
    -- every such instant (`around_cover`, the regions of Alur and Dill). No theorem yet says a step reads a time only so.
    ``Tazuna.Explore.times_cover, ``Tazuna.Explore.clockTimes_cover,
    -- explore's pairs of input kinds miss no run of the coverage (Explore.pairUnreached): an accepted input that changes
    -- the state, no chain of renamings relating the states before and after it, followed by one that takes place,
    -- is a pair the search kept. Its chain adds `Link.symm` (a renaming read backwards) and the kind, acceptance and
    -- taking place of related transitions (`link_move`, `inputKind_rel`).
    ``Tazuna.Explore.explore_pairs_sound,
    -- A run explore writes for a commute target (Explore.violated) is a counterexample a run reaches: its trace reads
    -- as the spec, every step takes place, and some order of the cascade its last step starts reaches, within its fuel,
    -- two waiting own effects of the target's kinds whose orders Lean reads as not commuting (`commuteBreak_sound`),
    -- which `commute_violates` says they do not. explore checks every step in progress that some order of the cascade
    -- of every accepted transition it runs from a kept node reaches (Explore.notViolated, `commuteBreak_of`), and every
    -- node a run reaches within the coverage renames to a kept node whose transitions break the same targets, since
    -- `commuteOrders` reads related steps in progress alike (`explore_commute_covers`, `commuteOrders_ren`). Orders it
    -- reads as not violated commute (`commuteOrders_sound`: equal order terms read back as `Same`), so a covered
    -- cascade on a valid input whose every two waiting own effects are of targets it did not find broken ends alike in
    -- every order, or faults in every order (`cascade_agrees`).
    ``Tazuna.Cli.commute_trace, ``Tazuna.Explore.explore_cascades_agree,
    -- search's "unsettled within k steps" (Search.unsettled): where the certificate of each depth's break cubes
    -- checks (`certOk`) and the solver answered unsat where it and the kinds' answers say, its break cubes at a depth
    -- cover it with no model, or the step question whether a step breaks the target is unsat for every kind of a
    -- cube's last pick (`breakDead_dead`), and no run of that many valid inputs within the bounds whose steps before the
    -- last fault nowhere faults at its last step by a fault the target covers (`unrollOne_covers` with the break goal:
    -- the break step of such a run holds its assertions).
    ``Tazuna.Smt.breakCert_sound,
    -- Per line (Prove.proved and Prove.withinBounds of a response): one input kind's response line speaks of the
    -- steps of its kind, a step being of one kind (`ofKind_unique`), from a state a run on valid inputs reaches from
    -- an initial state whose invariants hold (`state_keeps`, as `response_scoped` uses it), and of every such state
    -- where every bound question is unsat and every input and the initial state fit (`run_within`). The target
    -- question asks whether a step opens a trigger with no deadline in time, lets a waiting deadline go or move later
    -- without its answer, or is a clock line the step takes moving time past one.
    ``Tazuna.Smt.resp_line_within, ``Tazuna.Smt.resp_line_proved,
    -- A response by induction over steps (Lamport sec 3.3), read from the answers (Target.final): where
    -- `responseVerdict` reads a response as proved or within the bounds from statuses that read the service's
    -- questions, every input kind's response target question is unsat, so no run on valid inputs whose steps stay
    -- within the bounds, the response's functions included, violates it (`response_scoped`); where it reads proved,
    -- every bound question and response bound question is unsat too and every input and the initial state fit, so no
    -- such run at all, at any length (`response_holds`). `not_violated` turns the one-step facts into the run's.
    ``Tazuna.Smt.responseVerdict_within, ``Tazuna.Smt.responseVerdict_proved,
    -- Check's wireType rule reads every wire type, so a user's spec never fails `Checked.wire`: a function on the wire
    -- is Illegal.wireType, and only a loader bug is left to break it (exit 4).
    ``Tazuna.Ir.wireTys_wire]
  -- explain names the theorems a line rests on; each must be a root, so a renamed or demoted theorem fails here.
  let backing ← match unsafe env.evalConst (List Name) (← getOptions) ``Tazuna.Kind.backing with
    | .ok b => pure b
    | .error e => throwError "could not read the theorems explain names: {e}"
  let notRoots := backing.eraseDups.filter (!roots.contains ·)
  unless notRoots.isEmpty do throwError "explain names theorems that are no roots: {notRoots}"
  -- explain prints these names, so a name says where its theorem lives: Tazuna.Ir's in Ir or Semantics, and every
  -- other namespace's in the directory of that name.
  let misplaced := backing.eraseDups.filter fun n =>
    match n.components, (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!.components) with
    | `Tazuna :: ns :: _, some (`Tazuna :: d :: _ :: _) =>
      !(d == ns || (ns == `Ir && d == `Semantics))
    | _, _ => true
  unless misplaced.isEmpty do throwError "explain names theorems outside the directory their name says: {misplaced}"
  -- Every kind names its theorems or why it has none (`Backing`), so no verdict ships with nothing behind it.
  let bare ← match unsafe env.evalConst (List String) (← getOptions) ``Tazuna.Kind.bare with
    | .ok b => pure b
    | .error e => throwError "could not read which kinds explain backs with nothing: {e}"
  unless bare.isEmpty do
    throwError "these kinds name no theorem and no reason, or judge nothing while exiting as a violation: {bare}"
  let mut used : NameSet := {}
  let mut usedByOther : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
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
