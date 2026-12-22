import Tazuna.Smt.Step
import SmtCheck.Trees
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.Bounds
import Tazuna.Smt.Solver
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Unroll
import Tazuna.Semantics.StepExamples
import Tazuna.Cli.Prove
import Tazuna.Cli.Search

/-- The declarations the solver cases name beyond the prelude: a type of two variants, and two records. -/
def caseDecls : List Tazuna.Ir.TypeDecl :=
  [{ name := "fixtures.Shape", params := [],
     variants := [⟨"Square", [⟨some "id", .int⟩, ⟨some "label", .str⟩]⟩, ⟨"Circle", [⟨some "id", .int⟩]⟩] },
   { name := "fixtures.Pair", params := [], variants := [⟨"Pair", [⟨some "n", .int⟩, ⟨some "s", .str⟩]⟩] },
   { name := "fixtures.Rec", params := [], variants := [⟨"Rec", [⟨some "rows", .table .int .str⟩, ⟨some "count", .int⟩]⟩] }]

/-- The fixtures' declaration table: the prelude, then `caseDecls`. -/
abbrev T : Tazuna.Ir.TypeTable :=
  Tazuna.Ir.TypeTable.ofList (Tazuna.Ir.prelude ++ caseDecls) (Tazuna.Ir.TypeDecl.ordered_of_allBelow (by decide)) (List.prefix_append _ _) (by decide) (by decide)

open Tazuna Tazuna.Ir Tazuna.Smt

-- Here, not where the types are: a derived Repr of a nested type is a partial def, which the engine may not link.
deriving instance Repr for Ty, Val, Answer, Unencodable, LayoutGap, EncodeGap, EncodeGaps

instance : Coe String HandleName := ⟨fun s => ⟨"m", s⟩⟩

abbrev E (t : Ty) := Expr T [] [] t

def recsE {Γ : List Ty} {d : Ty} (x : Expr T [] Γ (Ty.applyContext d)) : Expr T [] Γ d := .field (ft := d) "data" 0 (by simp) x default

def svcLayout {T : TypeTable} {v : ServiceV T} (lf : LayoutFacts v) (slots : Nat) (tys : List Ty := [])
    (lits : List (Ty × Nat) := []) : Layout :=
  let b : BoundsV T Nat v.data := ⟨slots, [], 1⟩
  let K := Layout.kindsOf lf
  Layout.addTys (stepSlots v b (heldColls lf) (reachLits v ++ lits) (reachCaps v)) lf.table K
    ((stepTys v ++ reachTys v b ++ tys ++ useTys lf K).filter (Ty.sortable lf.table))

def dataT : Ty := .table .int .int
def qctxT : Ty := Ty.queryContext dataT .str .int

def enc {α : Type} (x : Except EncodeGaps α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"

def encs {α : Type} (x : Except (List EncodeGaps) α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"

/-- Building in a table, failing with a message. -/
abbrev SB := ExceptT String B

def encB {α : Type} (x : EncM α) : SB α := ExceptT.mk do pure ((← x.run).mapError fun r => s!"no encoding: {repr r}")

def optB {α : Type} (what : String) : Option (B α) → SB α
  | some b => ExceptT.mk do pure (.ok (← b))
  | none => throw what

theorem declaredTys_iff {T : TypeTable} {Q : Ty → Prop} {d e c : Ty} {decl : DeclaredV T d e c} :
    decl.TysWithin Q ↔ ∀ t ∈ decl.wireTypes, Q t := by
  cases decl <;> simp [DeclaredV.TysWithin, DeclaredV.wireTypes, DeclaredV.types]

/-- `ServiceOf.TysWithin` of a Boolean test, as one check (`allTys_iff`). -/
def allTys {T : TypeTable} (q : Ty → Bool) {Sub : Ty → Type} {N : Type}
    (sub : ∀ {e : Ty}, Sub e → SubscriptionDecl T e) (v : ServiceOf T Sub N) : Bool :=
  q v.data && q v.event && q v.caller && v.machines.all (fun m => q m.key && q m.state) &&
    v.declarations.all (·.wireTypes.all q) && v.subscriptions.all (fun s => q (sub s).event)

theorem allTys_iff {T : TypeTable} {q : Ty → Bool} {Sub : Ty → Type} {N : Type}
    {sub : ∀ {e : Ty}, Sub e → SubscriptionDecl T e} {v : ServiceOf T Sub N} :
    allTys q sub v = true ↔ ServiceOf.TysWithin (q · = true) sub v := by
  simp only [allTys, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun ⟨⟨⟨⟨⟨hd, he⟩, hc⟩, hm⟩, hds⟩, hs⟩ => ⟨hd, he, hc, hm, fun d hd => declaredTys_iff.2 (hds d hd), hs⟩,
    fun ⟨hd, he, hc, hm, hds, hs⟩ => ⟨⟨⟨⟨⟨hd, he⟩, hc⟩, hm⟩, fun d hd => declaredTys_iff.1 (hds d hd)⟩, hs⟩⟩
/-- The layout facts of a fixture service, its within facts checked here. -/
def lfOf {T : TypeTable} (v : ServiceV T) : Except String (LayoutFacts v) :=
  if h : allTys (·.within T.size) (·.toSubscriptionDecl) v.toServiceOf = true then
    if hs : ∀ sh ∈ shapes v, (∀ t ∈ sh.fields, t.within T.size = true) ∧
        (responseTy sh.result sh.rejection).within T.size = true then
      if hg : ∀ sh ∈ shapes v, ∀ t ∈ sh.fields, t.paramsBelow 0 = true then
        .ok (LayoutFacts.build (allTys_iff.1 h) hs hg)
      else .error s!"{v.name}: a pending shape's field is not ground"
    else .error s!"{v.name}: a pending shape's type is not within the table"
  else .error s!"{v.name}: a service type is not within the table"

def codedOf {T : TypeTable} (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Except String (PLift (StateCoded L lf)) :=
  if h : StateCoded L lf then .ok ⟨h⟩ else .error s!"{v.name}: the layout does not code the state"

/-- The spec of the step fixtures (gleam/dev/corpus/steps.gleam), read from its IR text and checked as the engine
checks a spec: the step encoder takes only services check passed. -/
structure Steps where
  {T : TypeTable}
  c : CheckedSpec T

def Steps.read (text : String) : Except String Steps :=
  match Tazuna.Cli.checkRoot "corpus/steps" text with
  | .ok (_, ⟨_, c, _⟩) => .ok ⟨c⟩
  | .error lines => .error ("\n".intercalate (lines.map fun ⟨k, l⟩ => (k.line l).1.print))

/-- A service of the step fixtures. -/
structure Fixture where
  {T : TypeTable}
  c : CheckedSpec T
  v : ServiceV T
  hv : v ∈ c.spec.services

def Steps.service (s : Steps) (name : String) : Except String Fixture :=
  match s.c.spec.services.attach.find? (·.1.name == name) with
  | some ⟨v, hv⟩ => .ok ⟨s.c, v, hv⟩
  | none => .error s!"the step fixtures have no service {name}"

abbrev Fixture.lf (f : Fixture) : LayoutFacts f.v := LayoutFacts.ofService f.hv

def Fixture.senv (f : Fixture) (L : Layout) : Except String (ServiceEnv L f.c.P f.v f.lf) :=
  encs (ServiceEnv.of L f.c.P f.v (f.c.checked f.v f.hv).termTys f.lf)

def Fixture.event (f : Fixture) {L : Layout} {slots : Nat} (i : Nat) : Except String (SymInput L f.v f.lf slots) :=
  if h : i < f.v.subscriptions.length then pure (.event ⟨i, h⟩ (stateWidth f.v)) else throw s!"{f.v.name}: no subscription {i}"

def Fixture.timer (f : Fixture) {L : Layout} {slots : Nat} (j : Nat) : Except String (SymInput L f.v f.lf slots) :=
  if h : j < f.v.machines.length then pure (.timer ⟨j, h⟩ (stateWidth f.v)) else throw s!"{f.v.name}: no machine {j}"

def Fixture.command (f : Fixture) {L : Layout} {slots : Nat} (i : Nat) : Except String (SymInput L f.v f.lf slots) :=
  if h : i < f.v.commands.length then pure (.command ⟨i, h⟩ (stateWidth f.v) (stateWidth f.v + 1))
  else throw s!"{f.v.name}: no command {i}"

/-- A step's questions as prove asks them (`questionsOf`), read off prove's `stepAsk`: the bound's, then each
target's, each with the context it is asked after and the script that adds its goal. -/
def stepQuestions (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) (coded : StateCoded L f.lf)
    (inp : SymInput L f.v f.lf senv.nT) : Except String (List (Option FaultTarget × AnyScript × AnyScript)) :=
  have : Runnable f.v := f.c.runnable f.hv
  let a := stepAsk L f.c.P f.v senv (f.c.checked f.v f.hv) coded inp
  let base := Script.ofNodes senv.datatypes (stateSorts f.lf coded ++ inp.sorts senv.inputs) false
    (List.range (stateTys f.v ++ inp.tys).length) a.kind.tab
  let tctx := a.kind.val.context ++ [a.kind.val.side, a.kind.val.held, a.kind.val.cond]
  return (none, ← base a.kind.val.context, ← base (a.kind.val.context ++ [a.kind.val.bound])) ::
    (← (stepTargets L f.v a.t.val).zipIdx.mapM fun (g, j) => do
      pure (some g, ← base tctx, ← base (tctx ++ a.kind.val.goals[j]?.toList)))

/-- The bound question of the step of the input `inp`, at `slots` slots. -/
def boundScript (f : Fixture) (slots : Nat)
    (inp : (n : Nat) → Except String (SymInput (svcLayout f.lf slots) f.v f.lf n)) : Except String AnyScript := do
  let L := svcLayout f.lf slots
  let senv ← f.senv L
  let ⟨coded⟩ ← codedOf L f.lf
  let some (_, _, q) := (← stepQuestions f L senv coded (← inp senv.nT)).head? | throw "no bound question"
  pure q

def responseAt {T : TypeTable} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (k j : Nat) (toVar valueVar : Nat) (slots : Nat) :
    Except String (SymInput L v lf slots) :=
  if hk : k < lf.shapes.length then
    if hj : j < slots then pure (.response ⟨k, hk⟩ ⟨j, hj⟩ toVar valueVar) else throw s!"no pending slot {j}"
  else throw s!"no pending shape {k}"

def validatesE : E (.fn [.int] .bool) := .lam (.bin .gt (.var .here) (.int 0) default)

def validatesR : List (RuleV T .int) := [{ name := str! "positive", holds := .closed validatesE, place := default }]

def resolveE : E (.fn [qctxT] (Ty.result .int Ty.nil)) :=
  .lam (.call (.prim .tableGet [.int, .int] rfl default)
    (.cons (.field (ft := dataT) "data" 0 (by simp) (.var .here) default)
      (.cons (.field (ft := .int) "payload" 2 (by simp) (.var .here) default) .nil)))

def getQ : QueryV T dataT .str :=
  { handle := "get", payload := .int, result := Ty.result .int Ty.nil, callers := ⟨[str! "alice"], by simp⟩,
    validates := validatesR, resolve := .closed resolveE, place := default }

def querySvc : ServiceV T :=
  { name := "s", data := dataT, event := .int, caller := .str, initial := Builtin.tableEmpty,
    apply := .closed (.lam (recsE (.var .here))), subscriptions := [], declarations := [.query getQ],
    machines := [], reactions := [], invariants := [], deadlines := [], cascadeLimit := 0,
    declared := [], place := default }

def invariantsE : E (.fn [dataT] .bool) :=
  .lam (.bin .lt (.call (.prim .tableSize [.int, .int] rfl default) (.cons (.var .here) .nil)) (.int 3) default)

def invariantsR : List (RuleV T dataT) := [{ name := str! "small", holds := .closed invariantsE, place := default }]

def boolCase {Γ : List Ty} {r : Ty} (c : Expr T [] Γ Ty.bool) (yes no : Expr T [] Γ r) : Expr T [] Γ r :=
  .case c (.cons (.bool true) yes
    (.cons (.bool false) no .nil)) ⟨10, rfl⟩ default

def insertE : E (.fn [Ty.applyContext dataT, .int] dataT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl default)
    (.cons (recsE (.var .here)) (.cons (.var (.there .here)) (.cons (.var (.there .here)) .nil))))

def insertSvc : ServiceV T := { querySvc with apply := .closed insertE, invariants := invariantsR }

def doorM : MachineV T dataT .int :=
  { name := "door", key := .int, state := .int, instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl default)
      (.cons (.var .here) .nil))), initial := (0 : Int), on := .closed (.lam (.ctor ⟨0, by decide⟩ .nil default)),
    timers := some ⟨.closed (.lam (.ctor ⟨1, by decide⟩ .nil default)), .lateByAtMost 0 default⟩, entry := .closed (.lam (.list .nil default)),
    invariants := [], place := default }

def reqArgs : List Ty := [.int, .int, Ty.nil, Ty.nil]
def responseTyE : Ty := .fn [Ty.result Ty.nil Ty.nil] (.list .int)

def invContextT : Ty := Ty.machineContext dataT .int .int

def invM : MachineV T dataT .int :=
  let ctx : Expr T [] [invContextT] invContextT := .var .here
  let key : Expr T [] [invContextT] .int := .field (ft := .int) "key" 1 (by simp) ctx default
  let st : Expr T [] [invContextT] .int := .field (ft := .int) "state" 2 (by simp) ctx default
  let one : Expr T [] [invContextT] .bool := .bin (.eq rfl) key (.int 1) default
  let small : Expr T [] [invContextT] .bool := .bin .lt st (.int 5) default
  { doorM with name := "inv", invariants := [{ name := str! "one", holds := .closed (.lam (.bin .or (.not one) small default)), place := default },
      { name := str! "other", holds := .closed (.lam (.bin .or one small default)), place := default }] }

def reactM : MachineV T dataT .int :=
  let st : Expr T [] [invContextT, .int] .int := .field (ft := .int) "state" 2 (by simp) (.var .here) default
  { invM with
    name := "react"
    on := .closed (.lam (.case (.bin (.eq rfl) st (.int 0) default)
      (.cons (.bool true) (.ctor ⟨1, by decide⟩ (.cons (.int 1) .nil) default)
        (.cons (.bool false) (.ctor ⟨0, by decide⟩ .nil default) .nil)) ⟨4, rfl⟩ default)) }

def startRequestOf (st : Ty) : Expr T [] [] (.fn [Ty.machineContext dataT .int st] (.list (.dsl .request [.int]))) :=
  let ctx : Expr T [] [Ty.machineContext dataT .int st] (Ty.machineContext dataT .int st) := .var .here
  let key : Expr T [] [Ty.machineContext dataT .int st] .int := .field (ft := .int) "key" 1 (by simp) ctx default
  let handle : Expr T [] [Ty.machineContext dataT .int st] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl ⟨default, ⟨"m", "send"⟩⟩) .nil
  let body : Expr T [] [.int] responseTyE := .lam (.list (.cons (.var (.there .here)) .nil) default)
  let clo : Expr T [] [Ty.machineContext dataT .int st] (.dsl .closure [responseTyE]) :=
    .close ⟨⟨"m.f3", 7⟩, "", "", default⟩ (.cons key .nil) rfl rfl rfl body
  let req : Expr T [] [Ty.machineContext dataT .int st] (.dsl .request [.int]) :=
    .call (.prim .requestExternalCommand reqArgs rfl default) (.cons handle (.cons (.bin .add key (.int 1) default) (.cons clo .nil)))
  .lam (.list (.cons req .nil) default)

def startRequestE : Expr T [] [] (.fn [invContextT] (.list (.dsl .request [.int]))) := startRequestOf .int

def startM : MachineV T dataT .int := { reactM with name := "start", entry := .closed startRequestE }

def wrapIntE : E (.fn [.int] .int) := .lam (.var .here)

def writeSvcOf (m : MachineV T dataT .int) : ServiceV T :=
  { insertSvc with name := "w", declarations := [], subscriptions := [⟨⟨"set", .int, .closed wrapIntE, default⟩, "x"⟩],
                   machines := [m], declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil default)] }

def writeSvc : ServiceV T := writeSvcOf startM

def writeScript (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "write"
  boundScript f slots fun _ => f.event 0

def clockFireScript (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "clock"
  boundScript f slots fun _ => f.timer 0

/-- The event list row's nodes up to the pending table, built from a table that keeps the service's: the state's
variables, the event list's slots, the events' run, and the pending table after it. -/
def eventsRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) (nl dlt : Nat) {t : TermTable}
    (h0 : senv.tab.Le t) : Grown t (fun _ => SymState L f.v × Tm (L.sort (.list f.v.event)) × Tm .bool × Tm .bool) :=
  have chk := f.c.checked f.v f.hv
  have hfin := senv.ok.code.1
  (B.grown _ (SymState.vars_made (L := L) (v := f.v) 0)).bind fun h1 S =>
  have hS := (S.holds _ (.refl _)).1
  (B.grown _ (B.var_made (L.sort (.list f.v.event)) (stateWidth f.v))).bind fun h2 ev =>
  (B.grown _ (slotsOf_made (d := L.dtOf (.list f.v.event)) (dt := dlt) (n := nl) (ss := [L.sort f.v.event])
    (ev.holds _ (.refl _)).1)).bind fun h3 sl =>
  (G.int 0).bind fun h4 q =>
  have l14 := h2.trans (h3.trans h4)
  have hS4 := hS.le l14
  (B.grown _ (encodeEvents_made chk (f.lf.inSites chk.reach) (f.lf.shapesHold chk.sites chk.reach) senv hfin.1
    sl.val (h0.trans (h1.trans l14)) (h0.trans (h1.trans l14)) ((sl.holds _ (.refl _)).1.le h4) hS4.2.1 hS4.1
    hS4.2.2.2.2.2 hS4.2.2.2.1 q.valid)).bind fun h5 eo =>
  (encodePending L senv.toStepEnv ⟨S.val.pending.id, hS4.2.2.2.2.1.le h5⟩
    ⟨eo.val.1.news.map PendingSlot.slot, (eo.holds _ (.refl _)).2.1.2.2.2.1⟩).bind fun _ pp =>
  .pure (S.val, ev.val, eo.val.2, pp.2.tm)

def eventsScript (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "write"
  let L := svcLayout f.lf slots [] [(.list f.v.event, slots)]
  let (_, nl, dlt) ← enc (collD L f.lf.table (.list f.v.event) [f.v.event])
  let senv ← f.senv L
  let some vars := (stateTys f.v ++ [Ty.list f.v.event]).mapM L.sort? | throw "no sort"
  let r := eventsRun f L senv nl dlt (TermTable.le_fork senv.tab)
  let (S, ev, c, cp) := r.val
  let tail : SB (List (Tm .bool)) := do
    let wf ← optB "no well-formedness" (S.wf L f.lf)
    let below ← optB "no pending bound" (pendingBelowT L S.pending S.nextId)
    let wfl ← optB "no list well-formedness" ((atomsT L .wf f.lf.table (.list f.v.event)).map (· (pure ev)))
    pure [wf, below, wfl, senv.code.service.apply.fits, c, cp]
  match tail.run r.tab with
  | (.error m, _) => throw m
  | (.ok asserts, st) => Script.ofNodes senv.datatypes vars false [] st asserts

def octxT : Ty := Ty.ownCommandContext dataT .int

def twiceOwnDecideE : E (.fn [octxT] (Ty.result (.list .int) .str)) :=
  let payload : Expr T [] [octxT] .int := .field (ft := .int) "payload" 1 (by simp) (.var .here) default
  .lam (.ctor ⟨0, by decide⟩ (.cons (.list (.cons payload (.cons payload .nil)) default) .nil) default)

def twiceOwnC : OwnCommandV T dataT .int :=
  { handle := "twice", payload := .int, rejection := .str, callers := (), validates := validatesR,
    decide := .closed twiceOwnDecideE, ensures := [], place := default }

def twiceScriptOf (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "twice"
  boundScript f slots fun _ => f.command 0

def responseMScriptOf (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "write"
  boundScript f slots (responseAt 0 0 (stateWidth f.v) (stateWidth f.v + 1))

def putHandleE {Γ : List Ty} : Expr T [] Γ (.dsl .ownCommand [dataT, .int, .int, .str]) :=
  .call (.prim .ownCommand [dataT, .int, .int, .str] rfl ⟨default, ⟨"m", "put"⟩⟩)
    (.cons (.list (.cons (.call (.prim .rule [.int] rfl default)
        (.cons (.str (str! "positive")) (.cons (.close ⟨⟨"m.f20", 1⟩, "", "", default⟩ .nil rfl rfl rfl validatesE) .nil))) .nil) default)
      (.cons (.close ⟨⟨"m.f20", 2⟩, "", "", default⟩ .nil rfl rfl rfl twiceOwnDecideE)
        (.cons (.list .nil default) .nil)))

/-- The own key of the layout `L` whose handle is `name`. -/
def Fixture.ownKey (f : Fixture) (L : Layout) (name : String) : Except String { k // k ∈ L.ownsOf f.v.event } :=
  match (L.ownsOf f.v.event).attach.find? (·.1.name.name == name) with
  | some k => pure k
  | none => throw s!"{f.v.name}: the layout has no own request {name}"

/-- The request of the own command or query `name` at the payload 3, each value its response captures 5, with the
claim that it is in the table it is built in. -/
def Fixture.ownRequest (f : Fixture) (L : Layout) (name : String) :
    Except String { r : EncM (Tm (L.sort (.dsl .request [f.v.event]))) //
      ∀ st, MadeOk st (r.run st) fun X x => x.Valid X } := do
  let ⟨key, _⟩ ← f.ownKey L name
  if h : key.event = f.v.event ∧ key.payload = .int ∧ ∀ t ∈ key.response.Γ, t = .int then
    pure ⟨do
      let r ← ownT L f.T key ((← B.int 3).cast (by rw [h.2.1]))
        (← key.response.Γ.mapM fun _ => do pure ⟨.int, ← B.int 5⟩)
      pure (r.cast (by rw [h.1])), fun st => by
        refine MadeOk.bind (MadeOk.ofB (B.int_made 3)) fun x st1 _ hx => ?_
        refine MadeOk.bind (MadeOk.mapM (R := fun _ X (y : Σ s, Tm s) => y.2.Valid X) _ fun _ _ _ _ =>
          MadeOk.bind (MadeOk.ofB (B.int_made 5)) fun _ _ _ hy => MadeOk.pure fun X hX => (hy X hX).1)
          fun ys st2 h2 hys => ?_
        refine MadeOk.bind (ownT_made ((hx _ h2).1.cast _) ((forall2_all (Q := fun y : (Σ s, Tm s) => y.2.Valid st2)
          (Q' := fun _ => True) (fun _ _ h => iff_of_true h trivial) (hys _ (.refl _))).2 fun _ _ => trivial))
          fun r _ _ hr => ?_
        exact MadeOk.pure fun X hX => (hr X hX).1.cast _⟩
  else throw s!"{f.v.name}: {name} is no own request of Int payload whose response captures Ints"

/-- The own requests' queue at the places from `j`, each slot occupied. -/
def queueOf {L : Layout} {e : Ty} : (rs : List (Tm (L.sort (.dsl .request [e])))) → (j : Nat) → {t : TermTable} →
    (∀ r ∈ rs, r.Valid t) → Grown t (OwnsIn L e)
  | [], _, _, _ => .pure ⟨[], by simp [SlotsValid]⟩
  | r :: rs, j, _, hrs =>
    (G.lit true).bind fun h1 fl =>
    (G.int j).bind fun h2 p =>
    (queueOf rs (j + 1) fun r' hr' => (hrs r' (List.mem_cons_of_mem _ hr')).le (h1.trans h2)).bind fun h3 S =>
    have hr : (OwnSlot.slot ⟨fl.tm, p.tm, r⟩).2.Valid _ := by
      exact ⟨p.valid.le h3, (hrs r List.mem_cons_self).le (h1.trans (h2.trans h3)), trivial⟩
    .pure ⟨⟨fl.tm, p.tm, r⟩ :: S.val, slotsValid_cons.2 ⟨⟨fl.valid.le (h2.trans h3), hr⟩, S.valid⟩⟩

/-- The cascade rows' nodes, built from a table that keeps the service's and the requests `rs`: the state's
variables, the requests' queue from place 0, the terms before the cascade, and the cascade over `fuel` own steps. -/
def cascadeRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) (fuel : Nat) {t : TermTable}
    (h0 : senv.tab.Le t) (rs : List (Tm (L.sort (.dsl .request [f.v.event])))) (hrs : ∀ r ∈ rs, r.Valid t) :
    Grown t (fun _ => SymState L f.v × Tm .bool) :=
  have : Runnable f.v := f.c.runnable f.hv
  (B.grown _ (SymState.vars_made (L := L) (v := f.v) 0)).bind fun h1 S =>
  have hS := (S.holds _ (.refl _)).1
  (queueOf rs 0 fun r hr => (hrs r hr).le h1).bind fun h2 Q =>
  (G.lit false).bind fun h3 ff =>
  (G.int rs.length).bind fun h4 n =>
  have l24 := h2.trans (h3.trans h4)
  have hS4 := hS.le l24
  (encodeSettle L (f.c.checked f.v f.hv) senv none fuel 0 (h0.trans (h1.trans l24)) ⟨S.val.now.id, hS4.2.1⟩
    ⟨Q.val, Q.valid.le (h3.trans h4)⟩
    ⟨⟨ff.tm, ⟨S.val.data, S.val.machines, S.val.nextId, [], [], n.tm, []⟩, S.val.fresh⟩,
      ff.valid.le h4, ⟨hS4.1, hS4.2.2.2.2.2, hS4.2.2.2.1, by simp [SlotsValid], by simp [SlotsValid], n.valid,
        by simp [SlotsValid]⟩, hS4.2.2.1⟩).bind fun _ sc =>
  .pure (S.val, sc.2.tm)

/-- The own command row's nodes, built from a table that keeps the service's: the state's variables, the response's
capture 5, the payload's variable, and the command from an empty queue. -/
def ownCommandRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) {x : OwnCommandV f.T f.v.data f.v.event}
    (hx : x ∈ f.v.ownCommands) {cc : CommandCode L x} (hcc : cc.Ok senv.tab) (N : Found L Ty.nil)
    (R : Found L (Ty.result Ty.nil x.rejection))
    {site : StructureFreeSite f.T [.int] (Ty.fn [Ty.result Ty.nil x.rejection] (.list f.v.event))}
    {d : SiteDef f.T L [.int] [Ty.result Ty.nil x.rejection] (.list f.v.event)} (hd : d.Ok senv.tab site)
    {t : TermTable} (h0 : senv.tab.Le t) : Grown t (fun _ => SymState L f.v × Tm .bool) :=
  have : Runnable f.v := f.c.runnable f.hv
  (B.grown _ (SymState.vars_made (L := L) (v := f.v) 0)).bind fun h1 S =>
  have hS := (S.holds _ (.refl _)).1
  (G.int 5).bind fun h2 five =>
  (G.int 0).bind fun h3 q =>
  (G.var (L.sort x.payload) (stateWidth f.v)).bind fun h4 si =>
  have l24 := h2.trans (h3.trans h4)
  have hS4 := hS.le l24
  (encodeOwnCommand L (f.c.checked f.v f.hv) senv x hx hcc N R hd (h0.trans (h1.trans l24))
    (σ := (Code.ofSorted (L := L) .int five.tm, ()))
    ⟨Code.Valid.ofSorted (L := L) (t := .int) rfl (five.valid.le (h3.trans h4)), trivial⟩ ⟨S.val.data.id, hS4.1⟩
    ⟨S.val.now.id, hS4.2.1⟩ ⟨S.val.fresh.id, hS4.2.2.1⟩ ⟨S.val.nextId.id, hS4.2.2.2.1⟩ (q.lift h4) si
    ⟨S.val.machines, hS4.2.2.2.2.2⟩).bind fun _ r =>
  .pure (S.val, r.2.tm)

def internalScriptOf (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "own"
  let L := svcLayout f.lf slots
  let senv ← f.senv L
  let ⟨key, hk⟩ ← f.ownKey L "put_own"
  show Except String AnyScript from match senv.owns key hk, senv.owns_ok key hk with
  | ⟨.command x hx [.int] _ htys, _, code, _⟩, hok => do
    let some vars := (stateTys f.v ++ [x.payload]).mapM L.sort? | throw "no sort"
    let r := ownCommandRun f L senv hx hok.1.1 (senv.own hk (by simp [htys])) (senv.own hk (by simp [htys])) hok.2
      (TermTable.le_fork senv.tab)
    let (S, cond) := r.val
    let tail : SB (List (Tm .bool)) := do
      let wf ← optB "no well-formedness" (S.wf L f.lf)
      let below ← optB "no pending bound" (pendingBelowT L S.pending S.nextId)
      pure [wf, below, code.2, senv.code.service.apply.fits, cond]
    match tail.run r.tab with
    | (.error m, _) => throw m
    | (.ok asserts, st) => Script.ofNodes senv.datatypes vars false [] st asserts
  | _, _ => throw "own: put_own is no own command whose response captures one Int"

/-- The own request row's nodes, built from a table that keeps the service's: the state's variables, the request's
variable, and the request's own step. -/
def dispRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) {t : TermTable} (h0 : senv.tab.Le t) :
    Grown t (fun _ => SymState L f.v × Tm (L.sort (.dsl .request [f.v.event])) × Tm .bool) :=
  have : Runnable f.v := f.c.runnable f.hv
  (B.grown _ (SymState.vars_made (L := L) (v := f.v) 0)).bind fun h1 S =>
  have hS := (S.holds _ (.refl _)).1
  (G.var (L.sort (.dsl .request [f.v.event])) (stateWidth f.v)).bind fun h2 req =>
  (G.int 0).bind fun h3 q =>
  have l13 := h2.trans h3
  have hS3 := hS.le l13
  (encodeOwnStep L (f.c.checked f.v f.hv) senv none (h0.trans (h1.trans l13)) ⟨S.val.data.id, hS3.1⟩
    ⟨S.val.now.id, hS3.2.1⟩ ⟨S.val.fresh.id, hS3.2.2.1⟩ ⟨S.val.nextId.id, hS3.2.2.2.1⟩ q (req.lift h3)
    ⟨S.val.machines, hS3.2.2.2.2.2⟩).bind fun _ r =>
  .pure (S.val, req.tm, r.2.tm)

def dispScriptOf (s : Steps) (slots : Nat) (name : String) : Except String AnyScript := do
  let f ← s.service "dispatch"
  let L := svcLayout f.lf slots
  let senv ← f.senv L
  let request ← f.ownRequest L name
  let some vars := (stateTys f.v ++ [Ty.dsl .request [f.v.event]]).mapM L.sort? | throw "no sort"
  let r := dispRun f L senv (TermTable.le_fork senv.tab)
  let (S, req, cond) := r.val
  let tail : SB (List (Tm .bool)) := do
    let wf ← optB "no well-formedness" (S.wf L f.lf)
    let below ← optB "no pending bound" (pendingBelowT L S.pending S.nextId)
    let codes ← B.allT ((L.ownsOf f.v.event).attach.map fun k => ownCodesT L f.c.P f.v senv k.1 k.2)
    pure [wf, below, senv.code.service.apply.fits, codes, cond, ← B.eq req (← encB request.1)]
  match tail.run r.tab with
  | (.error m, _) => throw m
  | (.ok asserts, st) => Script.ofNodes senv.datatypes vars false [] st asserts

def cascadeTermsOf (s : Steps) (slots fuel : Nat) (names : List String) : Except String AnyScript := do
  let f ← s.service "dispatch"
  let L := svcLayout f.lf slots
  let senv ← f.senv L
  let requests ← names.mapM (f.ownRequest L)
  let some vars := (stateTys f.v).mapM L.sort? | throw "no sort"
  let built := B.grown _ (MadeOk.mapM (f := Subtype.val) (st := senv.tab.fork) requests fun r _ st _ => r.2 st)
  match hb : built.val.val with
  | .error m => throw s!"no encoding: {repr m}"
  | .ok rs =>
    let r := cascadeRun f L senv fuel ((TermTable.le_fork senv.tab).trans built.le) rs
      ((forall2_all (Q := fun y : Tm (L.sort (.dsl .request [f.v.event])) => y.Valid built.tab) (Q' := fun _ => True)
        (fun _ _ h => iff_of_true h trivial) (built.val.holds _ (.refl _) rs hb)).2 fun _ _ => trivial)
    let (S, cond) := r.val
    let tail : SB (List (Tm .bool)) := do
      let wf ← optB "no well-formedness" (S.wf L f.lf)
      let below ← optB "no pending bound" (pendingBelowT L S.pending S.nextId)
      let codes ← B.allT ((L.ownsOf f.v.event).attach.map fun k => ownCodesT L f.c.P f.v senv k.1 k.2)
      pure [wf, below, senv.code.service.apply.fits, codes, cond]
    match tail.run r.tab with
    | (.error m, _) => throw m
    | (.ok asserts, st) => Script.ofNodes senv.datatypes vars false [] st asserts

def onceBodyE : Expr T [] [] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list .nil default)

def oncePutE : Expr T [] [Ty.reactionContext dataT, .int] (.dsl .request [.int]) :=
  let ev : Expr T [] [Ty.reactionContext dataT, .int] .int := .var (.there .here)
  let clo : Expr T [] [Ty.reactionContext dataT, .int] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨⟨"m.f24", 1⟩, "", "", default⟩ .nil rfl rfl rfl onceBodyE
  .call (.prim .requestCommand [dataT, .int, .int, .str] rfl default)
    (.cons putHandleE (.cons (.bin .add ev (.int 10) default) (.cons clo .nil)))

def onceE : Expr T [] [] (.fn [Ty.reactionContext dataT, .int] (.list (.dsl .request [.int]))) :=
  .lam (boolCase (.bin .lt (.var (.there .here)) (.int 5) default) (.list (.cons oncePutE .nil) default) (.list .nil default))

def cascSvc (cascadeLimit : Nat) : ServiceV T :=
  { writeSvc with name := "c", declarations := [.ownCommand { twiceOwnC with handle := "put" }], reactions := [⟨"once", .closed onceE, default⟩],
                  cascadeLimit := cascadeLimit }

def onceKey : OwnKey := .command .int "put" .int .str ⟨⟨⟨"m.f24", 1⟩, "", "", default⟩, []⟩

def cascEventTermsOf (s : Steps) (cascadeLimit : Nat) (slots : Nat) : Except String AnyScript := do
  let f ← s.service s!"cascade{cascadeLimit}"
  boundScript f slots fun _ => f.event 0

def tickClockTerms (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "tick"
  boundScript f slots fun _ => f.timer 0
