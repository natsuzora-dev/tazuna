import Tazuna.Smt.Step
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

def siteTys {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) : List Ty := Γ ++ Tazuna.Ir.ExprAt.tys s.body

def dataT : Ty := .table .int .int
def qctxT : Ty := Ty.queryContext dataT .str .int

def enc {α : Type} (x : Except EncodeGaps α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"

def encs {α : Type} (x : Except (List EncodeGaps) α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"

/-- Building in a table, failing with a message. -/
abbrev SB := ExceptT String B

def encB {α : Type} (x : EncM α) : SB α := ExceptT.mk do pure ((← x.run).mapError fun r => s!"no encoding: {repr r}")

def optB {α : Type} (what : String) (x : OptionT B α) : SB α := ExceptT.mk do
  pure (match ← x.run with | some a => .ok a | none => .error what)

def lift {α : Type} (x : Except String α) : SB α := ExceptT.mk (pure x)

def termTysOf {T : TypeTable} (v : ServiceV T) : Except String (PLift (TermTys v)) :=
  if h : v.data.termCoded = true ∧ v.event.termCoded = true ∧ v.caller.termCoded = true ∧
      (∀ m ∈ v.machines, m.key.termCoded = true) ∧ (∀ x ∈ v.commands, x.payload.termCoded = true) ∧
      (∀ q ∈ v.queries, q.payload.termCoded = true ∧ q.result.termCoded = true) ∧
      (∀ s ∈ v.subscriptions, s.event.termCoded = true) ∧
      (∀ sh ∈ shapes v, sh.payload.termCoded = true ∧ sh.result.termCoded = true) then
    if h' : (∀ x ∈ v.ownCommands, x.payload.termCoded = true) ∧
        (∀ q ∈ v.ownQueries, q.payload.termCoded = true ∧ q.result.termCoded = true) then
      .ok ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h'.1, h'.2, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
    else .error s!"{v.name}: an own request's type is not coded by terms"
  else .error s!"{v.name}: a state or wire type is not coded by terms"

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

def codedOf (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Except String (PLift (StateCoded L lf)) :=
  if h : StateCoded L lf then .ok ⟨h⟩ else .error s!"{v.name}: the layout does not code the state"

/-- A step's questions as prove asks them (`questionsOf`), built by the nodes prove's `stepAsk` builds: the bound's,
then each target's, each with the context it is asked after and the script that adds its goal. -/
def stepQuestions (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v}
    (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    List (Option FaultTarget × Script × Script) :=
  match kindNodes L P v senv coded inp (Interning.on senv.tab.fork) with
  | ((_, t, context, side, held, cond, bound, goals), st) =>
    let base : Script := { datatypes := senv.datatypes, vars := stateSorts lf coded ++ inp.sorts senv.inputs,
                           shows := List.range (stateTys v ++ inp.tys).length, tab := st.tab }
    let tctx := context ++ [side, held, cond]
    (none, { base with asserts := context }, { base with asserts := context ++ [bound] }) ::
      (stepTargets L v t).zipIdx.map fun (g, j) =>
        (some g, { base with asserts := tctx }, { base with asserts := tctx ++ goals[j]?.toList })

def boundScript (L : Layout) (P : List (AnySite T)) (v : ServiceV T)
    (inp : (lf : LayoutFacts v) → (slots : Nat) → Except String (SymInput L v lf slots)) : Except String Script := do
  let lf ← lfOf v
  let senv ← encs (ServiceEnv.of L P v (← termTysOf v).down lf)
  let ⟨coded⟩ ← codedOf L lf
  let some (_, _, q) := (stepQuestions L P v senv coded (← inp lf senv.nT)).head? | throw "no bound question"
  pure q

/-- The assertions `body` builds at the state's variables, after the state's well-formedness and its pending ids'
bound, built in a fork of the service's table. -/
def overState (L : Layout) {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (inputs : List Ty) (body : SymState L v → SB (List (Tm .bool))) : Except String Script := do
  let some vars := (stateTys v ++ inputs).mapM L.sort? | throw "no sort"
  let run : SB (List (Tm .bool)) := do
    let S : SymState L v ← SymState.vars (L := L) 0
    let wf ← optB "no well-formedness" (S.wf L lf)
    let below ← encB (pendingBelowT L lf S.pending S.nextId)
    pure (wf :: below :: (← body S))
  match run.run (Interning.on senv.tab.fork) with
  | (.error m, _) => throw m
  | (.ok asserts, st) => pure { datatypes := senv.datatypes, vars, tab := st.tab, asserts }

def responseAt {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (k j : Nat) (toVar valueVar : Nat) (slots : Nat) :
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

def evT : Ty := .tuple [.int, .int]

def wrapE : E (.fn [evT] evT) := .lam (.var .here)

def applyE : E (.fn [Ty.applyContext dataT, evT] dataT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl default)
    (.cons (recsE (.var .here)) (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩ default)
      (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨1, by decide⟩ default) .nil))))

def invariantsE : E (.fn [dataT] .bool) :=
  .lam (.bin .lt (.call (.prim .tableSize [.int, .int] rfl default) (.cons (.var .here) .nil)) (.int 3) default)

def invariantsR : List (RuleV T dataT) := [{ name := str! "small", holds := .closed invariantsE, place := default }]

def eventSvc : ServiceV T :=
  { name := "e", data := dataT, event := evT, caller := .str, initial := Builtin.tableEmpty,
    apply := .closed applyE,
    subscriptions := [⟨⟨"set", evT, .closed wrapE, default⟩, "x"⟩], declarations := [],
    machines := [], reactions := [],
    invariants := invariantsR, deadlines := [], cascadeLimit := 0,
    declared := [], place := default }

def eventI : Fin eventSvc.subscriptions.length := ⟨0, by decide⟩

def evContextT : Ty := Ty.machineContext dataT .int .int

def evOnE : Expr T [] [] (.fn [evContextT, evT] (Ty.next .int)) :=
  let st : Expr T [] [evContextT, evT] .int := .field (ft := .int) "state" 2 (by simp) (.var .here) default
  .lam (.case (.bin (.eq rfl) st (.int 0) default)
    (.cons (.bool true) (.ctor ⟨1, by decide⟩ (.cons (.int 1) .nil) default)
      (.cons (.bool false) (.ctor ⟨0, by decide⟩ .nil default) .nil)) ⟨4, rfl⟩ default)

def evInvE : Expr T [] [] (.fn [evContextT] .bool) :=
  let st : Expr T [] [evContextT] .int := .field (ft := .int) "state" 2 (by simp) (.var .here) default
  .lam (.bin .lt st (.int 1) default)

def evM : MachineV T dataT evT :=
  { name := "calm", key := .int, state := .int,
    instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl default) (.cons (.var .here) .nil))),
    initial := (0 : Int), on := .closed evOnE,
    timers := some ⟨.closed (.lam (.ctor ⟨1, by decide⟩ .nil default)), .lateByAtMost 0 default⟩,
    entry := .closed (.lam (.list .nil default)),
    invariants := [{ name := str! "calm", holds := .closed evInvE, place := default }], place := default }

def evMSvc : ServiceV T := { eventSvc with name := "em", machines := [evM] }

def evMI : Fin evMSvc.subscriptions.length := ⟨0, by decide⟩

def cctxT : Ty := Ty.commandContext dataT .str .int

def payloadOf : Expr T [] [cctxT] .int := .field (ft := .int) "payload" 2 (by simp) (.var .here) default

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

abbrev instT : Ty := .point .ms

def addMs {Γ : List Ty} (x : Expr T [] Γ instT) (n : Expr T [] Γ .int) : Expr T [] Γ instT :=
  .call (.prim .instantAdd [] rfl default) (.cons x (.cons (.call (.prim .durationMilliseconds [] rfl default) (.cons n .nil)) .nil))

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

abbrev dueT : Ty := Ty.option instT

def dueTimerE : Expr T [] [] (.fn [Ty.timerContext dataT .int dueT] (Ty.option (Ty.timer dueT))) :=
  let st : Expr T [] [Ty.timerContext dataT .int dueT] dueT := .field (ft := dueT) "state" 2 (by simp) (.var .here) default
  let some' : Expr T [] [instT, Ty.timerContext dataT .int dueT] (Ty.option (Ty.timer dueT)) :=
    .ctor ⟨0, by decide⟩
      (.cons (.ctor ⟨0, by decide⟩ (.cons (.var .here)
        (.cons (.ctor ⟨0, by decide⟩ (.cons (addMs (.var .here) (.int 1000)) .nil) default) .nil)) default) .nil) default
  .lam (.case st (.cons (.ctor ⟨0, by decide⟩ (.cons .bind .nil)) some'
    (.cons (.ctor ⟨1, by decide⟩ .nil) (.ctor ⟨1, by decide⟩ .nil default)
      .nil)) ⟨4, rfl⟩ default)

def dueM : MachineV T dataT .int :=
  { name := "due", key := .int, state := dueT, instances := reactM.instances, initial := .inr (.inl ()),
    on := .closed (.lam (.ctor ⟨0, by decide⟩ .nil default)), timers := some ⟨.closed dueTimerE, .lateByAtMost 20 default⟩,
    entry := .closed (startRequestOf dueT), invariants := [], place := default }

def wrapIntE : E (.fn [.int] .int) := .lam (.var .here)

def writeSvcOf (m : MachineV T dataT .int) : ServiceV T :=
  { insertSvc with name := "w", declarations := [], subscriptions := [⟨⟨"set", .int, .closed wrapIntE, default⟩, "x"⟩],
                   machines := [m], declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil default)] }

def writeSvc : ServiceV T := writeSvcOf startM

def writeSites : List (AnySite T) := Tazuna.Ir.ExprAt.sites .nil startRequestE

def writeScript (slots : Nat) : Except String Script := do
  boundScript (svcLayout (← lfOf writeSvc) slots) writeSites writeSvc fun _ _ => pure (.event ⟨0, by decide⟩ (stateWidth writeSvc))

def clockFireSvc : ServiceV T := { writeSvcOf dueM with name := "k", cascadeLimit := 2 }

def dueSites : List (AnySite T) := Tazuna.Ir.ExprAt.sites .nil (startRequestOf dueT)

def clockFireScript (slots : Nat) : Except String Script := do
  let w := stateWidth clockFireSvc
  boundScript (svcLayout (← lfOf (writeSvcOf dueM)) slots) dueSites clockFireSvc fun _ _ => pure (.timer ⟨0, by decide⟩ w)

def eventsScript (slots : Nat) : Except String Script := do
  let lf ← lfOf writeSvc
  let L := svcLayout lf slots [] [(.list .int, slots)]
  let (_, nl, dlt) ← enc (collD L lf.table (.list .int) [.int])
  let senv ← encs (ServiceEnv.of L writeSites writeSvc (← termTysOf writeSvc).down lf)
  let apply := senv.code.service.apply
  overState L senv [.list .int] fun S => do
    let events : Tm (L.sort (.list writeSvc.event)) ← B.var _ (stateWidth writeSvc)
    let (o, c) ← encodeEvents L writeSvc lf senv apply S.now
      (← slotsOf (L.dtOf (.list writeSvc.event)) dlt nl [L.sort writeSvc.event] events) S.data S.machines S.nextId
      (← B.int 0)
    let (_, cp) ← encodePending L senv.toStepEnv S.pending o.news
    let wfl ← optB "no list well-formedness" (atomsT L .wf lf.table (.list .int) (B.var _ (stateWidth writeSvc)))
    pure [wfl, apply.fits, c, cp]

def twiceDecideE : E (.fn [cctxT] (Ty.result (.list .int) .str)) :=
  .lam (.ctor ⟨0, by decide⟩ (.cons (.list (.cons payloadOf (.cons payloadOf .nil)) default) .nil) default)

def twiceC : CommandV T dataT .int .str :=
  { handle := "twice", payload := .int, rejection := .str, callers := ⟨[str! "alice"], by simp⟩, validates := validatesR,
    decide := .closed twiceDecideE, ensures := [], place := default }

def octxT : Ty := Ty.ownCommandContext dataT .int

def twiceOwnDecideE : E (.fn [octxT] (Ty.result (.list .int) .str)) :=
  let payload : Expr T [] [octxT] .int := .field (ft := .int) "payload" 1 (by simp) (.var .here) default
  .lam (.ctor ⟨0, by decide⟩ (.cons (.list (.cons payload (.cons payload .nil)) default) .nil) default)

def twiceOwnC : OwnCommandV T dataT .int :=
  { handle := "twice", payload := .int, rejection := .str, callers := (), validates := validatesR,
    decide := .closed twiceOwnDecideE, ensures := [], place := default }

def twiceSvc : ServiceV T := { writeSvc with name := "t", declarations := [.command twiceC] }

def ownSvc : ServiceV T := { writeSvc with name := "w", declarations := [.ownCommand twiceOwnC] }

def twiceScriptOf (slots : Nat) : Except String Script := do
  let w := stateWidth twiceSvc
  boundScript (svcLayout (← lfOf twiceSvc) slots) writeSites twiceSvc fun _ _ => pure (.command ⟨0, by decide⟩ w (w + 1))

def responseMScriptOf (slots : Nat) : Except String Script := do
  boundScript (svcLayout (← lfOf writeSvc) slots) writeSites writeSvc (fun _ => responseAt 0 0 (stateWidth writeSvc) (stateWidth writeSvc + 1))

def putHandleE {Γ : List Ty} : Expr T [] Γ (.dsl .ownCommand [dataT, .int, .int, .str]) :=
  .call (.prim .ownCommand [dataT, .int, .int, .str] rfl ⟨default, ⟨"m", "put"⟩⟩)
    (.cons (.list (.cons (.call (.prim .rule [.int] rfl default)
        (.cons (.str (str! "positive")) (.cons (.close ⟨⟨"m.f20", 1⟩, "", "", default⟩ .nil rfl rfl rfl validatesE) .nil))) .nil) default)
      (.cons (.close ⟨⟨"m.f20", 2⟩, "", "", default⟩ .nil rfl rfl rfl twiceOwnDecideE)
        (.cons (.list .nil default) .nil)))

def responseFiveE : Expr T [] [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list (.cons (.var (.there .here)) .nil) default)

def responseFive : StructureFreeSite T [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨⟨⟨"m.f22", 1⟩, "", "", default⟩, [], .nil, rfl, rfl, responseFiveE⟩, rfl⟩

def internalScriptOf (slots : Nat) : Except String Script := do
  let lf ← lfOf ownSvc
  let L := svcLayout lf slots (siteTys responseFive)
  let senv ← encs (ServiceEnv.of L [responseFive.any] ownSvc (← termTysOf ownSvc).down lf)
  let apply := senv.code.service.apply
  let N ← enc (Found.of L lf.table Ty.nil)
  let R ← enc (Found.of L lf.table (Ty.result Ty.nil twiceOwnC.rejection))
  overState L senv [.int] fun S => do
    let (cc, cx) ← encB (CommandCode.of L twiceOwnC rfl)
    let d ← encB (responseFive.define L rfl rfl)
    let five := Code.ofSorted (L := L) .int (← B.int 5)
    let (_, cond) ← encodeOwnCommand L ownSvc lf senv twiceOwnC
      (List.mem_filterMap.2 ⟨.ownCommand twiceOwnC, List.mem_singleton_self _, rfl⟩) cc N R d (five, ()) apply
      S.data S.now S.fresh S.nextId (← B.int 0) (← B.var _ (stateWidth ownSvc)) S.machines
    pure [cx, apply.fits, cond]

def nextResolveE : E (.fn [Ty.ownQueryContext dataT .int] .int) :=
  .lam (.bin .add (.field (ft := .int) "payload" 1 (by simp) (.var .here) default) (.int 1) default)

def nextQ : OwnQueryV T dataT :=
  { handle := "next", payload := .int, result := .int, callers := (), validates := validatesR,
    resolve := .closed nextResolveE, place := default }

def responseIsEventE : Expr T [] [] (.fn [.int] (.list .int)) := .lam (.list (.cons (.var .here) .nil) default)

def responseIsEvent : StructureFreeSite T [] (.fn [.int] (.list .int)) := ⟨⟨⟨⟨"m.f23", 1⟩, "", "", default⟩, [], .nil, rfl, rfl, responseIsEventE⟩, rfl⟩

def dispSvc : ServiceV T := { twiceSvc with name := "o", declarations := [.ownCommand twiceOwnC, .ownQuery nextQ] }

def dispSites : List (AnySite T) := writeSites ++ [responseFive.any, responseIsEvent.any]

def twiceKey : OwnKey := .command .int "twice" .int .str ⟨responseFive.site, [.int]⟩
def nextKey : OwnKey := .query .int "next" .int .int ⟨responseIsEvent.site, []⟩
def dispLayoutOf (lf : LayoutFacts dispSvc) (slots : Nat) : Layout :=
  let L := svcLayout lf slots (siteTys responseFive ++ siteTys responseIsEvent ++
    [Ty.nil, Ty.result Ty.nil .str, .tuple [.int], .tuple []])
  Layout.addTys (fun _ => slots) lf.table { L with owns := L.owns ++ [twiceKey, nextKey] } []

def dispScriptOf (slots : Nat) (request : (L : Layout) → EncM (Tm (L.sort (.dsl .request [dispSvc.event])))) :
    Except String Script := do
  let lf ← lfOf dispSvc
  let L := dispLayoutOf lf slots
  let senv ← encs (ServiceEnv.of L dispSites dispSvc (← termTysOf dispSvc).down lf)
  let apply := senv.code.service.apply
  overState L senv [.dsl .request [.int]] fun S => do
    let req : Tm (L.sort (.dsl .request [dispSvc.event])) ← B.var _ (stateWidth dispSvc)
    let ⟨_, cond⟩ ← encodeOwnStep L dispSites none dispSvc lf senv senv.requests apply S.data S.now
      S.fresh S.nextId (← B.int 0) req S.machines
    let codes ← B.allT ((L.ownsOf dispSvc.event).attach.map fun k => ownCodesT L dispSites dispSvc senv k.1 k.2)
    pure [apply.fits, codes, cond, ← B.eq req (← encB (request L))]

def cascadeTermsOf (slots fuel : Nat) (requests : List ((L : Layout) → EncM (Tm (L.sort (.dsl .request [dispSvc.event])))))
    : Except String Script := do
  let lf ← lfOf dispSvc
  let L := dispLayoutOf lf slots
  let senv ← encs (ServiceEnv.of L dispSites dispSvc (← termTysOf dispSvc).down lf)
  let apply := senv.code.service.apply
  overState L senv [] fun S => do
    let reqs ← requests.mapM fun f => encB (f L)
    let e :: _ := reqs | throw "no request"
    let queue : List (OwnSlot L dispSvc.event) ← reqs.zipIdx.mapM fun (e, j) => do
      pure ⟨← B.lit true, ← B.int j, e⟩
    let t : StepTerms L dispSvc lf :=
      ⟨← B.lit false, ⟨S.data, S.machines, S.nextId, [], [], ← B.int reqs.length, []⟩, S.fresh⟩
    let ⟨_, cond⟩ ← encodeSettle L dispSites none dispSvc lf senv apply e S.now fuel 0 queue t
    let codes ← B.allT ((L.ownsOf dispSvc.event).attach.map fun k => ownCodesT L dispSites dispSvc senv k.1 k.2)
    pure [apply.fits, codes, cond]

def onceBodyE : Expr T [] [] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list .nil default)

def onceSite : StructureFreeSite T [] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨⟨⟨"m.f24", 1⟩, "", "", default⟩, [], .nil, rfl, rfl, onceBodyE⟩, rfl⟩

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

def cascSites : List (AnySite T) := writeSites ++ [onceSite.any]

def onceKey : OwnKey := .command .int "put" .int .str ⟨⟨⟨"m.f24", 1⟩, "", "", default⟩, []⟩

def cascEventTermsOf (cascadeLimit : Nat) (slots : Nat) : Except String Script := do
  let v := cascSvc cascadeLimit
  boundScript (svcLayout (← lfOf (cascSvc cascadeLimit)) slots) cascSites v fun _ _ =>
    pure (.event ⟨0, by simp [v, cascSvc, writeSvc, writeSvcOf]⟩ (stateWidth v))

def tickContextT : Ty := Ty.machineContext dataT .int dueT

def tickRequestE : Expr T [] [] (.fn [tickContextT] (.list (.dsl .request [.int]))) :=
  let ctx : Expr T [] [tickContextT] tickContextT := .var .here
  let key : Expr T [] [tickContextT] .int := .field (ft := .int) "key" 1 (by simp) ctx default
  let clo : Expr T [] [tickContextT] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨⟨"m.f24", 1⟩, "", "", default⟩ .nil rfl rfl rfl onceBodyE
  let put : Expr T [] [tickContextT] (.dsl .request [.int]) :=
    .call (.prim .requestCommand [dataT, .int, .int, .str] rfl default)
      (.cons putHandleE (.cons (.bin .add key (.int 10) default) (.cons clo .nil)))
  .lam (boolCase (.bin .lt key (.int 10) default) (.list (.cons put .nil) default) (.list .nil default))

def tickM : MachineV T dataT .int := { dueM with name := "tick", entry := .closed tickRequestE }

def tickSvc (cascadeLimit : Nat) : ServiceV T := { cascSvc cascadeLimit with name := "tk", machines := [tickM], reactions := [] }

def tickSites (cascadeLimit : Nat) : List (AnySite T) := reachSites (tickSvc cascadeLimit)

def tickClockTermsOf (cascadeLimit : Nat) (slots : Nat) : Except String Script := do
  let w := stateWidth (tickSvc cascadeLimit)
  boundScript (svcLayout (← lfOf (tickSvc cascadeLimit)) slots) (tickSites cascadeLimit) (tickSvc cascadeLimit) fun _ _ =>
    pure (.timer ⟨0, Nat.zero_lt_succ _⟩ w)

