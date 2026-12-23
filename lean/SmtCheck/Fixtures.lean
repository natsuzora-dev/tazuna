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

open Tazuna Tazuna.Ir Tazuna.Smt

/-! The declarations the solver cases name beyond the prelude: a type of two variants, and two records. -/

def shapeName : DeclaredName := .spec ⟨"fixtures.Shape", by decide, by decide, by decide⟩
def pairName : DeclaredName := .spec ⟨"fixtures.Pair", by decide, by decide, by decide⟩
def recName : DeclaredName := .spec ⟨"fixtures.Rec", by decide, by decide, by decide⟩

abbrev shapeAlts : List (Alt Ty) := [⟨"Square", [⟨some "id", .int⟩, ⟨some "label", .str⟩]⟩, ⟨"Circle", [⟨some "id", .int⟩]⟩]
abbrev pairAlts : List (Alt Ty) := [⟨"Pair", [⟨some "n", .int⟩, ⟨some "s", .str⟩]⟩]
abbrev recAlts : List (Alt Ty) := [⟨"Rec", [⟨some "rows", .table .int .str⟩, ⟨some "count", .int⟩]⟩]

def shapeDecl : CheckedDecl TypeTable.empty.has :=
  { name := shapeName, decl := { params := [], variants := shapeAlts },
    fresh := by decide, distinct := by decide, params := by decide, within := by decide }
def pairDecl : CheckedDecl (TypeTable.empty.push shapeDecl).has :=
  { name := pairName, decl := { params := [], variants := pairAlts },
    fresh := by decide, distinct := by decide, params := by decide, within := by decide }
def recDecl : CheckedDecl ((TypeTable.empty.push shapeDecl).push pairDecl).has :=
  { name := recName, decl := { params := [], variants := recAlts },
    fresh := by decide, distinct := by decide, params := by decide, within := by decide }

/-- The fixtures' declaration table. -/
def T : TypeTable := ((TypeTable.empty.push shapeDecl).push pairDecl).push recDecl

theorem altsAt_shape : TypeDecl.altsAt T (.declared shapeName) [] = shapeAlts :=
  (TypeDecl.altsAt_push recDecl (by decide) _).trans
    ((TypeDecl.altsAt_push pairDecl (by decide) _).trans (TypeDecl.altsAt_push_self shapeDecl _))
theorem altsAt_pair : TypeDecl.altsAt T (.declared pairName) [] = pairAlts :=
  (TypeDecl.altsAt_push recDecl (by decide) _).trans (TypeDecl.altsAt_push_self pairDecl _)
theorem altsAt_rec : TypeDecl.altsAt T (.declared recName) [] = recAlts := TypeDecl.altsAt_push_self recDecl _

/-- A constructor of a type whose variants are `alts`: the table is a map, so they are known by proof, not by unfolding. -/
def ctorOf {Γ : List Ty} {n : TypeName} {args : List Ty} {alts : List (Alt Ty)} (h : TypeDecl.altsAt T n args = alts)
    (v : Fin alts.length) (es : Exprs T [] Γ (alts.get v).tys) : Expr T [] Γ (.adt n args) :=
  match alts, h with
  | _, rfl => .ctor v es default

def patOf {Δ : List Ty} {n : TypeName} {args : List Ty} {alts : List (Alt Ty)} (h : TypeDecl.altsAt T n args = alts)
    (v : Fin alts.length) (ps : Pats T (alts.get v).tys Δ) : Pat T (.adt n args) Δ :=
  match alts, h with
  | _, rfl => .ctor v ps

theorem shape_patOf {Δ : List Ty} {n : TypeName} {args : List Ty} {alts : List (Alt Ty)} (h : TypeDecl.altsAt T n args = alts)
    (v : Fin alts.length) (ps : Pats T (alts.get v).tys Δ) : (patOf h v ps).shape = .ctor v ps.shapes := by
  subst h; rfl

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
  if h : allTys (·.within T.has) (·.toSubscriptionDecl) v.toServiceOf = true then
    if hs : ∀ sh ∈ shapes v, (∀ t ∈ sh.fields, t.within T.has = true) ∧
        (responseTy sh.result sh.rejection).within T.has = true then
      if hg : ∀ sh ∈ shapes v, ∀ t ∈ sh.fields, t.paramsBelow 0 = true then
        if hf : T.has .pending = false then .ok (LayoutFacts.build hf (allTys_iff.1 h) hs hg)
        else .error s!"{v.name}: the table already holds the layout's own type"
      else .error s!"{v.name}: a pending shape's field is not ground"
    else .error s!"{v.name}: a pending shape's type is not within the table"
  else .error s!"{v.name}: a service type is not within the table"

def codedOf {T : TypeTable} (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Except String (PLift (StateCoded L lf)) :=
  if h : StateCoded L lf then .ok ⟨h⟩ else .error s!"{v.name}: the layout does not code the state"

/-- The spec of the step fixtures (gleam/dev/corpus/steps.gleam), read from its IR text and checked as the engine
checks a spec: the step encoder takes only services check passed. -/
structure Steps where
  {T : TypeTable}
  {W : NodeRef → Prop}
  c : CheckedSpec T W

def Steps.read (text : String) : Except String Steps :=
  match Tazuna.Cli.checkRoot "corpus/steps" text with
  | .ok parts => .ok ⟨parts.checked⟩
  | .error lines => .error ("\n".intercalate (lines.map fun ⟨k, l⟩ => (k.line l).1.print))

/-- A service of the step fixtures. -/
structure Fixture where
  {T : TypeTable}
  {W : NodeRef → Prop}
  c : CheckedSpec T W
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
    (← a.kind.val.goals.mapM fun (g, x) => do
      pure (some g, ← base tctx, ← base (tctx ++ [x])))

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

def validatesR : List (RuleV T .int) := [{ name := str! "positive", holds := .closed validatesE, ref := default }]

def resolveE : E (.fn [qctxT] (Ty.result .int Ty.nil)) :=
  .lam (.call (.prim .tableGet [.int, .int] rfl default)
    (.cons (.field (ft := dataT) "data" 0 (by simp) (.var .here) default)
      (.cons (.field (ft := .int) "payload" 2 (by simp) (.var .here) default) .nil)))

def getQ : QueryV T dataT .str :=
  { handle := "get", payload := .int, result := Ty.result .int Ty.nil, callers := ⟨[str! "alice"], by simp⟩,
    validates := validatesR, resolve := .closed resolveE, ref := default }

def querySvc : ServiceV T :=
  { name := "s", data := dataT, event := .int, caller := .str, initial := Builtin.tableEmpty,
    apply := .closed (.lam (recsE (.var .here))), subscriptions := [], declarations := [.query getQ],
    machines := [], reactions := [], invariants := [], deadlines := [], cascadeLimit := 0,
    declared := [], ref := default }

def invariantsE : E (.fn [dataT] .bool) :=
  .lam (.bin .lt (.call (.prim .tableSize [.int, .int] rfl default) (.cons (.var .here) .nil)) (.int 3) default)

def invariantsR : List (RuleV T dataT) := [{ name := str! "small", holds := .closed invariantsE, ref := default }]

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
    invariants := [], ref := default }

def reqArgs : List Ty := [.int, .int, Ty.nil, Ty.nil]
def responseTyE : Ty := .fn [Ty.result Ty.nil Ty.nil] (.list .int)

def invContextT : Ty := Ty.machineContext dataT .int .int

def invM : MachineV T dataT .int :=
  let ctx : Expr T [] [invContextT] invContextT := .var .here
  let key : Expr T [] [invContextT] .int := .field (ft := .int) "key" 1 (by simp) ctx default
  let st : Expr T [] [invContextT] .int := .field (ft := .int) "state" 2 (by simp) ctx default
  let one : Expr T [] [invContextT] .bool := .bin (.eq rfl) key (.int 1) default
  let small : Expr T [] [invContextT] .bool := .bin .lt st (.int 5) default
  { doorM with name := "inv", invariants := [{ name := str! "one", holds := .closed (.lam (.bin .or (.not one) small default)), ref := default },
      { name := str! "other", holds := .closed (.lam (.bin .or one small default)), ref := default }] }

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
    .close ⟨⟨⟨"m.f3", []⟩, 7⟩, "", "", default⟩ (.cons key .nil) rfl rfl rfl body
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

def eventsRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) (nl dlt : Nat) {t : TermTable}
    (h0 : senv.tab.Le t) : Build t (fun u => StateIn L f.v u × TmIn u (L.sort (.list f.v.event)) × TmIn u .bool × TmIn u .bool) :=
  (StateIn.vars (L := L) (v := f.v) 0).bind fun h1 S =>
  have hS := S.valid
  (G.var (L.sort (.list f.v.event)) (stateWidth f.v)).bind fun h2 ev =>
  (G.slotsOf (L.dtOf (.list f.v.event)) dlt nl [L.sort f.v.event] ev).bind fun h3 sl =>
  (G.int 0).bind fun h4 q =>
  have l14 := h2.trans (h3.trans h4)
  have hS4 := hS.le l14
  (encodeEvents L senv sl.val (h0.trans (h1.trans l14)) (sl.valid.le h4) (S.now.lift l14)
    (StateIn.running (S.lift l14) q)).bind fun h5 eo =>
  (encodePending L senv.toStepEnv ⟨S.val.pending.id, hS4.pending.le h5⟩
    (slotsBy ⟨eo.1.val.news, eo.1.valid.news⟩)).bind fun h6 pp =>
  .pure (⟨S.val, hS4.le (h5.trans h6)⟩, ev.lift (by le_chain), eo.2.lift h6, pp.2)

def stateScript (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) {t : TermTable} (S : StateIn L f.v t)
    (vars : List SmtSort) (rest : {u : TermTable} → t.Le u → Except String (List (Tm .bool)) × TermTable) :
    Except String AnyScript := do
  let some wf := S.wf L f.lf | throw "no well-formedness"
  let some below := pendingBelowT L (S.pending.lift wf.le) (S.nextId.lift wf.le) | throw "no pending bound"
  match rest (wf.le.trans below.le) with
  | (.error m, _) => throw m
  | (.ok asserts, st) => Script.ofNodes senv.datatypes vars false [] st (wf.val.tm :: below.val.tm :: asserts)

def eventsScript (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "write"
  let L := svcLayout f.lf slots [] [(.list f.v.event, slots)]
  let (_, nl, dlt) ← enc (collD L f.lf.table (.list f.v.event) [f.v.event])
  let senv ← f.senv L
  let some vars := (stateTys f.v ++ [Ty.list f.v.event]).mapM L.sort? | throw "no sort"
  let r := eventsRun f L senv nl dlt (TermTable.le_fork senv.tab)
  let (S, ev, c, cp) := r.val
  stateScript f L senv S vars fun hle =>
    match atomsT L .wf f.lf.table (.list f.v.event) with
    | none => (throw "no list well-formedness", r.tab)
    | some check =>
      let wfl := check hle (.of (ev.lift hle))
      (pure [wfl.val.tm, senv.code.service.apply.fits, c.tm, cp.tm], wfl.tab)

def octxT : Ty := Ty.ownCommandContext dataT .int

def twiceOwnDecideE : E (.fn [octxT] (Ty.result (.list .int) .str)) :=
  let payload : Expr T [] [octxT] .int := .field (ft := .int) "payload" 1 (by simp) (.var .here) default
  .lam (.ctor ⟨0, by decide⟩ (.cons (.list (.cons payload (.cons payload .nil)) default) .nil) default)

def twiceOwnC : OwnCommandV T dataT .int :=
  { handle := "twice", payload := .int, rejection := .str, callers := (), validates := validatesR,
    decide := .closed twiceOwnDecideE, ensures := [], ref := default }

def twiceScriptOf (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "twice"
  boundScript f slots fun _ => f.command 0

def responseMScriptOf (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "write"
  boundScript f slots (responseAt 0 0 (stateWidth f.v) (stateWidth f.v + 1))

def putHandleE {Γ : List Ty} : Expr T [] Γ (.dsl .ownCommand [dataT, .int, .int, .str]) :=
  .call (.prim .ownCommand [dataT, .int, .int, .str] rfl ⟨default, ⟨"m", "put"⟩⟩)
    (.cons (.list (.cons (.call (.prim .rule [.int] rfl default)
        (.cons (.str (str! "positive")) (.cons (.close ⟨⟨⟨"m.f20", []⟩, 1⟩, "", "", default⟩ .nil rfl rfl rfl validatesE) .nil))) .nil) default)
      (.cons (.close ⟨⟨⟨"m.f20", []⟩, 2⟩, "", "", default⟩ .nil rfl rfl rfl twiceOwnDecideE)
        (.cons (.list .nil default) .nil)))

/-- The own key of the layout `L` whose handle is `name`. -/
def Fixture.ownKey (f : Fixture) (L : Layout) (name : String) : Except String { k // k ∈ L.ownsOf f.v.event } :=
  match (L.ownsOf f.v.event).attach.find? (·.1.name.name == name) with
  | some k => pure k
  | none => throw s!"{f.v.name}: the layout has no own request {name}"

/-- The Int 5, `n` times. -/
def fives : (n : Nat) → {t : TermTable} → Build t ArgsIn
  | 0, _ => .pure .nil
  | n + 1, _ => (G.int 5).bind fun _ x => (fives n).bind fun h xs => .pure (.cons (x.lift h) xs)

/-- The request of the own command or query `name` at the payload 3, each value its response captures 5. -/
def Fixture.ownRequest (f : Fixture) (L : Layout) (name : String) :
    Except String ((t : TermTable) → BuildE t (TmIn · (L.sort (.dsl .request [f.v.event])))) := do
  let ⟨key, _⟩ ← f.ownKey L name
  if h : key.event = f.v.event ∧ key.payload = .int ∧ ∀ t ∈ key.response.Γ, t = .int then
    pure fun _ => h.1 ▸ (G.int 3).bind fun _ x => (fives key.response.Γ.length).bind fun h2 ys =>
      ownT f.T key ((x.lift h2).cast (by rw [h.2.1])) ys
  else throw s!"{f.v.name}: {name} is no own request of Int payload whose response captures Ints"

/-- The requests `rs`, in order. -/
def requestsT {s : SmtSort} : (rs : List ((t : TermTable) → BuildE t (TmIn · s))) → {t : TermTable} → BuildE t (TmsIn s)
  | [], _ => .pure (.ok ⟨[], nofun⟩)
  | r :: rs, t => .bindE (r t) fun _ x => .bindE (requestsT rs) fun h xs =>
    .pure (.ok ⟨x.tm :: xs.val, List.forall_mem_cons.2 ⟨x.valid.le h, xs.valid⟩⟩)

/-- The own requests' queue at the places from `j`, each slot occupied. -/
def queueOf {L : Layout} {e : Ty} : (rs : List (Tm (L.sort (.dsl .request [e])))) → (j : Nat) → {t : TermTable} →
    (∀ r ∈ rs, r.Valid t) → Build t (OwnsIn L e)
  | [], _, _, _ => .pure ⟨[], AllIn.nil⟩
  | r :: rs, j, _, hrs =>
    (G.lit true).bind fun h1 fl =>
    (G.int j).bind fun h2 p =>
    (queueOf rs (j + 1) fun r' hr' => (hrs r' (List.mem_cons_of_mem _ hr')).le (h1.trans h2)).bind fun h3 S =>
    have hr : (OwnSlot.slot ⟨fl.tm, p.tm, r⟩).2.Valid _ := by
      exact ⟨p.valid.le h3, (hrs r List.mem_cons_self).le (h1.trans (h2.trans h3)), trivial⟩
    .pure ⟨⟨fl.tm, p.tm, r⟩ :: S.val, AllIn.cons_iff.2 ⟨⟨fl.valid.le (h2.trans h3), hr⟩, S.valid⟩⟩

/-- The cascade rows' nodes, built from a table that keeps the service's and the requests `rs`: the state's
variables, the requests' queue from place 0, the terms before the cascade, and the cascade over `fuel` own steps. -/
def cascadeRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) (fuel : Nat) {t : TermTable}
    (h0 : senv.tab.Le t) (rs : List (Tm (L.sort (.dsl .request [f.v.event])))) (hrs : ∀ r ∈ rs, r.Valid t) :
    Build t (fun u => StateIn L f.v u × Tm .bool) :=
  have : Runnable f.v := f.c.runnable f.hv
  (StateIn.vars (L := L) (v := f.v) 0).bind fun h1 S =>
  have hS := S.valid
  (queueOf rs 0 fun r hr => (hrs r hr).le h1).bind fun h2 Q =>
  (G.lit false).bind fun h3 ff =>
  (G.int rs.length).bind fun h4 n =>
  have l24 := h2.trans (h3.trans h4)
  have hS4 := hS.le l24
  (encodeSettle L senv none fuel 0 (h0.trans (h1.trans l24)) (S.now.lift l24)
    (Q.lift (h3.trans h4))
    ⟨⟨ff.tm, ⟨⟨S.val.data, S.val.machines, S.val.nextId, n.tm⟩, [], [], []⟩, S.val.fresh⟩,
      ff.valid.le h4, (RunningIn.quiet (StateIn.running (S.lift l24) n)).valid, hS4.fresh⟩).bind fun h5 sc =>
  .pure (⟨S.val, hS4.le h5⟩, sc.2.tm)

def ownCommandRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) {x : OwnCommandV f.T f.v.data f.v.event}
    (hx : x ∈ f.v.ownCommands) {cc : CommandCode L x} (hcc : cc.Ok senv.tab) (N : Found L Ty.nil)
    (R : Found L (Ty.result Ty.nil x.rejection))
    {site : StructureFreeSite f.T [.int] (Ty.fn [Ty.result Ty.nil x.rejection] (.list f.v.event))}
    {d : SiteDef f.T L [.int] [Ty.result Ty.nil x.rejection] (.list f.v.event)} (hd : d.Ok senv.tab site)
    {t : TermTable} (h0 : senv.tab.Le t) : Build t (fun u => StateIn L f.v u × Tm .bool) :=
  have : Runnable f.v := f.c.runnable f.hv
  (StateIn.vars (L := L) (v := f.v) 0).bind fun h1 S =>
  have hS := S.valid
  (G.int 5).bind fun h2 five =>
  (G.int 0).bind fun h3 q =>
  (G.var (L.sort x.payload) (stateWidth f.v)).bind fun h4 si =>
  have l24 := h2.trans (h3.trans h4)
  have hS4 := hS.le l24
  (encodeOwnCommand L senv x hx hcc N R hd (h0.trans (h1.trans l24))
    (CodeIn.ofTerm (L := L) (a := .int) rfl (five.lift (h3.trans h4))).single (S.now.lift l24)
    (S.fresh.lift l24) (StateIn.running (S.lift l24) (q.lift h4)) si).bind fun h5 r =>
  .pure (⟨S.val, hS4.le h5⟩, r.2.tm)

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
    stateScript f L senv S vars fun {u} _ => (pure [code.2, senv.code.service.apply.fits, cond], u)
  | _, _ => throw "own: put_own is no own command whose response captures one Int"

/-- The own request row's nodes, built from a table that keeps the service's: the state's variables, the request's
variable, and the request's own step. -/
def dispRun (f : Fixture) (L : Layout) (senv : ServiceEnv L f.c.P f.v f.lf) {t : TermTable} (h0 : senv.tab.Le t) :
    Build t (fun u => StateIn L f.v u × TmIn u (L.sort (.dsl .request [f.v.event])) × Tm .bool) :=
  have : Runnable f.v := f.c.runnable f.hv
  (StateIn.vars (L := L) (v := f.v) 0).bind fun h1 S =>
  have hS := S.valid
  (G.var (L.sort (.dsl .request [f.v.event])) (stateWidth f.v)).bind fun h2 req =>
  (G.int 0).bind fun h3 q =>
  have l13 := h2.trans h3
  have hS3 := hS.le l13
  (encodeOwnStep L senv none (h0.trans (h1.trans l13)) (S.now.lift l13) (S.fresh.lift l13)
    (StateIn.running (S.lift l13) q) (req.lift h3)).bind fun h4 r =>
  .pure (⟨S.val, hS3.le h4⟩, req.lift (h3.trans h4), r.2.tm)

def dispScriptOf (s : Steps) (slots : Nat) (name : String) : Except String AnyScript := do
  let f ← s.service "dispatch"
  let L := svcLayout f.lf slots
  let senv ← f.senv L
  let request ← f.ownRequest L name
  let some vars := (stateTys f.v ++ [Ty.dsl .request [f.v.event]]).mapM L.sort? | throw "no sort"
  let r := dispRun f L senv (TermTable.le_fork senv.tab)
  let (S, req, cond) := r.val
  stateScript f L senv S vars fun hle =>
    let b := (sitesT senv ((TermTable.le_fork senv.tab).trans (r.le.trans hle))).bind fun h1 codes =>
      BuildE.bindE (request _) fun h2 x => .ofG ((G.eq (req.lift (hle.trans (h1.trans h2))) x).bind fun h3 e =>
        .pure (codes.lift (h2.trans h3), e))
    (enc b.val |>.map fun (codes, e) => [senv.code.service.apply.fits, codes.tm, cond, e.tm], b.tab)

def cascadeTermsOf (s : Steps) (slots fuel : Nat) (names : List String) : Except String AnyScript := do
  let f ← s.service "dispatch"
  let L := svcLayout f.lf slots
  let senv ← f.senv L
  let requests ← names.mapM (f.ownRequest L)
  let some vars := (stateTys f.v).mapM L.sort? | throw "no sort"
  let built := requestsT requests (t := senv.tab.fork)
  match built.val with
  | .error m => throw s!"no encoding: {repr m}"
  | .ok rs =>
    let r := cascadeRun f L senv fuel ((TermTable.le_fork senv.tab).trans built.le) rs.val rs.valid
    let (S, cond) := r.val
    stateScript f L senv S vars fun hle =>
      let codes := sitesT senv ((TermTable.le_fork senv.tab).trans (built.le.trans (r.le.trans hle)))
      (pure [senv.code.service.apply.fits, codes.val.tm, cond], codes.tab)

def onceBodyE : Expr T [] [] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list .nil default)

def oncePutE : Expr T [] [Ty.reactionContext dataT, .int] (.dsl .request [.int]) :=
  let ev : Expr T [] [Ty.reactionContext dataT, .int] .int := .var (.there .here)
  let clo : Expr T [] [Ty.reactionContext dataT, .int] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨⟨⟨"m.f24", []⟩, 1⟩, "", "", default⟩ .nil rfl rfl rfl onceBodyE
  .call (.prim .requestCommand [dataT, .int, .int, .str] rfl default)
    (.cons putHandleE (.cons (.bin .add ev (.int 10) default) (.cons clo .nil)))

def onceE : Expr T [] [] (.fn [Ty.reactionContext dataT, .int] (.list (.dsl .request [.int]))) :=
  .lam (boolCase (.bin .lt (.var (.there .here)) (.int 5) default) (.list (.cons oncePutE .nil) default) (.list .nil default))

def cascSvc (cascadeLimit : Nat) : ServiceV T :=
  { writeSvc with name := "c", declarations := [.ownCommand { twiceOwnC with handle := "put" }], reactions := [⟨"once", .closed onceE, default⟩],
                  cascadeLimit := cascadeLimit }

def onceKey : OwnKey := .command .int "put" .int .str ⟨⟨⟨⟨"m.f24", []⟩, 1⟩, "", "", default⟩, []⟩

def cascEventTermsOf (s : Steps) (cascadeLimit : Nat) (slots : Nat) : Except String AnyScript := do
  let f ← s.service s!"cascade{cascadeLimit}"
  boundScript f slots fun _ => f.event 0

def tickClockTerms (s : Steps) (slots : Nat) : Except String AnyScript := do
  let f ← s.service "tick"
  boundScript f slots fun _ => f.timer 0
