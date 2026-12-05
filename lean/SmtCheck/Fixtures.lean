import Tazuna.Smt.Step
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.Bounds
import Tazuna.Smt.Solver
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Commute
import Tazuna.Semantics.CommuteOrders
import Tazuna.Smt.Unroll
import Tazuna.Semantics.StepExamples
import Tazuna.Cli.Prove
import Tazuna.Cli.Search

/-! The services and step scripts that the sizes rows measure and the checks ask about, written as the values
a loaded program holds. They were the fixtures of per-step cases that compared a model's outcome terms with `step`;
those cases restated `step_encode` and are gone. -/

open Tazuna Tazuna.Ir Tazuna.Smt

abbrev E (t : Ty) := Expr [] [] t

/-- The records `apply` sees. -/
def recsE {Γ : List Ty} {r : Ty} (x : Expr [] Γ (Ty.applyContext r)) : Expr [] Γ r := .field (ft := r) "records" 0 (by simp) x

/-! The query service `s`: records a table of Int to Int, and the query `get` takes a
key from the caller "alice", accepts a positive key, and answers `table.get(ctx.records, key)`. -/

/-- The listed origins `[Outside("alice"), Own]` as a spec writes them. -/
def aliceOwnE {G Γ : List Ty} : Expr G Γ (.list (Ty.origin .str)) :=
  .list (.cons (.ctor (i := 12) (args := [.str]) ⟨0, by decide⟩ (.cons (.str (str! "alice")) .nil))
    (.cons (.ctor (i := 12) (args := [.str]) ⟨1, by decide⟩ .nil) .nil))

/-- The layout `prove` builds for the service (`Layout.ofService`), with `slots` for every bag and table, and with the
types and literals of program code the case writes as terms rather than as the service's functions. -/
def svcLayout (v : ServiceV) (slots : Nat) (tys : List Ty := []) (lits : List (Ty × Nat) := []) : Layout :=
  let b : BoundsV v.records := ⟨slots, [], 1⟩
  let K := Layout.kindsOf v
  Layout.addTys (stepSlots v b (reachLits v ++ lits) (reachCaps v)) K ((stepTys v ++ reachTys v b ++ tys ++ useTys v K).filter Ty.sortable)

/-- The type of every node of a site's source. -/
def siteTys {Γ : List Ty} {t : Ty} (s : DataSite Γ t) : List Ty := Γ ++ Tazuna.Smt.ExprAt.tys s.body

def recordsT : Ty := .table .int .int
def qctxT : Ty := Ty.queryContext recordsT .str .int

/-- A refusal as the fixtures' error. -/
def enc {α : Type} (x : Except EncodeGap α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"

/-- That a fixture's state and wire types are coded by terms, which `Checked.termTys` gives a checked service. -/
def termTysOf (v : ServiceV) : Except String (PLift (TermTys v)) :=
  if h : v.records.termCoded = true ∧ v.event.termCoded = true ∧ v.caller.termCoded = true ∧
      (∀ m ∈ v.machines, m.key.termCoded = true) ∧ (∀ x ∈ v.commands, x.input.termCoded = true) ∧
      (∀ q ∈ v.queries, q.input.termCoded = true ∧ q.output.termCoded = true) ∧
      (∀ s ∈ v.subscriptions, s.event.termCoded = true) ∧
      (∀ sh ∈ shapes v, sh.input.termCoded = true ∧ sh.output.termCoded = true) then
    .ok ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  else .error s!"{v.name}: a state or wire type is not coded by terms"

/-- The evidence that a fixture's layout codes the service's state, as the question builders need: tested, since a
fixture's layout is not a checked service's own. -/
def codedOf (L : Layout) (v : ServiceV) : Except String (PLift (StateCoded L v)) :=
  if h : StateCoded L v then .ok ⟨h⟩ else .error s!"{v.name}: the layout does not code the state"

/-- The bound question `prove` asks for the input kind, the script a whole step's sizes row measures. -/
def boundScript (L : Layout) (P : List AnySite) (v : ServiceV)
    (inp : (slots : Nat) → Except String (SymInput L v (shapes v) slots)) : Except String Script := do
  let senv ← enc (ServiceEnv.of L v (← termTysOf v).down (shapes v))
  let ⟨coded⟩ ← codedOf L v
  pure (← enc (stepAsk L prelude P v senv coded (← inp senv.nT))).bound.script

/-- A script over the state at `v0..` and variables of the types `inputs` after it, their sorts read from the layout
as `stepAsk` reads them, asserting the state well formed with its pending ids below the next id: what a sizes row
of one encoder adds its assertions to. -/
def overState (L : Layout) (v : ServiceV) (inputs : List Ty) (asserts : List (Term .bool)) : Except String Script := do
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  let some wf := S.wf L | throw "no well-formedness"
  let below ← enc (pendingBelowT L (shapes v) S.pending S.nextId)
  let some vars := (stateTys v (shapes v) ++ inputs).mapM L.sort? | throw "no sort"
  let some dts := L.datatypes? | throw "no datatypes"
  pure { datatypes := dts, vars, asserts := wf :: below :: asserts }

/-- The answer at the `k`-th pending shape and the `j`-th pending slot, its value the variable `valueVar`. -/
def answerAt {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (k j : Nat) (to : Term .int) (valueVar : Nat) (slots : Nat) :
    Except String (SymInput L v shs slots) :=
  if hk : k < shs.length then
    if hj : j < slots then pure (.answer ⟨k, hk⟩ ⟨j, hj⟩ to (.var valueVar)) else throw s!"no pending slot {j}"
  else throw s!"no pending shape {k}"

def acceptsE : E (.fn [.int] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "positive")) (.cons (.bin .gt (.var .here) (.int 0)) .nil))) .nil))

def resolveE : E (.fn [qctxT] (Ty.result .int Ty.nil)) :=
  .lam (.call (.prim .tableGet [.int, .int] rfl)
    (.cons (.field (ft := recordsT) "records" 0 (by simp) (.var .here))
      (.cons (.field (ft := .int) "input" 2 (by simp) (.var .here)) .nil)))

def getQ : QueryV recordsT .str :=
  { name := "get", input := .int, output := Ty.result .int Ty.nil, callers := [Step.outside (c := .str) (str! "alice"), Step.own],
    accepts := .closed acceptsE, resolve := .closed resolveE }

def querySvc : ServiceV :=
  { name := "s", records := recordsT, event := .int, caller := .str, initial := Builtin.tableEmpty,
    apply := .closed (.lam (recsE (.var .here))), subscriptions := [], declarations := [.query getQ],
    machines := [], reactions := [], invariants := .closed (.lam (.list .nil)), responses := [], cascade := 0,
    scenarios := [], declared := [] }

/-! The event service `e`: the subscription's value is a key and a value, the records insert it, and the invariant
`small` holds while the table has fewer than three keys. -/

def evT : Ty := .tuple [.int, .int]

def wrapE : E (.fn [evT] evT) := .lam (.var .here)

def applyE : E (.fn [Ty.applyContext recordsT, evT] recordsT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl)
    (.cons (recsE (.var .here)) (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩)
      (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨1, by decide⟩) .nil))))

def invariantsE : E (.fn [recordsT] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "small"))
    (.cons (.bin .lt (.call (.prim .tableSize [.int, .int] rfl) (.cons (.var .here) .nil)) (.int 3)) .nil))) .nil))

def eventSvc : ServiceV :=
  { name := "e", records := recordsT, event := evT, caller := .str, initial := Builtin.tableEmpty,
    apply := .closed applyE,
    subscriptions := [⟨⟨"set", evT, .closed wrapE⟩, some "x"⟩], declarations := [],
    machines := [], reactions := [],
    invariants := .closed invariantsE, responses := [], cascade := 0,
    scenarios := [], declared := [] }

def eventI : Fin eventSvc.subscriptions.length := ⟨0, by decide⟩

/-! The service `em`: `e` with a machine `calm` whose instances are the records' keys; an instance in state 0 enters
1 on any event, and its invariant `calm` holds below state 1. -/

def evContextT : Ty := Ty.machineContext recordsT .int .int

def evOnE : Expr [] [] (.fn [evContextT, evT] (Ty.next .int)) :=
  let st : Expr [] [evContextT, evT] .int := .field (ft := .int) "state" 2 (by simp) (.var .here)
  .lam (.case (.bin (.eq rfl) st (.int 0))
    (.cons (.bool true) (.ctor (vs := [[], [.int]]) ⟨1, by decide⟩ (.cons (.int 1) .nil))
      (.cons (.bool false) (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil) .nil)) ⟨4, rfl⟩)

def evInvE : Expr [] [] (.fn [evContextT] Ty.rules) :=
  let st : Expr [] [evContextT] .int := .field (ft := .int) "state" 2 (by simp) (.var .here)
  .lam (.list (.cons (.tuple (.cons (.str (str! "calm")) (.cons (.bin .lt st (.int 1)) .nil))) .nil))

def evM : MachineV recordsT evT :=
  { name := "calm", key := .int, state := .int,
    instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl) (.cons (.var .here) .nil))),
    initial := (0 : Int), on := .closed evOnE,
    timers := some ⟨.closed (.lam (.ctor (vs := [[Ty.timer .int], []]) ⟨1, by decide⟩ .nil)), .lateByAtMost 0⟩,
    effect := .closed (.lam (.list .nil)),
    invariants := .closed evInvE }

def evMSvc : ServiceV := { eventSvc with name := "em", machines := [evM] }

def evMI : Fin evMSvc.subscriptions.length := ⟨0, by decide⟩

/-! A command's context, a case on a Bool, the query service with `apply` inserting the event, and the machine
`door`, one instance per key of the records. -/

def cctxT : Ty := Ty.commandContext recordsT .str .int

def inputOf : Expr [] [cctxT] .int := .field (ft := .int) "input" 2 (by simp) (.var .here)

def boolCase {Γ : List Ty} {r : Ty} (c : Expr [] Γ Ty.bool) (yes no : Expr [] Γ r) : Expr [] Γ r :=
  .case c (.cons (.bool true) yes
    (.cons (.bool false) no .nil)) ⟨10, rfl⟩

def insertE : E (.fn [Ty.applyContext recordsT, .int] recordsT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl)
    (.cons (recsE (.var .here)) (.cons (.var (.there .here)) (.cons (.var (.there .here)) .nil))))

def insertSvc : ServiceV := { querySvc with apply := .closed insertE, invariants := .closed invariantsE }

def doorM : MachineV recordsT .int :=
  { name := "door", key := .int, state := .int, instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl)
      (.cons (.var .here) .nil))), initial := (0 : Int), on := .closed (.lam (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil)),
    timers := some ⟨.closed (.lam (.ctor (vs := [[Ty.timer .int], []]) ⟨1, by decide⟩ .nil)), .lateByAtMost 0⟩, effect := .closed (.lam (.list .nil)),
    invariants := .closed (.lam (.list .nil)) }

def effArgs : List Ty := [.int, .int, Ty.nil, Ty.nil]
def answerTyE : Ty := .fn [Ty.result Ty.nil Ty.nil] (.list .int)

abbrev instT : Ty := .point .ms

def addMs {Γ : List Ty} (x : Expr [] Γ instT) (n : Expr [] Γ .int) : Expr [] Γ instT :=
  .call (.prim .instantAdd [] rfl) (.cons x (.cons (.call (.prim .durationMilliseconds [] rfl) (.cons n .nil)) .nil))

/-! Machine invariants over the instance table: `fn(ctx) { [#(case ctx.key == 1 { True -> "one" False -> "other" },
ctx.state < 5)] }`. -/

def invContextT : Ty := Ty.machineContext recordsT .int .int

def invM : MachineV recordsT .int :=
  let ctx : Expr [] [invContextT] invContextT := .var .here
  let key : Expr [] [invContextT] .int := .field (ft := .int) "key" 1 (by simp) ctx
  let st : Expr [] [invContextT] .int := .field (ft := .int) "state" 2 (by simp) ctx
  let one : Expr [] [invContextT] .bool := .bin (.eq rfl) key (.int 1)
  let small : Expr [] [invContextT] .bool := .bin .lt st (.int 5)
  { doorM with name := "inv", invariants := .closed (.lam (.list
      (.cons (.tuple (.cons (.str (str! "one")) (.cons (.bin .or (.not one) small) .nil)))
        (.cons (.tuple (.cons (.str (str! "other")) (.cons (.bin .or one small) .nil))) .nil)))) }

/-! A machine whose instances are the records' keys and whose `on` enters 1 from state 0. -/

def reactM : MachineV recordsT .int :=
  let st : Expr [] [invContextT, .int] .int := .field (ft := .int) "state" 2 (by simp) (.var .here)
  { invM with
    name := "react"
    on := .closed (.lam (.case (.bin (.eq rfl) st (.int 0))
      (.cons (.bool true) (.ctor (vs := [[], [.int]]) ⟨1, by decide⟩ (.cons (.int 1) .nil))
        (.cons (.bool false) (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil) .nil)) ⟨4, rfl⟩)) }

/-! Machines that start effects: `start` requests `send` with its key plus 1 on entering any state, `due` sets a
timer 1000 ms after each state it enters and fires at most 20 ms late. -/

def startEffectOf (st : Ty) : Expr [] [] (.fn [Ty.machineContext recordsT .int st] (.list (.dsl .effect [.int]))) :=
  let ctx : Expr [] [Ty.machineContext recordsT .int st] (Ty.machineContext recordsT .int st) := .var .here
  let key : Expr [] [Ty.machineContext recordsT .int st] .int := .field (ft := .int) "key" 1 (by simp) ctx
  let handle : Expr [] [Ty.machineContext recordsT .int st] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl) (.cons (.str (str! "send")) .nil)
  let body : Expr [] [.int] answerTyE := .lam (.list (.cons (.var (.there .here)) .nil))
  let clo : Expr [] [Ty.machineContext recordsT .int st] (.dsl .closure [answerTyE]) :=
    .close ⟨⟨"m.f3", 7⟩, ""⟩ (.cons key .nil) rfl rfl rfl body
  let req : Expr [] [Ty.machineContext recordsT .int st] (.dsl .effect [.int]) :=
    .call (.prim .requestCommand effArgs rfl) (.cons handle (.cons (.bin .add key (.int 1)) (.cons clo .nil)))
  .lam (.list (.cons req .nil))

def startEffectE : Expr [] [] (.fn [invContextT] (.list (.dsl .effect [.int]))) := startEffectOf .int

def startM : MachineV recordsT .int := { reactM with name := "start", effect := .closed startEffectE }

/-- The state of `due`: the instant its timer is due, none before it has one, since no spec can write an instant. -/
abbrev dueT : Ty := Ty.option instT

/-- A machine whose state holds the instant its timer is due: the timer enters the state 1000 ms later, so a clock
line fires each instance at most once. Its keys are the records' keys, and entering a state requests `send` as `start`
does. -/
def dueTimerE : Expr [] [] (.fn [Ty.timerContext recordsT .int dueT] (Ty.option (Ty.timer dueT))) :=
  let st : Expr [] [Ty.timerContext recordsT .int dueT] dueT := .field (ft := dueT) "state" 2 (by simp) (.var .here)
  let some' : Expr [] [instT, Ty.timerContext recordsT .int dueT] (Ty.option (Ty.timer dueT)) :=
    .ctor (vs := [[Ty.timer dueT], []]) ⟨0, by decide⟩
      (.cons (.ctor (vs := [[instT, dueT]]) ⟨0, by decide⟩ (.cons (.var .here)
        (.cons (.ctor (vs := [[instT], []]) ⟨0, by decide⟩ (.cons (addMs (.var .here) (.int 1000)) .nil)) .nil))) .nil)
  .lam (.case st (.cons (.ctor (vs := [[instT], []]) ⟨0, by decide⟩ (.cons .bind .nil)) some'
    (.cons (.ctor (vs := [[instT], []]) ⟨1, by decide⟩ .nil) (.ctor (vs := [[Ty.timer dueT], []]) ⟨1, by decide⟩ .nil)
      .nil)) ⟨4, rfl⟩)

def dueM : MachineV recordsT .int :=
  { name := "due", key := .int, state := dueT, instances := reactM.instances, initial := .inr (.inl ()),
    on := .closed (.lam (.ctor (vs := [[], [dueT]]) ⟨0, by decide⟩ .nil)), timers := some ⟨.closed dueTimerE, .lateByAtMost 20⟩,
    effect := .closed (startEffectOf dueT), invariants := .closed (.lam (.list .nil)) }

/-! The service `w`: it inserts each event's value into its records, keeps the machine `start`, and lists the
external `mail`'s command `send`. -/

def wrapIntE : E (.fn [.int] .int) := .lam (.var .here)

def writeSvcOf (m : MachineV recordsT .int) : ServiceV :=
  { insertSvc with name := "w", declarations := [], subscriptions := [⟨⟨"set", .int, .closed wrapIntE⟩, some "x"⟩],
                   machines := [m], declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil)] }

def writeSvc : ServiceV := writeSvcOf startM

def writeSites : List AnySite := Tazuna.Ir.ExprAt.sites .nil startEffectE

def writeShapesOf (m : MachineV recordsT .int) : List (PendingShape (writeSvcOf m).event) := shapes (writeSvcOf m)

def writeShapes : List (PendingShape writeSvc.event) := writeShapesOf startM

def writeScript (slots : Nat) : Except String Script :=
  boundScript (svcLayout writeSvc slots) writeSites writeSvc fun _ => pure (.event ⟨0, by decide⟩ (.var (stateWidth writeSvc)))

/-! A clock line that names a timer, on `w` with the machine `due`. -/

def clockFireSvc : ServiceV := { writeSvcOf dueM with name := "k", cascade := 2 }

def dueSites : List AnySite := Tazuna.Ir.ExprAt.sites .nil (startEffectOf dueT)

def clockShapes : List (PendingShape clockFireSvc.event) := shapes clockFireSvc

def clockFireScript (slots : Nat) : Except String Script :=
  let w := stateWidth clockFireSvc
  boundScript (svcLayout (writeSvcOf dueM) slots) dueSites clockFireSvc fun _ => pure (.clock (.var w) (some ⟨⟨0, by decide⟩, .var (w + 1)⟩))

/-! A list of events in one step on `w`. -/

/-- The service `w`'s layout, in a program that also writes a list literal of `slots` Ints, as a `decide` returning
that many events would: the list's slots are its longest literal. -/
def eventsLayout (slots : Nat) : Layout := svcLayout writeSvc slots [] [(.list .int, slots)]

def eventsScript (slots : Nat) : Except String Script := do
  let L := eventsLayout slots
  let S := SymState.vars (L := L) (shs := writeShapes) 0
  let (apply, ca) ← enc (writeSvc.apply.code L)
  let (_, nl, dlt) ← enc (collD L (.list .int) [.int])
  let senv ← enc (ServiceEnv.of L writeSvc (← termTysOf writeSvc).down writeShapes)
  let events : Term (L.sort (.list writeSvc.event)) := .var (stateWidth writeSvc)
  let (o, c) ← enc (encodeEvents L prelude writeSvc writeShapes senv apply S.now (slotsOf (L.dtOf (.list writeSvc.event)) dlt nl [L.sort writeSvc.event] events)
    S.records S.machines S.nextId (.int 0))
  let (_, cp) ← enc (encodePending L writeShapes S.pending o.news)
  let some wfl := atomsT L .wf (.list .int) (.var (stateWidth writeSvc)) | throw "no list well-formedness"
  overState L writeSvc [.list .int] [wfl, ca, c, cp]

/-! The command `twice` on `w`, whose `decide` accepts any positive input with the events [input, input]. -/

def twiceDecideE : E (.fn [cctxT] (Ty.result (.list .int) .str)) :=
  .lam (.ctor (vs := [[.list .int], [.str]]) ⟨0, by decide⟩ (.cons (.list (.cons inputOf (.cons inputOf .nil))) .nil))

def twiceC : CommandV recordsT .int .str :=
  { name := "twice", input := .int, rejection := .str, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed acceptsE,
    decide := .closed twiceDecideE, ensures := .closed (.lam (.list .nil)) }

def twiceSvc : ServiceV := { writeSvc with name := "t", declarations := [.command twiceC] }

def twiceShapes : List (PendingShape twiceSvc.event) := shapes twiceSvc

def twiceScriptOf (slots : Nat) : Except String Script :=
  let w := stateWidth twiceSvc
  boundScript (svcLayout twiceSvc slots) writeSites twiceSvc fun _ => pure (.command ⟨0, by decide⟩ (.var w) (.var (w + 1)))

/-! An answer on `w` to the request in pending slot 0, with wire id 2. -/

def answerMScriptOf (slots : Nat) : Except String Script :=
  boundScript (svcLayout writeSvc slots) writeSites writeSvc (answerAt 0 0 (.int 2) (stateWidth writeSvc))

/-! The handle of the own command `put`. -/

def putHandleE {Γ : List Ty} : Expr [] Γ (.dsl .command [recordsT, .int, .str, .int, .str]) :=
  .call (.prim .command [recordsT, .int, .str, .int, .str] rfl)
    (.cons (.str (str! "put")) (.cons aliceOwnE
      (.cons (.close ⟨⟨"m.f20", 1⟩, ""⟩ .nil rfl rfl rfl acceptsE)
        (.cons (.close ⟨⟨"m.f20", 2⟩, ""⟩ .nil rfl rfl rfl twiceDecideE)
          (.cons (.close ⟨⟨"m.f20", 3⟩, ""⟩ .nil rfl rfl rfl (.lam (.list .nil) : E (.fn [cctxT, recordsT] Ty.rules))) .nil)))))

/-! An own command's internal step: `twice` runs as an own effect whose `on_answer` captured 5 and returns [5] on
any answer. -/

def answerFiveE : Expr [] [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list (.cons (.var (.there .here)) .nil))

def answerFive : DataSite [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨⟨⟨"m.f22", 1⟩, ""⟩, [], .nil, rfl, rfl, answerFiveE⟩, rfl⟩

def internalScriptOf (slots : Nat) : Except String Script := do
  let L := svcLayout twiceSvc slots (siteTys answerFive)
  let S := SymState.vars (L := L) (shs := twiceShapes) 0
  let (cc, cx) ← enc (CommandCode.of L twiceC)
  let (apply, ca) ← enc (twiceSvc.apply.code L)
  let some ks := callerTerms L rfl twiceC.callers | throw "no caller terms"
  let senv ← enc (ServiceEnv.of L twiceSvc (← termTysOf twiceSvc).down twiceShapes)
  let five := Code.ofSorted (L := L) .int (.int 5)
  let N ← enc (Found.of L Ty.nil)
  let R ← enc (Found.of L (Ty.result Ty.nil twiceC.rejection))
  let (_, cond) ← enc (encodeOwnCommand L prelude twiceSvc twiceShapes senv twiceC
    (List.mem_filterMap.2 ⟨.command twiceC, List.mem_singleton_self _, rfl⟩) cc N R answerFive (five, ()) apply
    ks S.records S.now S.fresh S.nextId (.int 0) (ownOriginT L senv.origin) (.var (stateWidth twiceSvc)) S.machines)
  overState L twiceSvc [.int] [cx, ca, cond]

/-! The own query `next`, which answers its input plus one, and an `on_answer` that returns the answer as the one
event. -/

def nextResolveE : E (.fn [qctxT] .int) :=
  .lam (.bin .add (.field (ft := .int) "input" 2 (by simp) (.var .here)) (.int 1))

def nextQ : QueryV recordsT .str :=
  { name := "next", input := .int, output := .int, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed acceptsE,
    resolve := .closed nextResolveE }

def answerIsEventE : Expr [] [] (.fn [.int] (.list .int)) := .lam (.list (.cons (.var .here) .nil))

def answerIsEvent : DataSite [] (.fn [.int] (.list .int)) := ⟨⟨⟨⟨"m.f23", 1⟩, ""⟩, [], .nil, rfl, rfl, answerIsEventE⟩, rfl⟩

/-! An own effect's internal step: the service lists `twice` and `next`, and the layout has two own kinds, `twice`
and `next`. -/

def dispSvc : ServiceV := { twiceSvc with name := "o", declarations := [.command twiceC, .query nextQ] }

def dispShapes : List (PendingShape dispSvc.event) := shapes dispSvc

def dispSites : List AnySite := writeSites ++ [answerFive.any, answerIsEvent.any]

def twiceKey : OwnKey := .command .int "twice" .str .int .str ⟨answerFive.site, [.int]⟩
def nextKey : OwnKey := .query .int "next" .str .int .int ⟨answerIsEvent.site, []⟩
/-- The service `o`'s layout, in a program that writes the `on_answer` sites the effects name, with the own kinds
`twice` and `next` added by hand: the effects are terms of the case, not of a function the service keeps, so
the builder makes none of them. -/
def dispLayoutOf (slots : Nat) : Layout :=
  let L := svcLayout dispSvc slots (siteTys answerFive ++ siteTys answerIsEvent ++
    [Ty.nil, Ty.result Ty.nil .str, .tuple [.int], .tuple []])
  Layout.addTys (fun _ => slots) { L with owns := L.owns ++ [twiceKey, nextKey] } []

def dispScriptOf (slots : Nat) (effect : (L : Layout) → Except EncodeGap (Term (L.sort (.dsl .effect [dispSvc.event])))) : Except String Script := do
  let L := dispLayoutOf slots
  let S := SymState.vars (L := L) (shs := dispShapes) 0
  let (apply, ca) ← enc (dispSvc.apply.code L)
  let senv ← enc (ServiceEnv.of L dispSvc (← termTysOf dispSvc).down dispShapes)
  let eff : Term (L.sort (.dsl .effect [dispSvc.event])) := .var (stateWidth dispSvc)
  let ⟨_, cond⟩ ← enc (encodeOwnStep L prelude dispSites none dispSvc dispShapes senv apply S.records S.now
    S.fresh S.nextId (.int 0) eff S.machines)
  let codes := allT (← enc ((L.ownsOf dispSvc.event).mapM (ownCodesT L dispSites dispSvc)))
  overState L dispSvc [.dsl .effect [.int]] [ca, codes, cond, .eq eff (← enc (effect L))]

/-! The cascade: the own queue holds alice's `twice 3` (5 captured) and her `next 3`, at places 0 and 1. -/

def cascadeTermsOf (slots fuel : Nat) (effects : List ((L : Layout) → Except EncodeGap (Term (L.sort (.dsl .effect [dispSvc.event]))))) : Except String Script := do
  let L := dispLayoutOf slots
  let S := SymState.vars (L := L) (shs := dispShapes) 0
  let (apply, ca) ← enc (dispSvc.apply.code L)
  let senv ← enc (ServiceEnv.of L dispSvc (← termTysOf dispSvc).down dispShapes)
  let effs : List (Term (L.sort (.dsl .effect [dispSvc.event]))) := ← effects.mapM fun f => enc (f L)
  let e :: _ := effs | throw "no effect"
  let queue : List (OwnSlot L dispSvc.event) := effs.zipIdx.map fun (e, j) => ⟨.bool true, .int j, e⟩
  let t : StepTerms L dispSvc (shapes dispSvc) := ⟨.bool false, ⟨S.records, S.machines, S.nextId, [], [], .int effs.length, []⟩, S.fresh⟩
  let ⟨_, cond⟩ ← enc (encodeSettle L prelude dispSites none dispSvc dispShapes senv apply e S.now
    fuel 0 queue t)
  let codes := allT (← enc ((L.ownsOf dispSvc.event).mapM (ownCodesT L dispSites dispSvc)))
  overState L dispSvc [] [ca, codes, cond]

/-! The service `c`: `w` with the command `put` (`twice` renamed) and the reaction `once`, which queues alice's
`put (ev + 10)`, answered with no events, for an event below 5. -/

def onceBodyE : Expr [] [] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list .nil)

def onceSite : DataSite [] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨⟨⟨"m.f24", 1⟩, ""⟩, [], .nil, rfl, rfl, onceBodyE⟩, rfl⟩

def oncePutE : Expr [] [Ty.reactionContext recordsT, .int] (.dsl .effect [.int]) :=
  let ev : Expr [] [Ty.reactionContext recordsT, .int] .int := .var (.there .here)
  let clo : Expr [] [Ty.reactionContext recordsT, .int] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨⟨"m.f24", 1⟩, ""⟩ .nil rfl rfl rfl onceBodyE
  .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
    (.cons putHandleE (.cons (.bin .add ev (.int 10)) (.cons clo .nil)))

def onceE : Expr [] [] (.fn [Ty.reactionContext recordsT, .int] (.list (.dsl .effect [.int]))) :=
  .lam (boolCase (.bin .lt (.var (.there .here)) (.int 5)) (.list (.cons oncePutE .nil)) (.list .nil))

def cascSvc (cascade : Int) : ServiceV :=
  { writeSvc with name := "c", declarations := [.command { twiceC with name := "put" }], reactions := [⟨"once", .closed onceE⟩],
                  cascade := cascade }

def cascShapes (cascade : Int) : List (PendingShape (cascSvc cascade).event) := shapes (cascSvc cascade)

def cascSites : List AnySite := writeSites ++ [onceSite.any]

def onceKey : OwnKey := .command .int "put" .str .int .str ⟨⟨⟨"m.f24", 1⟩, ""⟩, []⟩

def cascEventTermsOf (cascade : Int) (slots : Nat) : Except String Script :=
  let v := cascSvc cascade
  boundScript (svcLayout (cascSvc cascade) slots) cascSites v fun _ =>
    pure (.event ⟨0, by simp [v, cascSvc, writeSvc, writeSvcOf]⟩ (.var (stateWidth v)))

/-! The machine `tick`: `due` whose effect, for a key below 10, is alice's `put (key + 10)` answered with no events,
in the service `c` without its reaction. -/

def tickContextT : Ty := Ty.machineContext recordsT .int dueT

def tickEffectE : Expr [] [] (.fn [tickContextT] (.list (.dsl .effect [.int]))) :=
  let ctx : Expr [] [tickContextT] tickContextT := .var .here
  let key : Expr [] [tickContextT] .int := .field (ft := .int) "key" 1 (by simp) ctx
  let clo : Expr [] [tickContextT] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨⟨"m.f24", 1⟩, ""⟩ .nil rfl rfl rfl onceBodyE
  let put : Expr [] [tickContextT] (.dsl .effect [.int]) :=
    .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
      (.cons putHandleE (.cons (.bin .add key (.int 10)) (.cons clo .nil)))
  .lam (boolCase (.bin .lt key (.int 10)) (.list (.cons put .nil)) (.list .nil))

def tickM : MachineV recordsT .int := { dueM with name := "tick", effect := .closed tickEffectE }

def tickSvc (cascade : Int) : ServiceV := { cascSvc cascade with name := "tk", machines := [tickM], reactions := [] }

/-- The service `tk`'s sites: those of its functions, as its program has. -/
def tickSites (cascade : Int) : List AnySite := reachSites (tickSvc cascade)

def tickShapes (cascade : Int) : List (PendingShape (tickSvc cascade).event) := shapes (tickSvc cascade)

def tickClockTermsOf (cascade : Int) (slots : Nat) : Except String Script :=
  let w := stateWidth (tickSvc cascade)
  boundScript (svcLayout (tickSvc cascade) slots) (tickSites cascade) (tickSvc cascade) fun _ =>
    pure (.clock (.var w) (some ⟨⟨0, Nat.zero_lt_succ _⟩, .var (w + 1)⟩))

/-! The commute service `p` keeps rows of `#(key, value)`, and alice's own commands are `ins k`, which inserts
`#(k, k)`, `set k`, which writes `#(0, k)`, and `cap k`, which inserts `#(k, k)` and ensures at most one row. -/

def commuteOnAnswer : DataSite [] (.fn [Ty.result Ty.nil .str] (.list evT)) := ⟨⟨⟨⟨"m.f31", 1⟩, ""⟩, [], .nil, rfl, rfl, .lam (.list .nil)⟩, rfl⟩

/-- `Ok([#(key, input)])`, the key from the input. -/
def rowDecideE (key : Expr [] [cctxT] .int) : E (.fn [cctxT] (Ty.result (.list evT) .str)) :=
  .lam (.ctor (vs := [[.list evT], [.str]]) ⟨0, by decide⟩
    (.cons (.list (.cons (.tuple (.cons key (.cons inputOf .nil))) .nil)) .nil))

def atMostOneE : E (.fn [cctxT, recordsT] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "one"))
    (.cons (.bin .le (.call (.prim .tableSize [.int, .int] rfl) (.cons (.var (.there .here)) .nil)) (.int 1)) .nil))) .nil))

def rowC (name : String) (key : Expr [] [cctxT] .int) (ens : E (.fn [cctxT, recordsT] Ty.rules)) :
    CommandV recordsT evT .str :=
  { name := name, input := .int, rejection := .str, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed (.lam (.list .nil)),
    decide := .closed (rowDecideE key), ensures := .closed ens }

def noRulesE : E (.fn [recordsT] Ty.rules) := .lam (.list .nil)

def noEnsuresE : E (.fn [cctxT, recordsT] Ty.rules) := .lam (.list .nil)

def commuteCommands : List (CommandV recordsT evT .str) :=
  [rowC "ins" inputOf noEnsuresE, rowC "set" (.int 0) noEnsuresE, rowC "cap" inputOf atMostOneE]

def commuteSvc : ServiceV :=
  { eventSvc with name := "p", subscriptions := [], invariants := .closed noRulesE,
                  declarations := commuteCommands.map DeclaredV.command }

def commuteKey (name : String) : OwnKey := .command evT name .str .int .str ⟨commuteOnAnswer.site, []⟩

def commuteSites : List AnySite := reachSites commuteSvc ++ [commuteOnAnswer.any]

/-- A service's layout with alice's three own kinds added by hand: no function of the service queues them. -/
def commuteLayoutFor (v : ServiceV) (slots : Nat) : Layout :=
  let L := svcLayout v slots (siteTys commuteOnAnswer ++ [Ty.nil, Ty.result Ty.nil .str, .tuple []])
  Layout.addTys (fun _ => slots) { effects := L.effects, owns := L.owns ++ ["ins", "set", "cap"].map commuteKey }
    (L.types.map (·.1))

def commuteLayoutOf (slots : Nat) : Layout := commuteLayoutFor commuteSvc slots

/-- The own kind at the place `k` of a fixture's layout. -/
def ownPlace (L : Layout) (e : Ty) (k : Nat) : Except String (OwnPlace L e) :=
  if h : k < (L.ownsOf e).length then .ok ⟨k, h⟩ else .error s!"no own kind {k}"

/-- The target question of the commute target `k1`, `k2` of the service `p` at `slots`. -/
def commuteTarget (slots k1 k2 : Nat) : Except String Script := do
  let L := commuteLayoutOf slots
  let senv ← (ServiceEnv.of L commuteSvc (← termTysOf commuteSvc).down (shapes commuteSvc)).mapError fun r =>
    s!"no step environment: {repr r}"
  let ⟨coded⟩ ← codedOf L commuteSvc
  let (_, tq) ← (commuteQuestions L prelude commuteSites commuteSvc senv coded (← ownPlace L _ k1) (← ownPlace L _ k2)).mapError
    fun r => s!"no questions: {repr r}"
  pure tq.script

/-! The service `p` with a reaction that sends requests: `echo` asks `mail` to `send` the event's key. -/

def reqContextT : Ty := Ty.reactionContext recordsT

def reqAnswerE : Expr [] [.int] (.fn [Ty.result Ty.nil Ty.nil] (.list evT)) := .lam (.list .nil)

/-- A request to `mail`'s `send` with the input `input`, whose `on_answer` captures the event's key. -/
def reqSendE (input : Expr [] [reqContextT, evT] .int) : Expr [] [reqContextT, evT] (.dsl .effect [evT]) :=
  let key : Expr [] [reqContextT, evT] .int := .index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩
  let handle : Expr [] [reqContextT, evT] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl) (.cons (.str (str! "send")) .nil)
  let clo : Expr [] [reqContextT, evT] (.dsl .closure [.fn [Ty.result Ty.nil Ty.nil] (.list evT)]) :=
    .close ⟨⟨"m.f32", 1⟩, ""⟩ (.cons key .nil) rfl rfl rfl reqAnswerE
  .call (.prim .requestCommand [evT, .int, Ty.nil, Ty.nil] rfl) (.cons handle (.cons input (.cons clo .nil)))

def echoE : Expr [] [] (.fn [reqContextT, evT] (.list (.dsl .effect [evT]))) :=
  .lam (.list (.cons (reqSendE (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩)) .nil))

def reqSvc (name : String) (react : Expr [] [] (.fn [reqContextT, evT] (.list (.dsl .effect [evT])))) : ServiceV :=
  { commuteSvc with name := name, reactions := [⟨name, .closed react⟩],
                    declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil)] }

def reqSites (v : ServiceV) : List AnySite := reachSites v ++ [commuteOnAnswer.any]

/-- The target question of the commute target (`ins`, `ins`) of the service `echo` at `slots`. -/
def reqTarget (slots : Nat) : Except String Script := do
  let v := reqSvc "echo" echoE
  let L := commuteLayoutFor v slots
  let senv ← (ServiceEnv.of L v (← termTysOf v).down (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let k ← ownPlace L v.event 0
  let ⟨coded⟩ ← codedOf L v
  let (_, tq) ← (commuteQuestions L prelude (reqSites v) v senv coded k k).mapError fun r => s!"no questions: {repr r}"
  pure tq.script
