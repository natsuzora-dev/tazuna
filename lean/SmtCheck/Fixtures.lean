import Tazuna.Smt.Step
import Tazuna.Smt.Prove
import Tazuna.Semantics.After
import Tazuna.Smt.Bounds
import Tazuna.Smt.Solver
import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Commute
import Tazuna.Smt.CommuteOrders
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
def recsE {Γ : List Ty} {r : Ty} (x : Expr [] Γ (Ty.applyCtx r)) : Expr [] Γ r := .field (ft := r) "records" 0 (by simp) x

/-! The query service `s`: records a table of Int to Int, and the query `get` takes a
key from the caller "alice", accepts a positive key, and answers `table.get(ctx.records, key)`. -/

/-- What the layout builder reads of a kept function's source. -/
def funParts {t : Ty} (f : Fun t) : ProgramParts :=
  ⟨Tazuna.Ir.Expr.sites f.defs f.body, Tazuna.Ir.Expr.handles f.body, Tazuna.Smt.Expr.tys f.body,
    Tazuna.Smt.Expr.lits f.body⟩

def effParts {ps : List Ty} {r : Ty} (f : EffectFun ps r) : ProgramParts :=
  ⟨Tazuna.Ir.Expr.sites f.defs f.body, Tazuna.Ir.Expr.handles f.body, Tazuna.Smt.Expr.tys f.body,
    Tazuna.Smt.Expr.lits f.body⟩

def joinParts (ps : List ProgramParts) : ProgramParts :=
  ⟨ps.flatMap (·.sites), ps.flatMap (·.handles), ps.flatMap (·.tys), ps.flatMap (·.lits)⟩

/-- The sources of every function a service keeps, which stand for its program: a case has no loaded program. -/
def svcParts (v : ServiceV) : ProgramParts :=
  joinParts ([funParts v.apply, funParts v.invariants] ++ v.subscribes.map (funParts ·.wrap) ++
    v.commands.flatMap (fun c => [funParts c.accepts, funParts c.decide, funParts c.ensures]) ++
    v.queries.flatMap (fun q => [funParts q.accepts, funParts q.resolve]) ++
    v.machines.flatMap (fun m => [funParts m.instances, funParts m.on] ++ m.timer.toList.map (funParts ·.due) ++
      [effParts m.effect, funParts m.invariants]) ++
    v.reactions.map (effParts ·.react))

/-- The listed origins `[Outside("alice"), Own]` as a spec writes them. -/
def aliceOwnE {G Γ : List Ty} : Expr G Γ (.list (Ty.origin .str)) :=
  .list (.cons (.ctor (i := 12) (args := [.str]) ⟨0, by decide⟩ (.cons (.str (str! "alice")) .nil))
    (.cons (.ctor (i := 12) (args := [.str]) ⟨1, by decide⟩ .nil) .nil))

/-- The layout `prove` builds for the service (`Layout.ofParts`), with `slots` for every bag and table; `extra` is
program code the case writes as terms rather than as the service's functions. -/
def svcLayout (v : ServiceV) (slots : Nat) (extra : ProgramParts := ⟨[], [], [], []⟩) : Layout :=
  Layout.ofParts (joinParts [svcParts v, extra]) v ⟨[], slots, 1⟩

/-- A site as program code: the site, the type of every node of its source and its list literals. -/
def siteParts {Γ : List Ty} {t : Ty} (s : Site Γ t) : ProgramParts :=
  ⟨[⟨Γ, t, s⟩], Tazuna.Ir.Expr.handles s.body, Tazuna.Smt.Expr.tys s.body, Tazuna.Smt.Expr.lits s.body⟩

def recordsT : Ty := .table .int .int
def qctxT : Ty := Ty.queryCtx recordsT .int .str

/-- A refusal as the fixtures' error. -/
def enc {α : Type} (x : Except Refusal α) : Except String α := x.mapError fun r => s!"no encoding: {repr r}"

/-- A step's terms through `encodeStep`, the encoding `step_encode` proves, for the input of the kind `k` built at the
layout's pending table size. -/
def stepOf (k : StepKind) (L : Layout) (P : List AnySite) (v : ServiceV) (S : SymState v)
    (inp : (slots : Nat) → Except String (SymInput v (shapes v) slots)) : Except String (EncodedStep v k) := do
  let senv ← enc (ServiceEnv.of L v (shapes v))
  let i ← inp senv.nT
  if h : i.stepKind = k then return h ▸ (← enc (encodeStep L prelude P v senv S i))
  else throw "the input is of another kind"

/-- The answer at the `k`-th pending shape and the `j`-th pending slot. -/
def answerAt {v : ServiceV} {shs : List (PendingShape v.event)} (k j : Nat) (to value : Term) (slots : Nat) :
    Except String (SymInput v shs slots) :=
  if hk : k < shs.length then
    if hj : j < slots then pure (.answer ⟨k, hk⟩ ⟨j, hj⟩ to value) else throw s!"no pending slot {j}"
  else throw s!"no pending shape {k}"

def acceptsE : E (.fn [.int] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "positive")) (.cons (.bin .gt (.var .here) (.int 0)) .nil))) .nil))

def resolveE : E (.fn [qctxT] (Ty.option .int)) :=
  .lam (.call (.prim .tableGet [.int, .int] rfl)
    (.cons (.field (ft := recordsT) "records" 0 (by simp) (.var .here))
      (.cons (.field (ft := .int) "input" 1 (by simp) (.var .here)) .nil)))

def getQ : QueryV recordsT .str :=
  { name := "get", input := .int, output := Ty.option .int, callers := [Step.outside (c := .str) (str! "alice"), Step.own],
    accepts := .closed acceptsE, resolve := .closed resolveE }

def querySvc : ServiceV :=
  { name := "s", records := recordsT, event := .int, caller := .str, init := Builtin.tableEmpty,
    apply := .closed (.lam (recsE (.var .here))), subscribes := [], declares := [], commands := [], queries := [getQ],
    sources := [],
    machines := [], reactions := [], invariants := .closed (.lam (.list .nil)), responses := [], cascade := 0,
    scenarios := [], declared := [] }

/-! The event service `e`: the subscription's value is a key and a value, the records insert it, and the invariant
`small` holds while the table has fewer than three keys. -/

def evT : Ty := .tuple [.int, .int]

def wrapE : E (.fn [evT] evT) := .lam (.var .here)

def applyE : E (.fn [Ty.applyCtx recordsT, evT] recordsT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl)
    (.cons (recsE (.var .here)) (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩)
      (.cons (.index (ts := [.int, .int]) (.var (.there .here)) ⟨1, by decide⟩) .nil))))

def invariantsE : E (.fn [recordsT] Ty.rules) :=
  .lam (.list (.cons (.tuple (.cons (.str (str! "small"))
    (.cons (.bin .lt (.call (.prim .tableSize [.int, .int] rfl) (.cons (.var .here) .nil)) (.int 3)) .nil))) .nil))

def eventSvc : ServiceV :=
  { name := "e", records := recordsT, event := evT, caller := .str, init := Builtin.tableEmpty,
    apply := .closed applyE,
    subscribes := [⟨⟨"set", evT, .closed wrapE⟩, some "x"⟩], declares := [], commands := [],
    queries := [], sources := [], machines := [], reactions := [],
    invariants := .closed invariantsE, responses := [], cascade := 0,
    scenarios := [], declared := [] }

def eventI : Fin eventSvc.subscribes.length := ⟨0, by decide⟩

/-- An event step's terms through `encodeStep`. -/
def eventTerms (L : Layout) (P : List AnySite) (v : ServiceV) (i : Fin v.subscribes.length) (S : SymState v)
    (value : Term) : Except String (EventOut v × EncodedStep v .event) := do
  let t ← stepOf .event L P v S (fun _ => pure (.event i value))
  let .event o := t.out
  pure (o, t)

/-! The service `em`: `e` with a machine `calm` whose instances are the records' keys; an instance in state 0 enters
1 on any event, and its invariant `calm` holds below state 1. -/

def evCtxT : Ty := Ty.machineCtx .int .int recordsT

def evOnE : Expr [] [] (.fn [evCtxT, evT] (Ty.next .int)) :=
  let st : Expr [] [evCtxT, evT] .int := .field (ft := .int) "state" 1 (by simp) (.var .here)
  .lam (.case (.bin (.eq rfl) st (.int 0))
    (.cons (.bool true) (.ctor (vs := [[], [.int]]) ⟨1, by decide⟩ (.cons (.int 1) .nil))
      (.cons (.bool false) (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil) .nil)) ⟨4, rfl⟩)

def evInvE : Expr [] [] (.fn [evCtxT] Ty.rules) :=
  let st : Expr [] [evCtxT] .int := .field (ft := .int) "state" 1 (by simp) (.var .here)
  .lam (.list (.cons (.tuple (.cons (.str (str! "calm")) (.cons (.bin .lt st (.int 1)) .nil))) .nil))

def evM : MachineV recordsT evT :=
  { name := "calm", key := .int, state := .int,
    instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl) (.cons (.var .here) .nil))),
    initial := (0 : Int), on := .closed evOnE,
    timer := some ⟨.closed (.lam (.ctor (vs := [[Ty.timer .int], []]) ⟨1, by decide⟩ .nil)), .lateByAtMost 0⟩,
    effect := .closed (.lam (.ctor (vs := [[Ty.dsl .effect [evT]], []]) ⟨1, by decide⟩ .nil)),
    invariants := .closed evInvE }

def evMSvc : ServiceV := { eventSvc with name := "em", machines := [evM] }

def evMI : Fin evMSvc.subscribes.length := ⟨0, by decide⟩

/-! A command's context, a case on a Bool, the query service with `apply` inserting the event, and the machine
`door`, one instance per key of the records. -/

def cctxT : Ty := Ty.ctx recordsT .int .str

def inputOf : Expr [] [cctxT] .int := .field (ft := .int) "input" 1 (by simp) (.var .here)

def boolCase {Γ : List Ty} {r : Ty} (c : Expr [] Γ Ty.bool) (yes no : Expr [] Γ r) : Expr [] Γ r :=
  .case c (.cons (.bool true) yes
    (.cons (.bool false) no .nil)) ⟨10, rfl⟩

def insertE : E (.fn [Ty.applyCtx recordsT, .int] recordsT) :=
  .lam (.call (.prim .tableInsert [.int, .int] rfl)
    (.cons (recsE (.var .here)) (.cons (.var (.there .here)) (.cons (.var (.there .here)) .nil))))

def insertSvc : ServiceV := { querySvc with apply := .closed insertE, invariants := .closed invariantsE }

def doorM : MachineV recordsT .int :=
  { name := "door", key := .int, state := .int, instances := .closed (.lam (.call (.prim .tableKeys [.int, .int] rfl)
      (.cons (.var .here) .nil))), initial := (0 : Int), on := .closed (.lam (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil)),
    timer := some ⟨.closed (.lam (.ctor (vs := [[Ty.timer .int], []]) ⟨1, by decide⟩ .nil)), .lateByAtMost 0⟩, effect := .closed (.lam (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨1, by decide⟩ .nil)),
    invariants := .closed (.lam (.list .nil)) }

def effArgs : List Ty := [.int, .int, Ty.nil, Ty.nil]
def answerTyE : Ty := .fn [Ty.result Ty.nil Ty.nil] (.list .int)

abbrev instT : Ty := .point .ms

def addMs {Γ : List Ty} (x : Expr [] Γ instT) (n : Expr [] Γ .int) : Expr [] Γ instT :=
  .call (.prim .instantAdd [] rfl) (.cons x (.cons (.call (.prim .durationMilliseconds [] rfl) (.cons n .nil)) .nil))

/-! Machine invariants over the instance table: `fn(ctx) { [#(case ctx.key == 1 { True -> "one" False -> "other" },
ctx.state < 5)] }`. -/

def invCtxT : Ty := Ty.machineCtx .int .int recordsT

def invM : MachineV recordsT .int :=
  let ctx : Expr [] [invCtxT] invCtxT := .var .here
  let key : Expr [] [invCtxT] .int := .field (ft := .int) "key" 0 (by simp) ctx
  let st : Expr [] [invCtxT] .int := .field (ft := .int) "state" 1 (by simp) ctx
  let one : Expr [] [invCtxT] .bool := .bin (.eq rfl) key (.int 1)
  let small : Expr [] [invCtxT] .bool := .bin .lt st (.int 5)
  { doorM with name := "inv", invariants := .closed (.lam (.list
      (.cons (.tuple (.cons (.str (str! "one")) (.cons (.bin .or (.not one) small) .nil)))
        (.cons (.tuple (.cons (.str (str! "other")) (.cons (.bin .or one small) .nil))) .nil)))) }

/-! A machine whose instances are the records' keys and whose `on` enters 1 from state 0. -/

def reactM : MachineV recordsT .int :=
  let st : Expr [] [invCtxT, .int] .int := .field (ft := .int) "state" 1 (by simp) (.var .here)
  { invM with
    name := "react"
    on := .closed (.lam (.case (.bin (.eq rfl) st (.int 0))
      (.cons (.bool true) (.ctor (vs := [[], [.int]]) ⟨1, by decide⟩ (.cons (.int 1) .nil))
        (.cons (.bool false) (.ctor (vs := [[], [.int]]) ⟨0, by decide⟩ .nil) .nil)) ⟨4, rfl⟩)) }

/-! Machines that start effects: `start` requests `send` with its key plus 1 on entering any state, `due` sets a
timer 1000 ms after each state it enters and fires at most 20 ms late. -/

def startEffectOf (st : Ty) : Expr [] [] (.fn [Ty.machineCtx .int st recordsT] (Ty.option (.dsl .effect [.int]))) :=
  let ctx : Expr [] [Ty.machineCtx .int st recordsT] (Ty.machineCtx .int st recordsT) := .var .here
  let key : Expr [] [Ty.machineCtx .int st recordsT] .int := .field (ft := .int) "key" 0 (by simp) ctx
  let handle : Expr [] [Ty.machineCtx .int st recordsT] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl) (.cons (.str (str! "send")) .nil)
  let body : Expr [] [.int] answerTyE := .lam (.list (.cons (.var (.there .here)) .nil))
  let clo : Expr [] [Ty.machineCtx .int st recordsT] (.dsl .closure [answerTyE]) :=
    .close ⟨"m.f3", 7⟩ (.cons key .nil) rfl rfl body
  let req : Expr [] [Ty.machineCtx .int st recordsT] (.dsl .effect [.int]) :=
    .call (.prim .requestCommand effArgs rfl) (.cons handle (.cons (.bin .add key (.int 1)) (.cons clo .nil)))
  .lam (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨0, by decide⟩ (.cons req .nil))

def startEffectE : Expr [] [] (.fn [invCtxT] (Ty.option (.dsl .effect [.int]))) := startEffectOf .int

def startM : MachineV recordsT .int := { reactM with name := "start", effect := .closed startEffectE }

/-- The state of `due`: the instant its timer is due, none before it has one, since no spec can write an instant. -/
abbrev dueT : Ty := Ty.option instT

/-- A machine whose state holds the instant its timer is due: the timer enters the state 1000 ms later, so a clock
line fires each instance at most once. Its keys are the records' keys, and entering a state requests `send` as `start`
does. -/
def dueTimerE : Expr [] [] (.fn [Ty.timerCtx .int dueT recordsT] (Ty.option (Ty.timer dueT))) :=
  let st : Expr [] [Ty.timerCtx .int dueT recordsT] dueT := .field (ft := dueT) "state" 1 (by simp) (.var .here)
  let some' : Expr [] [instT, Ty.timerCtx .int dueT recordsT] (Ty.option (Ty.timer dueT)) :=
    .ctor (vs := [[Ty.timer dueT], []]) ⟨0, by decide⟩
      (.cons (.ctor (vs := [[instT, dueT]]) ⟨0, by decide⟩ (.cons (.var .here)
        (.cons (.ctor (vs := [[instT], []]) ⟨0, by decide⟩ (.cons (addMs (.var .here) (.int 1000)) .nil)) .nil))) .nil)
  .lam (.case st (.cons (.ctor (vs := [[instT], []]) ⟨0, by decide⟩ (.cons .bind .nil)) some'
    (.cons (.ctor (vs := [[instT], []]) ⟨1, by decide⟩ .nil) (.ctor (vs := [[Ty.timer dueT], []]) ⟨1, by decide⟩ .nil)
      .nil)) ⟨4, rfl⟩)

def dueM : MachineV recordsT .int :=
  { name := "due", key := .int, state := dueT, instances := reactM.instances, initial := .inr (.inl ()),
    on := .closed (.lam (.ctor (vs := [[], [dueT]]) ⟨0, by decide⟩ .nil)), timer := some ⟨.closed dueTimerE, .lateByAtMost 20⟩,
    effect := .closed (startEffectOf dueT), invariants := .closed (.lam (.list .nil)) }

/-! The service `w`: it inserts each event's value into its records, keeps the machine `start`, and lists the
external `mail`'s command `send`. The event step's script starts from key 3 in state 0, one request pending at wire
id 2 and next id 40. -/

def wrapIntE : E (.fn [.int] .int) := .lam (.var .here)

def writeSvcOf (m : MachineV recordsT .int) : ServiceV :=
  { insertSvc with name := "w", queries := [], subscribes := [⟨⟨"set", .int, .closed wrapIntE⟩, some "x"⟩],
                   machines := [m], declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil)] }

def writeSvc : ServiceV := writeSvcOf startM

def writeSites : List AnySite := Tazuna.Ir.Expr.sites .nil startEffectE

def writeShapesOf (m : MachineV recordsT .int) : List (PendingShape (writeSvcOf m).event) := shapes (writeSvcOf m)

def writeShapes : List (PendingShape writeSvc.event) := writeShapesOf startM

def writeLayout (slots : Nat) : Layout := svcLayout writeSvc slots

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the event value, v7 the new pending table, v8
the next id after, v9 the records after, v10 the new instance table. -/
def writeScriptOf (m : MachineV recordsT .int) (L : Layout) : Except String Script := do
  let v := writeSvcOf m
  let shs := writeShapesOf m
  let S := SymState.vars 0
  let (o, t) ← eventTerms L writeSites v ⟨0, by simp [v, writeSvcOf]⟩ S (.var 6)
  let d := o.finish.settle.terms.done
  let below ← enc (pendingBelowT L shs S.pending S.nextId)
  let some wf := S.wf L (v := v) shs | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable shs) | throw "no pending sort"
  let some msrt := L.srt? m.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := d.tables.toList | throw "not one machine"
  pure { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .int, psrt, .int, rsrt, msrt],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 7) o.finish.pending, .eq (.var 8) d.nextId,
            .eq (.var 9) d.records, .eq (.var 10) tbl],
          shows := List.range 11 }

def writeScript (slots : Nat) : Except String Script :=
  writeScriptOf startM (writeLayout slots)

/-! A clock line on `w` with the machine `due`: keys 7 and 3 due at 80 and 100, one request pending at wire id 2,
next id 40, now 50; the line at 100 names the timer of key 3. -/

def clockFireSvc : ServiceV := { writeSvcOf dueM with name := "k", cascade := 2 }

def dueSites : List AnySite := Tazuna.Ir.Expr.sites .nil (startEffectOf dueT)

def dueLayout (slots : Nat) : Layout := svcLayout (writeSvcOf dueM) slots

def clockShapes : List (PendingShape clockFireSvc.event) := shapes clockFireSvc

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the line's time, v7 the new pending table, v8
the next id after, v9 the new instance table, v10 the key the line names. -/
def clockFireScript (slots : Nat) : Except String Script := do
  let v := clockFireSvc
  let L := dueLayout slots
  let S := SymState.vars 0
  let t ← stepOf .clock L dueSites v S (fun _ => pure (.clock (.var 6) (some (⟨0, by decide⟩, .var 10))))
  let .clock o := t.out
  let below ← enc (pendingBelowT L clockShapes S.pending S.nextId)
  let some wf := S.wf L (v := v) clockShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable clockShapes) | throw "no pending sort"
  let some msrt := L.srt? dueM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.finish.settle.terms.done.tables.toList | throw "not one machine"
  pure { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .int, psrt, .int, msrt, .int],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 7) o.finish.pending,
            .eq (.var 8) o.finish.settle.terms.done.nextId, .eq (.var 9) tbl],
          shows := List.range 11 }

/-! A list of events in one step on `w`: from no records and no instances, at now 100 and next id 40 with request
2 pending, the events 3 and 3 run. -/

/-- The service `w`'s layout, in a program that also writes a list literal of `slots` Ints, as a `decide` returning
that many events would: the list's slots are its longest literal. -/
def eventsLayout (slots : Nat) : Layout := svcLayout writeSvc slots ⟨[], [], [], [(.list .int, slots)]⟩

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the event list, v7 the new pending table, v8
the next id after, v9 the records after, v10 the new instance table. -/
def eventsScript (slots : Nat) : Except String Script := do
  let L := eventsLayout slots
  let S := SymState.vars 0
  let (apply, ca) ← enc (writeSvc.apply.code L)
  let (dl, nl, dlt) ← enc (collD L (.list .int) [.int])
  let senv ← enc (ServiceEnv.of L writeSvc writeShapes)
  let (o, c) ← enc (encodeEvents L prelude writeSvc writeShapes senv apply S.now (slotsOf dl dlt nl 1 (.var 6))
    S.records S.machines S.nextId (.int 0))
  let (pT, cp) ← enc (encodePending L writeShapes S.pending o.news)
  let below ← enc (pendingBelowT L writeShapes S.pending S.nextId)
  let some wf := S.wf L (v := writeSvc) writeShapes | throw "no well-formedness"
  let some wfl := wfT L (.list .int) (.var 6) | throw "no list well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable writeShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some lsrt := L.srt? (.list .int) | throw "no list sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.tables.toList | throw "not one machine"
  pure { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, lsrt, psrt, .int, rsrt, msrt],
          asserts := [wf, wfl, below, ca, c, cp, .eq (.var 7) pT, .eq (.var 8) o.nextId, .eq (.var 9) o.records,
            .eq (.var 10) tbl],
          shows := List.range 11 }

/-! The command `twice` on `w`, whose `decide` accepts any positive input with the events [input, input]. The
command step's script runs alice's `twice 3` from no records, no instances, request 2 pending, next id 40, now 100. -/

def twiceDecideE : E (.fn [cctxT] (Ty.result (.list .int) .str)) :=
  .lam (.ctor (vs := [[.list .int], [.str]]) ⟨0, by decide⟩ (.cons (.list (.cons inputOf (.cons inputOf .nil))) .nil))

def twiceC : CommandV recordsT .int .str :=
  { name := "twice", input := .int, rejection := .str, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed acceptsE,
    decide := .closed twiceDecideE, ensures := .closed (.lam (.list .nil)) }

def twiceSvc : ServiceV := { writeSvc with name := "t", commands := [twiceC] }

def twiceShapes : List (PendingShape twiceSvc.event) := shapes twiceSvc

def twiceLayoutOf (slots : Nat) : Layout := svcLayout twiceSvc slots

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the caller, v7 the input, v8 the new pending
table, v9 the next id after, v10 the records after, v11 the new instance table. -/
def twiceScriptOf (slots : Nat) : Except String Script := do
  let L := twiceLayoutOf slots
  let S := SymState.vars 0
  let t ← stepOf .command L writeSites twiceSvc S (fun _ => pure (.command ⟨0, by decide⟩ (.var 6) (.var 7)))
  let .command o := t.out
  let below ← enc (pendingBelowT L twiceShapes S.pending S.nextId)
  let some wf := S.wf L (v := twiceSvc) twiceShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable twiceShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := o.finish.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  pure { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .str, .int, psrt, .int, rsrt, msrt],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 8) o.finish.pending, .eq (.var 9) d.nextId,
            .eq (.var 10) d.records, .eq (.var 11) tbl],
          shows := List.range 12 }

/-! An answer on `w`: key 3 in the records and its instance in state 0, at now 100 and next id 40. Request 2 in
slot 0 is the instance's `send`, whose `on_answer` captured key 3; the answer is Ok to 2. -/

def answerMLayoutOf (slots : Nat) : Layout := svcLayout writeSvc slots

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 the answer, v7 the new pending table, v8 the
next id after, v9 the records after, v10 the new instance table. -/
def answerMScriptOf (slots : Nat) : Except String Script := do
  let L := answerMLayoutOf slots
  let S := SymState.vars 0
  let t ← stepOf .answer L writeSites writeSvc S (answerAt 0 0 (.int 2) (.var 6))
  let .answer o := t.out
  let below ← enc (pendingBelowT L writeShapes S.pending S.nextId)
  let some wf := S.wf L (v := writeSvc) writeShapes | throw "no well-formedness"
  let some wfa := wfT L (answerTy Ty.nil Ty.nil) (.var 6) | throw "no answer well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable writeShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some asrt := L.srt? (answerTy Ty.nil Ty.nil) | throw "no answer sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := o.finish.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  pure { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, asrt, psrt, .int, rsrt, msrt],
          asserts := [wf, wfa, below, t.codes, t.sites, t.cond, o.hit, .eq (.var 7) o.finish.pending, .eq (.var 8) d.nextId,
            .eq (.var 9) d.records, .eq (.var 10) tbl],
          shows := List.range 11 }

/-! The handle of the own command `put`. -/

def putHandleE {Γ : List Ty} : Expr [] Γ (.dsl .command [recordsT, .int, .str, .int, .str]) :=
  .call (.prim .command [recordsT, .int, .str, .int, .str] rfl)
    (.cons (.str (str! "put")) (.cons aliceOwnE
      (.cons (.close ⟨"m.f20", 1⟩ .nil rfl rfl acceptsE)
        (.cons (.close ⟨"m.f20", 2⟩ .nil rfl rfl twiceDecideE)
          (.cons (.close ⟨"m.f20", 3⟩ .nil rfl rfl (.lam (.list .nil) : E (.fn [cctxT, recordsT] Ty.rules))) .nil)))))

/-! An own command's internal step: `twice` runs as an own effect whose `on_answer` captured 5 and returns [5] on
any answer, from the state of the command step. -/

def answerFiveE : Expr [] [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list (.cons (.var (.there .here)) .nil))

def answerFive : Site [.int] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨"m.f22", 1⟩, [], .nil, rfl, rfl, answerFiveE⟩

def internalLayoutOf (slots : Nat) : Layout := svcLayout twiceSvc slots (siteParts answerFive)

/-- v0..v5 the state (v4 the pending table, v5 the instance table), v6 unused (an own step runs as `Own`), v7 the
input, v8 the records after, v9 the next id after, v10 the instance table after, then per new request slot its flag
and id. -/
def internalScriptOf (slots : Nat) : Except String Script := do
  let L := internalLayoutOf slots
  let S := SymState.vars 0
  let (cc, cx) ← enc (CommandCode.of L twiceC)
  let (apply, ca) ← enc (twiceSvc.apply.code L)
  let some ks := callerTerms L rfl twiceC.callers | throw "no caller terms"
  let senv ← enc (ServiceEnv.of L twiceSvc twiceShapes)
  let some five := Code.ofTerm? .int (.int 5) | throw "no capture code"
  let (o, cond) ← enc (encodeOwnCommand L prelude twiceSvc twiceShapes senv twiceC cc answerFive (five, ()) apply
    ks S.records S.now S.fresh S.nextId (.int 0) (← enc (ownOriginT L .str)) (.var 7) S.machines)
  let below ← enc (pendingBelowT L twiceShapes S.pending S.nextId)
  let some wf := S.wf L (v := twiceSvc) twiceShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable twiceShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.answered.tables.toList | throw "not one machine"
  let news := o.decided.after.news ++ o.answered.news
  let slots := news.zipIdx.flatMap fun (sl, j) => [.eq (.var (11 + 2 * j)) sl.flag, .eq (.var (12 + 2 * j)) sl.id]
  pure { datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, .str, .int, rsrt, .int, msrt] ++
            (news.map fun _ => [Srt.bool, .int]).flatten,
          asserts := [wf, below, cx, ca, cond, .eq (.var 8) o.answered.records, .eq (.var 9) o.answered.nextId,
            .eq (.var 10) tbl] ++ slots,
          shows := List.range (11 + 2 * news.length) }

/-! The own query `next`, which answers its input plus one, and an `on_answer` that returns the answer as the one
event. -/

def nextResolveE : E (.fn [qctxT] .int) :=
  .lam (.bin .add (.field (ft := .int) "input" 1 (by simp) (.var .here)) (.int 1))

def nextQ : QueryV recordsT .str :=
  { name := "next", input := .int, output := .int, callers := [Step.outside (c := .str) (str! "alice"), Step.own], accepts := .closed acceptsE,
    resolve := .closed nextResolveE }

def answerIsEventE : Expr [] [] (.fn [.int] (.list .int)) := .lam (.list (.cons (.var .here) .nil))

def answerIsEvent : Site [] (.fn [.int] (.list .int)) := ⟨⟨"m.f23", 1⟩, [], .nil, rfl, rfl, answerIsEventE⟩

/-! An own effect's internal step: the service lists `twice` and `next`, and the layout has two own kinds, `twice`
and `next`, and a third, `twice` answered at a site the program lacks. -/

def dispSvc : ServiceV := { twiceSvc with name := "o", queries := [nextQ] }

def dispShapes : List (PendingShape dispSvc.event) := shapes dispSvc

def dispSites : List AnySite := writeSites ++ [⟨[.int], _, answerFive⟩, ⟨[], _, answerIsEvent⟩]

def twiceKey : OwnKey := .command .int "twice" .str .int .str ⟨answerFive.site, [.int]⟩
def nextKey : OwnKey := .query .int "next" .str .int .int ⟨answerIsEvent.site, []⟩
/-- The service `o`'s layout, in a program that writes the `on_answer` sites the effects name, with the own kinds
`twice` and `next` added by hand: the effects are terms of the case, not of a function the service keeps, so
the builder makes none of them. -/
def dispLayoutOf (slots : Nat) : Layout :=
  let L := svcLayout dispSvc slots (joinParts [siteParts answerFive, siteParts answerIsEvent,
    ⟨[], [], [Ty.nil, Ty.result Ty.nil .str, .tuple [.int], .tuple []], []⟩])
  Layout.addTys (fun _ => slots) { L with owns := L.owns ++ [twiceKey, nextKey] } []

/-- v0..v5 the state, v6 the effect, v7 the records after, v8 the next id after, v9 the instance table after, v10 the
fault, v11 the fresh counter after, then per new request slot its flag and id. -/
def dispScriptOf (slots : Nat) (effect : Layout → Except Refusal Term) : Except String Script := do
  let L := dispLayoutOf slots
  let S := SymState.vars 0
  let (apply, ca) ← enc (dispSvc.apply.code L)
  let senv ← enc (ServiceEnv.of L dispSvc dispShapes)
  let eff ← enc (effect L)
  let ⟨o, cond, codes⟩ ← enc (encodeOwnStep L prelude dispSites none dispSvc dispShapes senv apply S.records S.now
    S.fresh S.nextId (.int 0) (.var 6) S.machines)
  let below ← enc (pendingBelowT L dispShapes S.pending S.nextId)
  let some wf := S.wf L (v := dispSvc) dispShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable dispShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some esrt := L.srt? (.dsl .effect [.int]) | throw "no effect sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.terms.done.tables.toList | throw "not one machine"
  let news := o.terms.done.news
  let slots := news.zipIdx.flatMap fun (sl, j) => [.eq (.var (12 + 2 * j)) sl.flag, .eq (.var (13 + 2 * j)) sl.id]
  pure { datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, esrt, rsrt, .int, msrt, .bool, .int] ++
            (news.map fun _ => [Srt.bool, .int]).flatten,
          asserts := [wf, below, ca, codes, cond, .eq (.var 6) eff, .eq (.var 7) o.terms.done.records,
            .eq (.var 8) o.terms.done.nextId, .eq (.var 9) tbl, .eq (.var 10) o.terms.fault,
            .eq (.var 11) o.terms.fresh] ++ slots,
          shows := List.range (12 + 2 * news.length) }

/-! The cascade: the own queue holds alice's `twice 3` (5 captured) and her `next 3`, at places 0 and 1. -/

/-- v0..v5 the state, v6 the records after, v7 the next id after, v8 the instance table after, v9 whether an internal
step faults, v10 whether a place past the bound is occupied, v11 the fresh counter after, then per new request slot
its flag and id. -/
def cascadeTermsOf (slots fuel : Nat) (effects : List (Layout → Except Refusal Term)) : Except String Script := do
  let L := dispLayoutOf slots
  let S := SymState.vars 0
  let (apply, ca) ← enc (dispSvc.apply.code L)
  let senv ← enc (ServiceEnv.of L dispSvc dispShapes)
  let effs ← effects.mapM fun f => enc (f L)
  let e :: _ := effs | throw "no effect"
  let queue : List OwnSlot := effs.zipIdx.map fun (e, j) => ⟨tt, .int j, e⟩
  let t : StepTerms dispSvc := ⟨.bool false, ⟨S.records, S.machines, S.nextId, [], [], .int effs.length, []⟩, S.fresh⟩
  let ⟨o, cond, codes⟩ ← enc (encodeSettle L prelude dispSites none dispSvc dispShapes senv apply e S.now
    fuel 0 queue t)
  let below ← enc (pendingBelowT L dispShapes S.pending S.nextId)
  let some wf := S.wf L (v := dispSvc) dispShapes | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable dispShapes) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let [tbl] := o.terms.done.tables.toList | throw "not one machine"
  let news := o.terms.done.news
  let slots := news.zipIdx.flatMap fun (sl, j) => [.eq (.var (12 + 2 * j)) sl.flag, .eq (.var (13 + 2 * j)) sl.id]
  pure { datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, rsrt, .int, msrt, .bool, .bool, .int] ++
            (news.map fun _ => [Srt.bool, .int]).flatten,
          asserts := [wf, below, ca, codes, cond, .eq (.var 6) o.terms.done.records, .eq (.var 7) o.terms.done.nextId,
            .eq (.var 8) tbl, .eq (.var 9) o.terms.fault, .eq (.var 10) o.over, .eq (.var 11) o.terms.fresh] ++ slots,
          shows := List.range (12 + 2 * news.length) }

/-! The service `c`: `w` with the command `put` (`twice` renamed) and the reaction `once`, which queues alice's
`put (ev + 10)`, answered with no events, for an event below 5. Its event step starts from no records, no instances,
request 2 pending, next id 40, fresh 7 and now 100. -/

def onceBodyE : Expr [] [] (.fn [Ty.result Ty.nil .str] (.list .int)) := .lam (.list .nil)

def onceSite : Site [] (.fn [Ty.result Ty.nil .str] (.list .int)) := ⟨⟨"m.f24", 1⟩, [], .nil, rfl, rfl, onceBodyE⟩

def oncePutE : Expr [] [Ty.reactionCtx recordsT, .int] (.dsl .effect [.int]) :=
  let ev : Expr [] [Ty.reactionCtx recordsT, .int] .int := .var (.there .here)
  let clo : Expr [] [Ty.reactionCtx recordsT, .int] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨"m.f24", 1⟩ .nil rfl rfl onceBodyE
  .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
    (.cons putHandleE (.cons (.bin .add ev (.int 10)) (.cons clo .nil)))

def onceE : Expr [] [] (.fn [Ty.reactionCtx recordsT, .int] (.list (.dsl .effect [.int]))) :=
  .lam (boolCase (.bin .lt (.var (.there .here)) (.int 5)) (.list (.cons oncePutE .nil)) (.list .nil))

def cascSvc (cascade : Int) : ServiceV :=
  { writeSvc with name := "c", commands := [{ twiceC with name := "put" }], reactions := [⟨"once", .closed onceE⟩],
                  cascade := cascade }

def cascShapes (cascade : Int) : List (PendingShape (cascSvc cascade).event) := shapes (cascSvc cascade)

def cascSites : List AnySite := writeSites ++ [⟨[], _, onceSite⟩]

def onceKey : OwnKey := .command .int "put" .str .int .str ⟨⟨"m.f24", 1⟩, []⟩

def cascLayout (cascade : Int) (slots : Nat) : Layout := svcLayout (cascSvc cascade) slots

/-- v0..v5 the state, v6 the event value, v7 the records after, v8 the fresh counter after, v9 the next id after, v10
the pending table after, v11 the instance table after. -/
def cascEventTermsOf (cascade : Int) (slots : Nat) : Except String Script := do
  let v := cascSvc cascade
  let shs := cascShapes cascade
  let L := cascLayout cascade slots
  let S := SymState.vars 0
  let (o, t) ← eventTerms L cascSites v ⟨0, by simp [v, cascSvc, writeSvc, writeSvcOf]⟩ S (.var 6)
  let fo := o.finish
  let below ← enc (pendingBelowT L shs S.pending S.nextId)
  let some wf := S.wf L (v := v) shs | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable shs) | throw "no pending sort"
  let some msrt := L.srt? startM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := fo.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  pure { datatypes := dts, vars := [rsrt, .int, .int, .int, psrt, msrt, .int, rsrt, .int, .int, psrt, msrt],
         asserts := [wf, below, t.codes, t.cond, t.sites, .eq (.var 7) d.records, .eq (.var 8) fo.settle.terms.fresh,
           .eq (.var 9) d.nextId, .eq (.var 10) fo.pending, .eq (.var 11) tbl] }

/-! The machine `tick`: `due` whose effect, for a key below 10, is alice's `put (key + 10)` answered with no events,
in the service `c` without its reaction. The line at 100 fires keys 7 and 3. -/

def tickCtxT : Ty := Ty.machineCtx .int dueT recordsT

def tickEffectE : Expr [] [] (.fn [tickCtxT] (Ty.option (.dsl .effect [.int]))) :=
  let ctx : Expr [] [tickCtxT] tickCtxT := .var .here
  let key : Expr [] [tickCtxT] .int := .field (ft := .int) "key" 0 (by simp) ctx
  let clo : Expr [] [tickCtxT] (.dsl .closure [.fn [Ty.result Ty.nil .str] (.list .int)]) :=
    .close ⟨"m.f24", 1⟩ .nil rfl rfl onceBodyE
  let put : Expr [] [tickCtxT] (.dsl .effect [.int]) :=
    .call (.prim .sendCommand [recordsT, .int, .str, .int, .str] rfl)
      (.cons putHandleE (.cons (.bin .add key (.int 10)) (.cons clo .nil)))
  .lam (boolCase (.bin .lt key (.int 10)) (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨0, by decide⟩ (.cons put .nil))
    (.ctor (vs := [[Ty.dsl .effect [.int]], []]) ⟨1, by decide⟩ .nil))

def tickM : MachineV recordsT .int := { dueM with name := "tick", effect := .closed tickEffectE }

def tickSvc (cascade : Int) : ServiceV := { cascSvc cascade with name := "tk", machines := [tickM], reactions := [] }

/-- The service `tk`'s sites: those of its functions, as its program has. -/
def tickSites (cascade : Int) : List AnySite := (svcParts (tickSvc cascade)).sites

def tickShapes (cascade : Int) : List (PendingShape (tickSvc cascade).event) := shapes (tickSvc cascade)

def tickLayout (cascade : Int) (slots : Nat) : Layout := svcLayout (tickSvc cascade) slots

/-- v0..v5 the state, v6 the line's time, v7 the records after, v8 the fresh counter after, v9 the next id after, v10
the pending table after, v11 the instance table after, v12 whether the line's timer is found, v13 the key it names. -/
def tickClockTermsOf (cascade : Int) (slots : Nat) : Except String Script := do
  let v := tickSvc cascade
  let shs := tickShapes cascade
  let L := tickLayout cascade slots
  let S := SymState.vars 0
  let t ← stepOf .clock L (tickSites cascade) v S (fun _ => pure (.clock (.var 6) (some (⟨0, Nat.zero_lt_succ _⟩, .var 13))))
  let .clock o := t.out
  let below ← enc (pendingBelowT L shs S.pending S.nextId)
  let some wf := S.wf L (v := v) shs | throw "no well-formedness"
  let some rsrt := L.srt? recordsT | throw "no records sort"
  let some psrt := L.srt? (pendingTable shs) | throw "no pending sort"
  let some msrt := L.srt? tickM.table | throw "no table sort"
  let some dts := L.datatypes? | throw "no datatypes"
  let d := o.finish.settle.terms.done
  let [tbl] := d.tables.toList | throw "not one machine"
  pure { datatypes := dts,
          vars := [rsrt, .int, .int, .int, psrt, msrt, .int, rsrt, .int, .int, psrt, msrt, .bool, .int],
          asserts := [wf, below, t.codes, t.sites, t.cond, .eq (.var 7) d.records, .eq (.var 8) o.finish.settle.terms.fresh,
            .eq (.var 9) d.nextId, .eq (.var 10) o.finish.pending, .eq (.var 11) tbl, .eq (.var 12) o.found],
          shows := List.range 14 }

/-! The commute service `p` keeps rows of `#(key, value)`, and alice's own commands are `ins k`, which inserts
`#(k, k)`, `set k`, which writes `#(0, k)`, and `cap k`, which inserts `#(k, k)` and ensures at most one row. -/

def commuteOnAnswer : Site [] (.fn [Ty.result Ty.nil .str] (.list evT)) := ⟨⟨"m.f31", 1⟩, [], .nil, rfl, rfl, .lam (.list .nil)⟩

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
  { eventSvc with name := "p", subscribes := [], invariants := .closed noRulesE, commands := commuteCommands }

def commuteKey (name : String) : OwnKey := .command evT name .str .int .str ⟨commuteOnAnswer.site, []⟩

def commuteSites : List AnySite := (svcParts commuteSvc).sites ++ [⟨[], _, commuteOnAnswer⟩]

/-- A service's layout with alice's three own kinds added by hand: no function of the service queues them. -/
def commuteLayoutFor (v : ServiceV) (slots : Nat) : Layout :=
  let L := svcLayout v slots (joinParts [siteParts commuteOnAnswer,
    ⟨[], [], [Ty.nil, Ty.result Ty.nil .str, .tuple []], []⟩])
  Layout.addTys (fun _ => slots) { effects := L.effects, owns := L.owns ++ ["ins", "set", "cap"].map commuteKey }
    (L.types.map (·.1))

def commuteLayoutOf (slots : Nat) : Layout := commuteLayoutFor commuteSvc slots

/-- The own kind at the place `k` of a fixture's layout. -/
def ownPlace (L : Layout) (e : Ty) (k : Nat) : Except String (OwnPlace L e) :=
  if h : k < (L.ownsOf e).length then .ok ⟨k, h⟩ else .error s!"no own kind {k}"

/-- The target question of the commute target `k1`, `k2` of the service `p` at `slots`. -/
def commuteTarget (slots k1 k2 : Nat) : Except String Script := do
  let L := commuteLayoutOf slots
  let senv ← (ServiceEnv.of L commuteSvc (shapes commuteSvc)).mapError fun r => s!"no step environment: {repr r}"
  let (_, tq) ← (commuteQuestions L prelude commuteSites commuteSvc senv (← ownPlace L _ k1) (← ownPlace L _ k2)).mapError
    fun r => s!"no questions: {repr r}"
  pure tq.script

/-! The service `p` with a reaction that sends requests: `echo` asks `mail` to `send` the event's key. -/

def reqCtxT : Ty := Ty.reactionCtx recordsT

def reqAnswerE : Expr [] [.int] (.fn [Ty.result Ty.nil Ty.nil] (.list evT)) := .lam (.list .nil)

/-- A request to `mail`'s `send` with the input `input`, whose `on_answer` captures the event's key. -/
def reqSendE (input : Expr [] [reqCtxT, evT] .int) : Expr [] [reqCtxT, evT] (.dsl .effect [evT]) :=
  let key : Expr [] [reqCtxT, evT] .int := .index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩
  let handle : Expr [] [reqCtxT, evT] (.dsl .externalCommand [.int, Ty.nil, Ty.nil]) :=
    .call (.prim .externalCommand [.int, Ty.nil, Ty.nil] rfl) (.cons (.str (str! "send")) .nil)
  let clo : Expr [] [reqCtxT, evT] (.dsl .closure [.fn [Ty.result Ty.nil Ty.nil] (.list evT)]) :=
    .close ⟨"m.f32", 1⟩ (.cons key .nil) rfl rfl reqAnswerE
  .call (.prim .requestCommand [evT, .int, Ty.nil, Ty.nil] rfl) (.cons handle (.cons input (.cons clo .nil)))

def echoE : Expr [] [] (.fn [reqCtxT, evT] (.list (.dsl .effect [evT]))) :=
  .lam (.list (.cons (reqSendE (.index (ts := [.int, .int]) (.var (.there .here)) ⟨0, by decide⟩)) .nil))

def reqSvc (name : String) (react : Expr [] [] (.fn [reqCtxT, evT] (.list (.dsl .effect [evT])))) : ServiceV :=
  { commuteSvc with name := name, reactions := [⟨name, .closed react⟩],
                    declared := [("mail", .externalCommand "send" .int Ty.nil Ty.nil)] }

def reqSites (v : ServiceV) : List AnySite := (svcParts v).sites ++ [⟨[], _, commuteOnAnswer⟩]

/-- The target question of the commute target (`ins`, `ins`) of the service `echo` at `slots`. -/
def reqTarget (slots : Nat) : Except String Script := do
  let v := reqSvc "echo" echoE
  let L := commuteLayoutFor v slots
  let senv ← (ServiceEnv.of L v (shapes v)).mapError fun r => s!"no step environment: {repr r}"
  let k ← ownPlace L v.event 0
  let (_, tq) ← (commuteQuestions L prelude (reqSites v) v senv k k).mapError fun r => s!"no questions: {repr r}"
  pure tq.script
