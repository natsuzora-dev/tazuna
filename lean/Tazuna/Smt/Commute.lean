import Tazuna.Smt.CommuteCompare
import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Semantics.Commute
import Tazuna.Smt.DecodeRel

/-! The question `run_lines` asks of a listed commute target (`Step.Commutes`, `Layout.commutePlaces`): from a symbolic state,
the first effect runs then the second (order A), each internal step encoded for its kind, and A is compared with the
other order. The two orders commute when the first faults, or when the second faults first and still faults
after it, or when both orders fault, or when A's result is the other order's up to renaming the names the two effects made
(`Step.Same`). That renaming keeps or swaps the two effects' counters and maps the wire ids the two effects sent one to one, so
the question compares A with two runs of the other order, each with every counter kept: the canonical order, where
each effect gets the counter it gets in A (`Step.canonOther`), and the actual one, where each gets the counter it gets
running in that order, which is the canonical order with the two counters swapped (`Step.actual_canon`). Each
comparison reads records and instance tables by Gleam's `==`, and the events, requests and own effects of both steps
as multisets of their values by `==`, a request without its wire id (`sameT`), as `Same` reads them, so no renaming
is searched
for (`commute_sound`) and a model is two orders that end differently under every renaming of the two effects' counters. Each
multiset comparison reads one slot, named by an index variable of its own the question leaves free (`witT`); the
proof picks each index at a slot whose item the two runs hold a different number of times, where one exists
(`commute_sound`).

The commute targets `run_lines` asks about. `Step.Commutes` is a question about two waiting own effects in an order:
the first runs first, and the other order is the canonical one. Two effects whose second effect faults alone but not after
the first is a disabling the other order shows, so both orders of two kinds are asked, and a kind with itself, since
two effects of one kind are two effects. The targets are the ordered pairs of the own kinds' places among the variants of
the effect datatype (`Layout.commutePlaces`), and every two own effects a model codes fall under one
(`commutePlaces_complete`): the kind coverage theorems give every own effect a step starts a variant, so no two
waiting effects escapes the questions. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- An own kind's place among the own kinds of the event type `e`. -/
abbrev OwnPlace (L : Layout) (e : Ty) := Fin (L.ownsOf e).length

/-- The variant of the effect datatype an own kind has: the own kinds come after the request kinds. -/
def Layout.ownCtor (L : Layout) (e : Ty) (k : OwnPlace L e) : Nat := (L.effectsOf e).length + k

/-- The commute targets of the event type `e`: each ordered two of its own kinds' places, a kind with itself included. -/
def Layout.commutePlaces (L : Layout) (e : Ty) : List (OwnPlace L e × OwnPlace L e) :=
  (List.finRange _).flatMap fun i => (List.finRange _).map fun j => (i, j)

theorem mem_commutePlaces {L : Layout} {e : Ty} (p : OwnPlace L e × OwnPlace L e) : p ∈ L.commutePlaces e :=
  List.mem_flatMap.2 ⟨p.1, List.mem_finRange _, List.mem_map.2 ⟨p.2, List.mem_finRange _, rfl⟩⟩

/-- The fields of the own kind `k`'s variant of the effect at `z` are well formed, as an input's are (`SymInput.wf`):
its caller, its input and its `on_answer`'s captured values, so a model's effect of the kind decodes. -/
def ownWf (L : Layout) (e : Ty) (dE : Nat) (k : OwnPlace L e) (z : TTerm (.dt dE)) : Option (TTerm .bool) :=
  ((L.ownsOf e)[k].fields.zipIdx.mapM fun (t, j) => wfT L t (.sel dE (L.ownCtor e k) j z)).map allT

/-- The fields of the own kind `k`'s variant of the effect at `z` hold only names below `n`: its input and its
`on_answer`'s captured values, as a waiting effect's do (`Step.BelowCounter`). -/
def ownNames (L : Layout) (e : Ty) (dE : Nat) (k : OwnPlace L e) (n : TTerm .int) (z : TTerm (.dt dE)) : Option (TTerm .bool) :=
  ((L.ownsOf e)[k].fields.zipIdx.mapM fun (t, j) => namesT L n t (.sel dE (L.ownCtor e k) j z)).map allT

/-- Whether the program writes the own kind `k`'s `on_answer` at a site of `P`, so its effects decode
(`decodeOwn`). A kind the layout lists but the program never builds has no effect that reaches `P`
(`ownFound_of_reach`). -/
def ownFound (P : List AnySite) (L : Layout) (e : Ty) (k : OwnPlace L e) : Bool :=
  (siteFor P ((L.ownsOf e)[k].answerFn e) (L.ownsOf e)[k].answer).isSome

/-- An own effect's code is the variant of an own kind. -/
theorem own_variant {L : Layout} {e : Ty} {x : OwnEffectV e} {z : Val} (hx : EffRel L (EffectV.own x) z) :
    ∃ d n, ∃ k : OwnPlace L e, ∃ vals, L.find? (.dsl .effect [e]) = some (d, n) ∧ z = .ctor d (L.ownCtor e k) vals := by
  obtain ⟨d, n, hd, k, key, vals, hk, rfl, -⟩ := hx
  exact ⟨d, n, ⟨k, (List.getElem?_eq_some_iff.1 hk).1⟩, vals, hd, rfl⟩

/-- `commutePlaces_complete`: any two own effects a model codes are effects of a listed commute target, in their order. -/
theorem commutePlaces_complete {L : Layout} {e : Ty} {x1 x2 : OwnEffectV e} {z1 z2 : Val} (h1 : EffRel L (EffectV.own x1) z1)
    (h2 : EffRel L (EffectV.own x2) z2) :
    ∃ p ∈ L.commutePlaces e, ∃ d n vals1 vals2, L.find? (.dsl .effect [e]) = some (d, n) ∧
      z1 = .ctor d (L.ownCtor e p.1) vals1 ∧ z2 = .ctor d (L.ownCtor e p.2) vals2 := by
  obtain ⟨d, n, k1, vals1, hd, rfl⟩ := own_variant h1
  obtain ⟨d', n', k2, vals2, hd', rfl⟩ := own_variant h2
  rw [hd] at hd'
  cases hd'
  exact ⟨(k1, k2), mem_commutePlaces _, d, n, vals1, vals2, hd, rfl, rfl⟩

section
variable (L : Layout)

/-- Each machine's instance tables compared by Gleam's `==`. -/
def tablesEqT {r e : Ty} : (ms : List (MachineV r e)) → PerMachine (fun m => TTerm (L.sort m.table)) ms → PerMachine (fun m => TTerm (L.sort m.table)) ms →
    Except EncodeGap (TTerm .bool)
  | [], .nil, .nil => .ok tt
  | m :: ms, .cons x xs, .cons y ys => do
    let f ← eqFn L m.table
    pure (.and (f x y) (← tablesEqT ms xs ys))

/-- A commute question's terms: whether the two orders do not commute, the condition that every step reached fits, and
the codes' condition. -/
structure CommuteOut where
  viol : TTerm .bool
  cond : TTerm .bool
  codes : TTerm .bool
  /-- The multiset comparisons, the `i`-th at the `i`-th index variable. -/
  bags : List CmpBag
  /-- The first index variable. -/
  w : Nat

variable (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))

variable {L} in
/-- Two internal steps in turn as one: the second's records, tables, next id and queue place, and the news, own and
event slots of both (`AccRel.bind`). -/
def EventsOut.join {v : ServiceV} (o1 o2 : EventsOut L v (shapes v)) : EventsOut L v (shapes v) :=
  { o2 with news := o1.news ++ o2.news, owns := o1.owns ++ o2.owns, events := o1.events ++ o2.events }

/-- How two runs' events applied, requests sent and own commands and queries queued are compared as multisets: events
by `eqE`, Gleam's `==` on the event type, requests without their wire ids by `eqN`, `==` on pending entries, and own
effects without their places in the queue by `eqO`, `==` on own effects (`ownEqT`). -/
def EventsOut.bags {v : ServiceV} (eqE : EqT (L.sort v.event)) (eqN : EqT (L.sort (pendingEntry (shapes v))))
    (eqO : EqT (L.sort (.dsl .effect [v.event]))) (o o' : EventsOut L v (shapes v)) : List CmpBag :=
  [⟨_, shareSlots o.events, shareSlots o'.events, eqE, sameData L v.event⟩,
    ⟨_, shareSlots (seconds (o.news.map PendingSlot.slot)), shareSlots (seconds (o'.news.map PendingSlot.slot)), eqN,
      sameData L (pendingEntry (shapes v))⟩,
    ⟨_, shareSlots (seconds (o.owns.map OwnSlot.slot)), shareSlots (seconds (o'.owns.map OwnSlot.slot)), eqO, sameOwn L v.event⟩]

/-- The multiset comparisons, the `i`-th at the index variable `w + i`. -/
def witsT (w : Nat) (bags : List CmpBag) : List (TTerm .bool) :=
  bags.zipIdx.map fun (b, i) => witT (.var (w + i)) b

/-- Whether two runs from one state end the same with every counter kept: records and instance tables by Gleam's
`==`, and their events, requests and own effects as multisets (`EventsOut.bags`) at the index variables from `w` on
(`rel_of_runs`). -/
def sameT (w : Nat) (eqE : EqT (L.sort v.event)) (eqN : EqT (L.sort (pendingEntry (shapes v))))
    (eqO : EqT (L.sort (.dsl .effect [v.event]))) (o o' : EventsOut L v (shapes v)) : Except EncodeGap (TTerm .bool) := do
  let recEq ← eqFn L v.records
  let tabEq ← tablesEqT L v.machines o.tables o'.tables
  pure (allT ([recEq o.records o'.records, tabEq] ++ witsT w (o.bags L eqE eqN eqO o')))

/-- A commute question's six internal steps, each run from the one before it: order A (`a1`, then `a2`), the
canonical other order (`b1`, then `b2`) and the actual one (`d1`, then `d2`); with the codes' condition of `apply`
and of the two own kinds. -/
structure CommuteSteps (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  a1 : Encoded (OwnKindStep L v (shapes v))
  a2 : Encoded (OwnKindStep L v (shapes v))
  b1 : Encoded (OwnKindStep L v (shapes v))
  b2 : Encoded (OwnKindStep L v (shapes v))
  d1 : Encoded (OwnKindStep L v (shapes v))
  d2 : Encoded (OwnKindStep L v (shapes v))
  codes : TTerm .bool

/-- The internal step of the own kind at place `k` for the effect term `eff`, from the given terms. -/
def commuteStep (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (now : TTerm .int)
    (t : StepTerms L v (shapes v)) (eff : TTerm (.dt senv.dE)) (k : OwnPlace L v.event) : Except EncodeGap (Encoded (OwnKindStep L v (shapes v))) :=
  encodeOwnKind L T P v (shapes v) senv (L.effectsOf v.event).length apply t.done.records now t.fresh t.done.nextId
    t.done.queued eff t.done.tables k (L.ownsOf v.event)[k] (List.getElem_mem k.2)

/-- The step terms of the symbolic state `S` with the fresh counter `fresh`, before any internal step. -/
def commuteStart (S : SymState L v (shapes v)) (fresh : TTerm .int) : StepTerms L v (shapes v) :=
  ⟨tt, ⟨S.records, S.machines, S.nextId, [], [], .int 0, []⟩, fresh⟩

/-- The commute target `k1`, `k2`'s six internal steps from the symbolic state `S`, with the effects `e1` and `e2`:
order A (`e1` then `e2`), the canonical other order (`e2` at the next counter, then `e1` at the current one) and the
actual other order (`e2` then `e1`, each at the counter it gets). -/
def commuteSteps (S : SymState L v (shapes v)) (e1 e2 : TTerm (.dt senv.dE)) (k1 k2 : OwnPlace L v.event) : Except EncodeGap (CommuteSteps L v (shapes v)) := do
  let (apply, ca) ← v.apply.code L
  let step := commuteStep L T P v senv apply S.now
  let a1 ← step (commuteStart L v S S.fresh) e1 k1
  let a2 ← step a1.out.terms e2 k2
  let b1 ← step (commuteStart L v S (.add S.fresh (.int 1))) e2 k2
  let b2 ← step { b1.out.terms with fresh := S.fresh } e1 k1
  let d1 ← step (commuteStart L v S S.fresh) e2 k2
  let d2 ← step d1.out.terms e1 k1
  pure ⟨a1, a2, b1, b2, d1, d2, allT [ca, ← ownCodesT L P v (L.ownsOf v.event)[k1], ← ownCodesT L P v (L.ownsOf v.event)[k2]]⟩

/-- A commute target's question from its six internal steps. The other order ends the same as A where A's result
matches the canonical order's or the actual order's with every counter kept and the wire ids matched one to one:
those are the two renamings of the two effects' counters (`Step.Same`), the actual order standing for the canonical
one with the two counters swapped (`Step.actual_canon`). The six multiset comparisons read the index variables from
`w` on: the first variable from `base` on that no slot they read reads, so a model's index values change no slot
(`codesOf_vars`). The steps read only the variables of their arguments, so `w` is `base` where `base` is past them. -/
def encodeCommute (S : SymState L v (shapes v)) (e1 e2 : TTerm (.dt senv.dE)) (k1 k2 : OwnPlace L v.event) (base : Nat) :
    Except EncodeGap CommuteOut := do
  let r ← commuteSteps L T P v senv S e1 e2 k1 k2
  let a1 := r.a1.out.terms
  let a2 := r.a2.out.terms
  let b1 := r.b1.out.terms
  let b2 := r.b2.out.terms
  let d1 := r.d1.out.terms
  let d2 := r.d2.out.terms
  let eqE ← eqFn L v.event
  let eqN ← eqFn L (pendingEntry (shapes v))
  let eqO ← ownEqT L v.event
  let bags := (a1.done.join a2.done).bags L eqE eqN eqO (b1.done.join b2.done) ++
    (a1.done.join a2.done).bags L eqE eqN eqO (d1.done.join d2.done)
  let w := max base (TTerm.varBoundsC (bags.flatMap fun b => slotParts b.left ++ slotParts b.right) {}).1
  let sameC ← sameT L v w eqE eqN eqO (a1.done.join a2.done) (b1.done.join b2.done)
  let sameD ← sameT L v (w + 3) eqE eqN eqO (a1.done.join a2.done) (d1.done.join d2.done)
  let agree := TTerm.or (.and a2.fault b2.fault) (.and (.not a2.fault)
    (.or (.and (.not b2.fault) sameC) (allT [r.d1.cond, r.d2.cond, .not d1.fault, .not d2.fault, sameD])))
  let viol := TTerm.and (.not a1.fault) (.or (.and b1.fault (.not a2.fault)) (.and (.not b1.fault) (.not agree)))
  pure ⟨viol, allT [r.a1.cond, r.b1.cond, .ite a1.fault tt r.a2.cond, .ite b1.fault tt r.b2.cond, r.d1.cond,
    .ite d1.fault tt r.d2.cond], r.codes, bags, w⟩

mutual
/-- That a value of type `t`, coded by `z`, is what the pattern says (`SPat.Fits`). -/
def patT : SPat → (t : Ty) → TTerm (L.sort t) → TTerm .bool
  | .int n, .int, z => .eq z (.int n)
  | .ctor k fs, .adt i a vs, z => match L.find? (.adt i a vs) with
    | some _ => if h : k < vs.length then
        .and (.is (L.dtOf (.adt i a vs)) k z) (patsT fs (vs.get ⟨k, h⟩) (L.dtOf (.adt i a vs)) k 0 z)
      else .bool false
    | none => .bool true
  | _, _, _ => .bool true
/-- That fields `j` on of constructor `k` of datatype `d`, coded by `z`, are what the patterns say. -/
def patsT : List SPat → List Ty → (d k j : Nat) → TTerm (.dt d) → TTerm .bool
  | p :: ps, t :: ts, d, k, j, z => .and (patT p t (.sel d k j z)) (patsT ps ts d k (j + 1) z)
  | _, _, _, _, _, _ => .bool true
end

/-- The types of a commute question's state and effects: the state's, then the two effects. -/
def commuteTys : List Ty := stateTys v (shapes v) ++ [.dsl .effect [v.event], .dsl .effect [v.event]]

/-- The place of the first effect's variable, after the state's. -/
def commuteVar : Nat := stateWidth v

/-- The types of a commute question's variables when its index variables start at `w`: the state's and the effects',
then Int's up to the last index variable of its six multiset comparisons. -/
def commuteQTys (w : Nat) : List Ty := commuteTys v ++ List.replicate (w + 6 - (commuteVar v + 2)) .int

/-- That the effect of the own kind `k` at the variable `n` has an input its site sends (`sendPat`), where the site's
sends say more than anything. -/
def ownPat (k : OwnPlace L v.event) (n : Nat) : List (TTerm .bool) :=
  let key := (L.ownsOf v.event)[k]
  let p := sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) key.answer.site
  if p ≠ .any ∧ key.input.isData = true then [patT L p key.input (.sel senv.dE (L.ownCtor v.event k) 0 (.var n))]
  else []

/-- A commute target's two questions, over a well-formed state within the written bounds whose names, its pending
requests' included, are below its counter (`Step.StateSupp`, on which the actual other order stands for the canonical one
with the two counters swapped, `Step.actual_canon`) and pending ids below its next id, and well-formed effects of the two kinds whose names are below the counter too: the
bound question, whether the codes' condition or a step reached leaves the slots or a written bound; and the target
question, whether the two orders do not commute where everything fits and each effect has an input its site sends
(`ownPat`). A target with a kind the
program never builds (`ownFound`) asserts false: no effect of it exists, so both questions are unsat and no model of
an effect that does not decode is asked for. -/
def commuteQuestions (coded : StateCoded L v) (k1 k2 : OwnPlace L v.event) :
    Except EncodeGap (TypedScript × TypedScript) := do
  let S : SymState L v (shapes v) := SymState.vars (L := L) 0
  let n := commuteVar v
  let o ← encodeCommute L T P v senv S (.var n) (.var (n + 1)) k1 k2 (n + 2)
  let ctx := stateContext coded
  let tests := [TTerm.is senv.dE (L.ownCtor v.event k1) (.var n), .is senv.dE (L.ownCtor v.event k2) (.var (n + 1))]
  let w1 ← need (lacksDatas (L.ownsOf v.event)[k1].fields) (ownWf L v.event senv.dE k1 (.var n))
  let w2 ← need (lacksDatas (L.ownsOf v.event)[k2].fields) (ownWf L v.event senv.dE k2 (.var (n + 1)))
  let n1 ← need (lacksDatas (L.ownsOf v.event)[k1].fields) (ownNames L v.event senv.dE k1 S.fresh (.var n))
  let n2 ← need (lacksDatas (L.ownsOf v.event)[k2].fields) (ownNames L v.event senv.dE k2 S.fresh (.var (n + 1)))
  let np ← need (.layout (.type (pendingTable (shapes v)))) (namesPendingT L (shapes v) S.fresh S.pending)
  let vars ← (commuteQTys v o.w).mapM fun ty => need (lacks ty) (L.srt? ty)
  let dts ← need (.layout (.type v.records)) L.datatypes?
  let found := if ownFound P L v.event k1 && ownFound P L v.event k2 then [] else [TTerm.bool false]
  let script (asserts : List (TTerm .bool)) : TypedScript :=
    ⟨dts, commuteQTys v o.w, vars, [ctx.wf, ctx.below, ctx.names] ++ tests ++ [w1, w2, n1, n2, np] ++ found ++
      asking [boundsT L S.records S.machines], asserts⟩
  pure (script [TTerm.or (.not o.codes) (.not o.cond)],
    script ([o.codes, o.cond, o.viol] ++ ownPat L P v senv k1 n ++ ownPat L P v senv k2 (n + 1)))

/-- Whether no input kind's step can have an effect of the own kind `k1` and another of `k2` waiting together
(`coQueued`): kinds no kind's cascade can queue both of, and kinds whose effects one step starts in different runs of
the code, or at most once. No step runs two such effects in either order, so the target needs no target question
(`CommuteOk`). -/
def Layout.alone (k1 k2 : OwnPlace L v.event) : Bool :=
  !coQueued P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) (L.ownsOf v.event)[k1].answer.site
    (L.ownsOf v.event)[k2].answer.site

/-- Which of a commute target's two questions a line asks. -/
inductive CommuteAsk where
  /-- Neither: no step has the two kinds waiting together, and neither is the other's kind (`CommuteOk`). -/
  | none
  /-- Only the bound question, which bounds a single effect's step: no step has two effects of the kind waiting. -/
  | bound
  | both
deriving DecidableEq

/-- The questions the commute target `k1`, `k2` gets (`CommuteOk`). -/
def Layout.commuteAsk (k1 k2 : OwnPlace L v.event) : CommuteAsk :=
  if L.alone P v senv k1 k2 then
    if (L.ownsOf v.event)[k1].answer.site = (L.ownsOf v.event)[k2].answer.site then .bound else .none
  else .both

/-- The data value of type `t` an SMT value codes. -/
def readData (t : Ty) (z : Val) : Option t.den0 :=
  if h : t.isData = true then (decodeV L t z).map (Ty.down t h) else none

/-- The own effect of the `k`-th own kind that a model's value codes: the kind's command or query with the input its
fields code, answered by the program's site the kind names with the captured values its last field codes. -/
def decodeOwn (k : OwnPlace L v.event) (z : Val) : Option (OwnEffectV v.event) := do
  let .ctor _ i vals := z | none
  if i ≠ L.ownCtor v.event k then none
  match (L.ownsOf v.event)[k], vals with
  | .command _ name c j rj a, [vi, va] =>
    let ⟨Γ, site⟩ ← siteFor P (Ty.fn [Ty.result Ty.nil rj] (.list v.event)) a
    pure (.command name c j rj (← readData L j vi) (site.fn (← readData L (.tuple Γ) va)))
  | .query _ name c j o a, [vi, va] =>
    let ⟨Γ, site⟩ ← siteFor P (Ty.fn [o] (.list v.event)) a
    pure (.query name c j o (← readData L j vi) (site.fn (← readData L (.tuple Γ) va)))
  | _, _ => none

end

section
variable {M : Model} {L : Layout}

theorem relAlts_of_inj (d : Nat) : (k : Nat) → {vs : List (List Ty)} → (v : Fin vs.length) →
    (y : Ty.dens (vs.get v)) → (w : Val) → RelAlts L d k vs (Alts.inj v y) w →
    ∃ vals, w = .ctor d (k + v.val) vals ∧ RelVs L (vs.get v) y vals
  | _, _ :: _, ⟨0, _⟩, _, _, ⟨vals, e, h⟩ => ⟨vals, e, h⟩
  | k, _ :: _, ⟨j + 1, hj⟩, y, w, h => by
    obtain ⟨vals, e, hv⟩ := relAlts_of_inj d (k + 1) (vs := _) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ y w h
    exact ⟨vals, by rw [e]; congr 1; simp only; omega, hv⟩

mutual
/-- A coded value that is what the pattern says satisfies the pattern's term. -/
theorem patT_holds : (p : SPat) → (t : Ty) → (x : t.den) → (z : TTerm (L.sort t)) → RelV L t x (z.denote M) →
    p.Fits t x → Holds M (patT L p t z)
  | .int n, .int, x, z, hr, hf => by
    have hr' : z.denote M = .int x := hr
    have hf' : x = n := hf
    subst hf'
    simp [patT, Holds, TTerm.denote, hr', Val.toBool, BEq.beq, Val.beq]
    rfl
  | .ctor k fs, .adt i a vs, x, z, hr, hf => by
    obtain ⟨d, nn, hd, hra⟩ := hr
    obtain ⟨w, y, rfl, hk, hfs⟩ := hf
    obtain ⟨vals, hz, hrs⟩ := relAlts_of_inj d 0 w y _ hra
    subst hk
    simp only [Nat.zero_add] at hz
    have he := Layout.dtOf_eq hd
    simp only [patT, hd, holds_and, w.isLt, ↓reduceDIte]
    refine ⟨by simp [Holds, TTerm.denote, hz, he, Val.toBool], ?_⟩
    exact patsT_holds fs (vs.get w) y _ w.val 0 z vals (hz.trans (by rw [he])) (by simpa using hrs) hfs
  | .any, _, _, _, _, _ => by simp [patT, Holds, TTerm.denote, Val.toBool]
  | .int _, .str, _, _, _, _ | .int _, .list _, _, _, _, _ | .int _, .bag _, _, _, _, _
  | .int _, .tuple _, _, _, _, _ | .int _, .fn .., _, _, _, _ | .int _, .adt .., _, _, _, _
  | .int _, .table .., _, _, _, _ | .int _, .dsl .., _, _, _, _ | .int _, .param _, _, _, _, _
  | .int _, .point _, _, _, _, _ | .int _, .id, _, _, _, _ | .int _, .span, _, _, _, _ | .ctor .., .span, _, _, _, _
  | .ctor .., .int, _, _, _, _ | .ctor .., .str, _, _, _, _ | .ctor .., .list _, _, _, _, _
  | .ctor .., .bag _, _, _, _, _ | .ctor .., .tuple _, _, _, _, _ | .ctor .., .fn .., _, _, _, _
  | .ctor .., .bool, _, _, _, _ | .ctor .., .table .., _, _, _, _ | .ctor .., .dsl .., _, _, _, _
  | .ctor .., .param _, _, _, _, _ | .ctor .., .point _, _, _, _, _ | .ctor .., .id, _, _, _, _ | .int _, .bool, _, _, _, _ => by
    simp [patT, Holds, TTerm.denote, Val.toBool]
theorem patsT_holds : (ps : List SPat) → (ts : List Ty) → (xs : Ty.dens ts) → (d k j : Nat) → (z : TTerm (.dt d)) →
    (vals : List Val) → z.denote M = .ctor d k vals → RelVs L ts xs (vals.drop j) → SPat.Fitss ps ts xs →
    Holds M (patsT L ps ts d k j z)
  | p :: ps, t :: ts, (x, xs), d, k, j, z, vals, hz, hr, hf => by
    obtain ⟨w, ws, hw, hrw, hrs⟩ := hr
    have hj : vals[j]? = some w := by rw [← List.head?_drop, hw]; rfl
    have hsel : (TTerm.sel (s := L.sort t) d k j z).denote M = w := by
      simp [TTerm.denote, hz, hj]
    simp only [patsT, holds_and]
    refine ⟨patT_holds p t x _ (by rw [hsel]; exact hrw) hf.1, patsT_holds ps ts xs d k (j + 1) z vals hz ?_ hf.2⟩
    rw [← List.drop_drop, hw]
    simpa using hrs
  | [], _, _, _, _, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, _, _ => by
    simp [patsT, Holds, TTerm.denote, Val.toBool]
end

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV} {coded : StateCoded L v}

/-- What `commuteSteps` built: `apply`'s code, each step its own kind's from the step before, and the two kinds' codes'
conditions. -/
theorem commuteSteps_ok {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {S : SymState L v (shapes v)} {e1 e2 : TTerm (.dt senv.dE)} {k1 k2 : OwnPlace L v.event} {r : CommuteSteps L v (shapes v)}
    (h : commuteSteps L T P v senv S e1 e2 k1 k2 = .ok r) :
    ∃ apply ca x1 x2, v.apply.code L = .ok (apply, ca) ∧
      commuteStep L T P v senv apply S.now (commuteStart L v S S.fresh) e1 k1 = .ok r.a1 ∧
      commuteStep L T P v senv apply S.now r.a1.out.terms e2 k2 = .ok r.a2 ∧
      commuteStep L T P v senv apply S.now (commuteStart L v S (.add S.fresh (.int 1))) e2 k2 = .ok r.b1 ∧
      commuteStep L T P v senv apply S.now { r.b1.out.terms with fresh := S.fresh } e1 k1 = .ok r.b2 ∧
      commuteStep L T P v senv apply S.now (commuteStart L v S S.fresh) e2 k2 = .ok r.d1 ∧
      commuteStep L T P v senv apply S.now r.d1.out.terms e1 k1 = .ok r.d2 ∧
      ownCodesT L P v (L.ownsOf v.event)[k1] = .ok x1 ∧ ownCodesT L P v (L.ownsOf v.event)[k2] = .ok x2 ∧
      r.codes = allT [ca, x1, x2] := by
  obtain ⟨⟨apply, ca⟩, happ, h⟩ := bind_ok.1 h
  obtain ⟨_, h1, h⟩ := bind_ok.1 h
  obtain ⟨_, h2, h⟩ := bind_ok.1 h
  obtain ⟨_, h3, h⟩ := bind_ok.1 h
  obtain ⟨_, h4, h⟩ := bind_ok.1 h
  obtain ⟨_, h5, h⟩ := bind_ok.1 h
  obtain ⟨_, h6, h⟩ := bind_ok.1 h
  obtain ⟨x1, hx1, h⟩ := bind_ok.1 h
  obtain ⟨x2, hx2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨apply, ca, x1, x2, happ, h1, h2, h3, h4, h5, h6, hx1, hx2, rfl⟩


/-- The fields of an own kind's variant that codes an own effect code data of the kind's field types. -/
theorem ownFields_rel {e : Ty} {key : OwnKey} {x : OwnEffectV e} {vals : List Val} (hh : key.Holds L x vals) :
    Forall2 (fun t z => ∃ y, RelD L t y z) key.fields vals := by
  cases key with
  | command e' name c i j a =>
    cases x with
    | query => exact hh.elim
    | command name' c' i' j' value onAnswer =>
      obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
      have hv : ∃ y, RelD L (.tuple onAnswer.Γ) y va := ⟨_, hcap⟩
      rw [hΓ] at hv
      exact ⟨⟨_, hi⟩, hv, trivial⟩
  | query e' name c i o a =>
    cases x with
    | command => exact hh.elim
    | query name' c' i' o' value onAnswer =>
      obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
      have hv : ∃ y, RelD L (.tuple onAnswer.Γ) y va := ⟨_, hcap⟩
      rw [hΓ] at hv
      exact ⟨⟨_, hi⟩, hv, trivial⟩

/-- A model's value of an own kind's variant that codes an own effect has well-formed fields (`ownWf`), so a commute
question's context, which asserts them, holds at every two effects a step can queue. The fields are comparable
in a sorted layout, which is what decoding a table's keys needs. -/
theorem ownWf_holds (hL : SortedLayout L) {d n : Nat} (hd : L.find? (.dsl .effect [v.event]) = some (d, n)) {k : OwnPlace L v.event}
    {x : OwnEffectV v.event} {i : Nat} (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars i))
    (ht : Holds M (.is d (L.ownCtor v.event k) (.var i))) {c : TTerm .bool}
    (hw : ownWf L v.event d k (.var i) = some c) : Holds M c := by
  obtain ⟨d', n', hd', hr⟩ := hx
  rw [hd] at hd'
  cases hd'
  obtain ⟨k0, key, vals, hk0, hz, hh⟩ := hr
  have hk : k0 = k.val := by
    simp [Holds, TTerm.denote, hz, Val.toBool, Layout.ownCtor] at ht
    omega
  subst hk
  have hkey : (L.ownsOf v.event)[k] = key := by
    rw [List.getElem?_eq_getElem k.isLt] at hk0; exact Option.some.inj hk0
  have hcmp := hL.ownsComparable (hkey ▸ List.getElem_mem k.isLt)
  unfold ownWf at hw
  rw [hkey] at hw
  obtain ⟨cs, hcs, rfl⟩ := map_some.1 hw
  rw [holds_allT]
  intro c' hc'
  obtain ⟨⟨t, j⟩, hmem, hcj⟩ := forall2_mem_right (mapM_forall2 hcs) c' hc'
  have hj : key.fields[j]? = some t := List.mem_zipIdx_iff_getElem?.1 hmem
  obtain ⟨z, hzj, y, hy⟩ := forall2_getElem? (ownFields_rel hh) hj
  have htc : t.comparable = true := hcmp t (List.mem_of_getElem? hj)
  have hden : (TTerm.sel (s := L.sort t) d (L.ownCtor v.event k) j (.var i)).denote M = z := by
    simp [TTerm.denote, hz, hzj, Layout.ownCtor]
  obtain ⟨y', hy', -⟩ := decode_of_relV htc (relD_up t (Ty.isData_of_comparable t htc) y z hy)
  exact wfT_of_decodeV hcj (by rw [hden]; exact hy')

/-- The fields of an own kind's variant that codes an own effect related to itself by `P` code data related to itself
by `P`. -/
theorem ownFields_self {e : Ty} {key : OwnKey} {x : OwnEffectV e} {vals : List Val} {P : ValRen}
    (hh : key.Holds L x vals) (hb : OwnEffectV.Rel P x x) :
    Forall2 (fun t z => ∃ y, RelD L t y z ∧ Ty.rel0 P t y y) key.fields vals := by
  cases key with
  | command e' name c i j a =>
    cases x with
    | query => exact hh.elim
    | command name' c' i' j' value onAnswer =>
      have hself : Ty.rel0 P i' value value ∧ Fun.Rel P onAnswer onAnswer := by
        cases hb with | command _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
      obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
      have hv : ∃ y, RelD L (.tuple onAnswer.Γ) y va ∧ Ty.rel0 P (.tuple onAnswer.Γ) y y :=
        ⟨_, hcap, hself.2.self_env⟩
      rw [hΓ] at hv
      exact ⟨⟨_, hi, hself.1⟩, hv, trivial⟩
  | query e' name c i o a =>
    cases x with
    | command => exact hh.elim
    | query name' c' i' o' value onAnswer =>
      have hself : Ty.rel0 P i' value value ∧ Fun.Rel P onAnswer onAnswer := by
        cases hb with | query _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
      obtain ⟨-, rfl, rfl, -, -, hΓ, vi, va, rfl, hi, hcap⟩ := hh
      have hv : ∃ y, RelD L (.tuple onAnswer.Γ) y va ∧ Ty.rel0 P (.tuple onAnswer.Γ) y y :=
        ⟨_, hcap, hself.2.self_env⟩
      rw [hΓ] at hv
      exact ⟨⟨_, hi, hself.1⟩, hv, trivial⟩

/-- A model's value of an own kind's variant that codes an own effect whose names are below `N` makes the effect's
names term (`ownNames`) hold. -/
theorem ownNames_holds (hL : SortedLayout L) {d n : Nat} (hd : L.find? (.dsl .effect [v.event]) = some (d, n))
    {k : OwnPlace L v.event} {x : OwnEffectV v.event} {i : Nat} (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars i))
    (ht : Holds M (.is d (L.ownCtor v.event k) (.var i))) {N : Nat} {nt : TTerm .int} (hN : nt.denote M = .int (N : Int))
    (hb : OwnEffectV.Rel (PartialBijection.below N) x x) {c : TTerm .bool} (hw : ownNames L v.event d k nt (.var i) = some c) :
    Holds M c := by
  obtain ⟨d', n', hd', hr⟩ := hx
  rw [hd] at hd'
  cases hd'
  obtain ⟨k0, key, vals, hk0, hz, hh⟩ := hr
  have hk : k0 = k.val := by
    simp [Holds, TTerm.denote, hz, Val.toBool, Layout.ownCtor] at ht
    omega
  subst hk
  have hkey : (L.ownsOf v.event)[k] = key := by
    rw [List.getElem?_eq_getElem k.isLt] at hk0; exact Option.some.inj hk0
  have hcmp := hL.ownsComparable (hkey ▸ List.getElem_mem k.isLt)
  unfold ownNames at hw
  rw [hkey] at hw
  obtain ⟨cs, hcs, rfl⟩ := map_some.1 hw
  rw [holds_allT]
  intro c' hc'
  obtain ⟨⟨t, j⟩, hmem, hcj⟩ := forall2_mem_right (mapM_forall2 hcs) c' hc'
  have hj : key.fields[j]? = some t := List.mem_zipIdx_iff_getElem?.1 hmem
  obtain ⟨z, hzj, y, hy, hyy⟩ := forall2_getElem? (ownFields_self hh hb) hj
  have htc : t.comparable = true := hcmp t (List.mem_of_getElem? hj)
  have hden : (TTerm.sel (s := L.sort t) d (L.ownCtor v.event k) j (.var i)).denote M = z := by
    simp [TTerm.denote, hz, hzj, Layout.ownCtor]
  exact (names_rel0 hN htc hcj (by rw [hden]; exact relD_up t (Ty.isData_of_comparable t htc) y z hy)).2 hyy

/-- An effect that reaches `P` and is coded at an own kind's variant has a kind the program builds. -/
theorem ownFound_of_reach {P : List AnySite} {d n : Nat} (hd : L.find? (.dsl .effect [v.event]) = some (d, n))
    {k : OwnPlace L v.event} {x : OwnEffectV v.event} {i : Nat}
    (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars i)) (ht : Holds M (.is d (L.ownCtor v.event k) (.var i)))
    (hr : x.Reach P) : ownFound P L v.event k = true := by
  obtain ⟨d', n', hd', hrel⟩ := hx
  rw [hd] at hd'
  cases hd'
  obtain ⟨k0, key, vals, hk0, hz, hh⟩ := hrel
  have hk : k0 = k.val := by
    simp [Holds, TTerm.denote, hz, Val.toBool, Layout.ownCtor] at ht
    omega
  subst hk
  have hkey : (L.ownsOf v.event)[k] = key := by
    rw [List.getElem?_eq_getElem k.isLt] at hk0; exact Option.some.inj hk0
  unfold ownFound
  rw [hkey]
  cases key <;> cases x <;> simp only [OwnKey.Holds] at hh
  · obtain ⟨-, -, -, rfl, hs, hΓ, -⟩ := hh
    exact Option.ne_none_iff_isSome.1 (siteFor_reach hr.1 hs hΓ)
  · obtain ⟨-, -, -, rfl, hs, hΓ, -⟩ := hh
    exact Option.ne_none_iff_isSome.1 (siteFor_reach hr.1 hs hΓ)

/-- The variant test of an own kind's place and an effect's code give the kind's facts of the effect. -/
theorem own_key {x : OwnEffectV v.event} {senv : ServiceEnv L v (shapes v)} {z : Val}
    (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) z) {k : OwnPlace L v.event} {t : TTerm (.dt senv.dE)}
    (ht : Holds M (.is senv.dE (L.ownCtor v.event k) t)) (hz : t.denote M = z) :
    ∃ vals, z = .ctor senv.dE (L.ownCtor v.event k) vals ∧ (L.ownsOf v.event)[k].Holds L x vals := by
  have hx' : EffRel L (EffectV.own x) z := hx
  obtain ⟨d, nn, hd, hx'⟩ := hx'
  cases (Prod.mk.inj (Option.some.inj (senv.hE.symm.trans hd))).1
  obtain ⟨k', key', vals, hk', rfl, hh⟩ := hx'
  simp only [Holds, TTerm.denote, hz, Val.toBool, beq_self_eq_true, Bool.true_and, beq_iff_eq] at ht
  simp only [Layout.ownCtor] at ht ⊢
  have hk : k' = k := by omega
  subst hk
  rw [List.getElem?_eq_getElem k.isLt] at hk'
  cases hk'
  exact ⟨vals, rfl, hh⟩

/-- Instance tables compared equal hold the same instances, read as multisets. -/
theorem machines_of_eq : (ms : List (MachineV v.records v.event)) →
    (∀ m ∈ ms, m.key.comparable = true ∧ m.state.comparable = true) →
    {xs ys : PerMachine (fun m => TTerm (L.sort m.table)) ms} → {sa sb : Step.Machines ms} → MachinesRel M L T ms xs sa →
    MachinesRel M L T ms ys sb → {c : TTerm .bool} → tablesEqT L ms xs ys = .ok c → Holds M c →
    Step.Machines.Rel ValRen.refl sa sb
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _ => trivial
  | m :: ms, hc, .cons x xs, .cons y ys, .cons ia sa, .cons ib sb, ⟨⟨ta, hta, hia⟩, ha⟩, ⟨⟨tb, htb, hib⟩, hb⟩, c, h,
      hh => by
    subst hia hib
    obtain ⟨f, hf, h⟩ := bind_ok.1 h
    obtain ⟨c', hc', h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    rw [holds_and] at hh
    have hm := hc m (List.mem_cons_self ..)
    have htc : m.table.comparable = true := by
      simp only [MachineV.table, Ty.comparable, Bool.and_eq_true]
      exact ⟨hm.1, hm.2⟩
    exact ⟨insts_of_table (rel0_of_eqFn (a := x) (b := y) m.table_data htc hta htb hf hh.1),
      machines_of_eq ms (fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')) ha hb hc' hh.2⟩

theorem fault_true {t : TTerm .bool} {o : Option Fault} (h : t.denote M = .bool o.isSome) : Holds M t ↔ o.isSome := by
  simp [Holds, h, Val.toBool]

/-- What the multiset comparisons at the index variables from `w` on say of the slots they read, at a model whose
index values the proof picked (`commute_sound`): where each comparison holds and its item equality reads the items'
codes as its `same` does, every item occurs as often in one run as in the other, by `same`. -/
def WitsOk (M : Model) (w : Nat) (bags : List CmpBag) : Prop :=
  ∀ i b, bags[i]? = some b → ItemsEq M b.eq b.same (codesOf M (b.left ++ b.right)) →
    Holds M (witT (.var (w + i)) b) → ∀ y ∈ codesOf M b.left ++ codesOf M b.right,
      countBy b.same y (codesOf M b.left) = countBy b.same y (codesOf M b.right)

theorem WitsOk.left {M : Model} {w : Nat} {B C : List CmpBag} (h : WitsOk M w (B ++ C)) :
    WitsOk M w B := fun i b hb hI hh =>
  h i b (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb) hI hh

theorem WitsOk.right {M : Model} {w : Nat} {B C : List CmpBag} (h : WitsOk M w (B ++ C)) :
    WitsOk M (w + B.length) C := fun i b hb hI hh =>
  h (B.length + i) b (by rw [List.getElem?_append_right (by omega)]; simpa using hb) hI
    (by rw [← Nat.add_assoc]; exact hh)

/-- Two runs from `a0` whose results `sameT` finds the same, where its multiset comparisons say what they compare
(`WitsOk`), end related with every counter kept and the wire ids they sent matched one to one, every wire id below
`a0`'s next one kept. -/
theorem rel_of_runs {P : List AnySite} (chk : Checked P T v) {a0 A X : Step.Acc v}
    (h0 : Step.Acc.Rel ⟨ValRen.refl, PartialBijection.refl⟩ a0 a0) {oA oX : EventsOut L v (shapes v)} {fA fX : TTerm .int}
    (hA : AccRel M L T (shapes v) a0 oA fA 0 (.ok A)) (hX : AccRel M L T (shapes v) a0 oX fX 0 (.ok X))
    {w : Nat} {eqE : EqT (L.sort v.event)} {eqN : EqT (L.sort (pendingEntry (shapes v)))}
    {eqO : EqT (L.sort (.dsl .effect [v.event]))} (heqE : eqFn L v.event = .ok eqE)
    (heqN : eqFn L (pendingEntry (shapes v)) = .ok eqN) (heqO : ownEqT L v.event = .ok eqO) {c : TTerm .bool}
    (hc : sameT L v w eqE eqN eqO oA oX = .ok c) (hs : Holds M c) (hw : WitsOk M w (oA.bags L eqE eqN eqO oX))
    (hqA : Step.QueueOk P A) (hqX : Step.QueueOk P X) :
    ∃ W : PartialBijection, (∀ i < a0.state.nextId, W.rel i i) ∧ Step.Acc.Rel ⟨ValRen.refl, W⟩ A X ∧
      A.state.nextId = X.state.nextId ∧ a0.state.nextId ≤ A.state.nextId := by
  obtain ⟨recEq, hrecEq, hc⟩ := bind_ok.1 hc
  obtain ⟨tabEq, htabEq, hc⟩ := bind_ok.1 hc
  cases pure_ok.1 hc
  have hwit : ∀ i b, (oA.bags L eqE eqN eqO oX)[i]? = some b → Holds M (witT (.var (w + i)) b) := fun i b hb =>
    (holds_allT _).1 hs _ (List.mem_append_right _ (List.mem_map.2 ⟨(b, i), List.mem_zipIdx_iff_getElem?.2 hb, rfl⟩))
  simp only [holds_allT, List.cons_append, List.mem_cons, forall_eq_or_imp] at hs
  obtain ⟨hrq, htq, -⟩ := hs
  obtain ⟨recsA, msA, frA, evsA, effsA, osA, hWA, hrA, hmA, -, -, hNA, -, hOA, hevA⟩ := hA
  obtain ⟨recsX, msX, frX, evsX, effsX, osX, hWX, hrX, hmX, -, -, hNX, -, hOX, hevX⟩ := hX
  have hcE : v.event.comparable = true :=
    comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.2.1.1
  have hcN : (pendingEntry (shapes v)).comparable = true :=
    comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.1
  have hev := hw 0 _ rfl (itemsEq_data hcE (eqFn_ok _ heqE) (events_codes hevA hevX)) (hwit 0 _ rfl)
  have hnews := hw 1 _ rfl (itemsEq_data hcN (eqFn_ok _ heqN) (news_codes hNA hNX)) (hwit 1 _ rfl)
  have hown := hw 2 _ rfl (itemsEq_own heqO (owns_codes hOA hOX)) (hwit 2 _ rfl)
  obtain ⟨psA, psX, hwA, hwX, hP⟩ := news_multi hcN hNA hNX hnews
  cases Except.ok.inj (hWA psA hwA)
  cases Except.ok.inj (hWX psX hwX)
  obtain ⟨⟨-, -, hp, -⟩, hev0, hout, hown0⟩ := h0
  have hlen : psA.length = psX.length := by
    obtain ⟨zs, hz, hzp⟩ := hP
    rw [forall2_length hz, hzp.length_eq]
  have hrange {ps : List (Step.Pending v.event)} (h : ps.map (·.id) = List.range' a0.state.nextId ps.length) :
      ∀ p ∈ ps, a0.state.nextId ≤ p.id ∧ p.id < a0.state.nextId + ps.length := fun p hp => by
    have := List.mem_map_of_mem (f := (·.id)) hp
    rw [h, List.mem_range'_1] at this
    exact this
  have hidA := writes_ids_range hwA
  have hidX := writes_ids_range hwX
  obtain ⟨W, hfix, -, hPW⟩ := wire_match (n0 := a0.state.nextId) hP (by rw [hidA]; exact List.nodup_range')
    (by rw [hidX]; exact List.nodup_range') (fun p hp => (hrange hidA p hp).1) (fun p hp => (hrange hidX p hp).1)
  have hpend : Multi (Step.Pending.Rel ⟨ValRen.refl, W⟩) a0.state.pending a0.state.pending :=
    hp.imp_mem fun p hp' q _ h => ⟨by have e : p.id = q.id := h.1; rw [← e]; exact hfix _ (a0.state.pending_lt p hp'), h.2⟩
  have houts : Multi (Step.OutLine.Rel ⟨ValRen.refl, W⟩) a0.out a0.out :=
    hout.imp_mem fun o ho' o' _ h => ⟨by have e : o.id = o'.id := h.1; rw [← e]; exact hfix _ (a0.out_lt o ho'), h.2⟩
  refine ⟨W, hfix, ⟨⟨rel0_of_eqFn v.records_data chk.recordsComparable hrA hrX hrecEq hrq,
    machines_of_eq v.machines chk.machinesComparable hmA hmX htabEq htq, hpend.append hPW, PartialBijection.point_of_eq rfl⟩,
    hev0.append (events_multi hcE hevA hevX hev), houts.append (hPW.map fun _ _ h => Step.Pending.rel_line h),
    hown0.append (owns_multi chk.sites (ownEqT_fields heqO) hOA hOX hown (fun x hx => hqA x (List.mem_append_right _ hx))
      (fun x hx => hqX x (List.mem_append_right _ hx)))⟩, by simp [hlen], Nat.le_add_right _ _⟩

/-- An own kind's internal step whose condition holds: its fault term holds exactly when the step faults. -/
theorem fault_iff_of_encode {shs : List (PendingShape v.event)} {a : Step.Acc v} {x : OwnEffectV v.event}
    {ko : OwnKindOut L v shs} {st : StepTerms L v shs} {c : TTerm .bool} {q0 : Nat}
    (he : Holds M c → st.fault.denote M = .bool (ko.fault? M).isSome ∧
      match ko.fault? M with
      | some f => Step.runOwn T a x = .error f
      | none => AccRel M L T shs a st.done st.fresh q0 (Step.runOwn T a x))
    (hc : Holds M c) : Holds M st.fault ↔ ∃ g, Step.runOwn T a x = .error g := by
  obtain ⟨h1, h2⟩ := he hc
  revert h2
  cases hk : ko.fault? M with
  | some g => intro h2; exact ⟨fun _ => ⟨g, h2⟩, fun _ => by rw [fault_true h1, hk]; rfl⟩
  | none =>
    intro h2
    refine ⟨fun h => by rw [fault_true h1, hk] at h; simp at h, fun ⟨g, hg⟩ => ?_⟩
    obtain ⟨_, h3⟩ := h2.ok
    rw [h3] at hg
    cases hg

/-- An own kind's internal step whose condition holds and whose fault term does not runs as its terms say. -/
theorem acc_of_encode {shs : List (PendingShape v.event)} {a : Step.Acc v} {x : OwnEffectV v.event}
    {ko : OwnKindOut L v shs} {st : StepTerms L v shs} {c : TTerm .bool} {q0 : Nat}
    (he : Holds M c → st.fault.denote M = .bool (ko.fault? M).isSome ∧
      match ko.fault? M with
      | some f => Step.runOwn T a x = .error f
      | none => AccRel M L T shs a st.done st.fresh q0 (Step.runOwn T a x))
    (hc : Holds M c) (hf : ¬ Holds M st.fault) : AccRel M L T shs a st.done st.fresh q0 (Step.runOwn T a x) := by
  obtain ⟨h1, h2⟩ := he hc
  revert h2
  cases hk : ko.fault? M with
  | some g => intro _; exact absurd (by rw [fault_true h1, hk]; rfl) hf
  | none => intro h2; exact h2

/-- A commute question's terms: where the codes' condition and the condition hold and the two orders are not reported as
not commuting, the two effects commute from every step in progress whose state the symbolic state denotes, whose
pending requests and own queue hold kept functions of `P`, and which, with the two effects, relates to itself under
every renaming keeping its counters (`Step.Commutes`). Where A's result matches the actual other order's, the
canonical order agrees with it (`Step.actual_canon`). -/
theorem commute_terms {P : List AnySite} (chk : Checked P T v) (hv : v.Equivariant)
    (senv : ServiceEnv L v (shapes v))
    {S : SymState L v (shapes v)} {a0 : Step.Acc v} (hR : StateRel M L T (shapes v) S a0.state) (hinv : Step.PendingInv P a0.state)
    (hqk : Step.QueueOk P a0) (hsa : Below Step.Acc.Self a0.state.fresh a0) {t1 t2 : TTerm (.dt senv.dE)} {x1 x2 : OwnEffectV v.event}
    (hb1 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh x1)
    (hb2 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh x2)
    (hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x1) (t1.denote M)) (hx2 : RelV L (.dsl .effect [v.event]) (EffectV.own x2) (t2.denote M))
    (hreach1 : x1.Reach P) (hreach2 : x2.Reach P)
    {k1 k2 : OwnPlace L v.event} (ht1 : Holds M (.is senv.dE (L.ownCtor v.event k1) t1))
    (ht2 : Holds M (.is senv.dE (L.ownCtor v.event k2) t2))
    {o : CommuteOut} {w : Nat} (henc : encodeCommute L T P v senv S t1 t2 k1 k2 w = .ok o)
    (hcodes : Holds M o.codes) (hcond : Holds M o.cond) (hviol : ¬ Holds M o.viol) (hw : WitsOk M o.w o.bags) :
    Step.Commutes T a0 x1 x2 := by
  have hac := (Step.actual_canon T hv hsa hb1 hb2).2
  obtain ⟨r, hr, henc⟩ := bind_ok.1 henc
  obtain ⟨apply, ca, y1, y2, happ, h1, h2, h3, h4, h5, h6, hq1, hq2, hrc⟩ := commuteSteps_ok hr
  obtain ⟨⟨⟨ko1, a1⟩, c1⟩, ⟨⟨ko2, a2⟩, c2⟩, ⟨⟨ko3, b1⟩, c3⟩, ⟨⟨ko4, b2⟩, c4⟩, ⟨⟨ko5, d1⟩, c5⟩, ⟨⟨ko6, d2⟩, c6⟩, codes⟩ := r
  dsimp only at h1 h2 h3 h4 h5 h6 hrc henc
  subst hrc
  obtain ⟨eqE, heqE, henc⟩ := bind_ok.1 henc
  obtain ⟨eqN, heqN, henc⟩ := bind_ok.1 henc
  obtain ⟨eqO, heqO, henc⟩ := bind_ok.1 henc
  obtain ⟨sameC, hsameC, henc⟩ := bind_ok.1 henc
  obtain ⟨sameD, hsameD, henc⟩ := bind_ok.1 henc
  obtain rfl := pure_ok.1 henc
  simp only [holds_allT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcodes hcond
  obtain ⟨hca, hy1, hy2⟩ := hcodes
  replace hy1 := (ownCodesT_exact hq1).1 hy1
  replace hy2 := (ownCodesT_exact hq2).1 hy2
  obtain ⟨hc1, hc3, hc2, hc4, -, -⟩ := hcond
  have hshs : ∀ sh ∈ shapes v, sh.InSites P := fun _ => shapes_inSites chk.reach
  obtain ⟨vals1, he1, hk1⟩ := own_key hx1 ht1 rfl
  obtain ⟨vals2, he2, hk2⟩ := own_key hx2 ht2 rfl
  have hq0 : (TTerm.int 0).denote M = .int ((0 : Nat) : Int) := rfl
  have hnowOf : ∀ {b : Step.Acc v}, b.state.now = a0.state.now → S.now.denote M = .int b.state.now := fun h => by
    rw [h]; exact hR.now
  have eA1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh hR.nextId hq0 hR.machines x1 hreach1 he1 hk1 h1 hy1
  have hfr1 : (TTerm.add S.fresh (.int 1)).denote M =
      .int (Int.ofNat (a0.withFresh (a0.state.fresh + 1)).state.fresh) := by
    simp only [TTerm.denote, hR.fresh, Val.toInt, Step.Acc.withFresh]; push_cast; rfl
  have eC1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) (a0.withFresh (a0.state.fresh + 1)) happ hca senv
    hR.records hR.now hfr1 hR.nextId hq0 hR.machines x2 hreach2 he2
    hk2 h3 hy2
  have h0 := (hsa PartialBijection.refl fun _ _ => rfl).1
  intro b hb
  have hfa1 : ¬ Holds M a1.fault := fun h => by
    obtain ⟨g, hg⟩ := (fault_iff_of_encode eA1.2 hc1).1 h
    rw [hb] at hg; cases hg
  have hc2' : Holds M c2 := by
    rw [holds_ite] at hc2
    simpa [Holds, show (a1.fault.denote M).toBool = false by simpa [Holds] using hfa1] using hc2
  have hA1 := acc_of_encode eA1.2 hc1 hfa1
  have hA1b : AccRel M L T (shapes v) a0 a1.done a1.fresh 0 (.ok b) := hb ▸ hA1
  obtain ⟨hbr, hbm, hbf, hbn, hbnow, osb, hbown, hbq, -⟩ := hA1b.ends
  have eA2 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) b happ hca senv hbr (hnowOf hbnow) hbf hbn hbq hbm x2 hreach2 he2 hk2 h2 hy2
  have hqb := Step.runOwn_queue T chk.sites chk.reach a0 hinv hqk x1 hb
  have hinvb := Step.runOwn_inv T chk.sites chk.reach a0 hinv x1 hb
  have hfb := Step.runOwn_fresh T hb
  have hv1 : ¬ Holds M _ := fun h => hviol ((holds_and _ _).2 ⟨(holds_not _).2 hfa1, h⟩)
  have runA : ¬ Holds M a2.fault → ∃ A, Step.runOwn T b x2 = .ok A ∧
      AccRel M L T (shapes v) a0 (a1.done.join a2.done) a2.fresh 0 (.ok A) ∧ Step.QueueOk P A ∧
      A.state.fresh = a0.state.fresh + 2 := fun hfa2 => by
    have hA2 := acc_of_encode eA2.2 hc2' hfa2
    obtain ⟨A, hA⟩ := hA2.ok
    have hj := AccRel.bind (g := fun b' => Step.runOwn T b' x2) hA1 fun b' os hr hown hrec hms hfr hn hq hO => by
      rw [hb] at hr; cases hr
      obtain rfl : os = osb := List.append_cancel_left (hown.symm.trans hbown)
      exact hA2
    rw [hb] at hj
    refine ⟨A, hA, by unfold EventsOut.join; simpa [bind, Except.bind, hA] using hj, Step.runOwn_queue T chk.sites chk.reach b hinvb hqb x2 hA, ?_⟩
    rw [Step.runOwn_fresh T hA, hfb]
  refine ⟨fun c hc => ?_, fun g hg => ?_⟩
  · have hfb1 : ¬ Holds M b1.fault := fun h => by
      obtain ⟨g, hg⟩ := (fault_iff_of_encode eC1.2 hc3).1 h
      rw [hc] at hg; cases hg
    have hag := Classical.byContradiction fun h =>
      hv1 ((holds_or _ _).2 (.inr ((holds_and _ _).2 ⟨(holds_not _).2 hfb1, (holds_not _).2 h⟩)))
    simp only [holds_or, holds_and, holds_not, holds_allT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hag
    have hc4' : Holds M c4 := by
      rw [holds_ite] at hc4
      simpa [Holds, show (b1.fault.denote M).toBool = false by simpa [Holds] using hfb1] using hc4
    have hC1 := acc_of_encode eC1.2 hc3 hfb1
    have hC1c : AccRel M L T (shapes v) (a0.withFresh (a0.state.fresh + 1)) b1.done b1.fresh 0 (.ok c) := hc ▸ hC1
    obtain ⟨hcr, hcm, -, hcn, hcnow, osc, hcown, hcq, -⟩ := hC1c.ends
    have hff : S.fresh.denote M = .int (Int.ofNat (c.withFresh a0.state.fresh).state.fresh) := by
      simp only [Step.Acc.withFresh]; rw [hR.fresh]
    have eC2 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) (c.withFresh a0.state.fresh) happ hca senv hcr
      (hnowOf (b := c.withFresh a0.state.fresh) (by simpa [Step.Acc.withFresh] using hcnow)) hff hcn hcq hcm
      x1 hreach1 he1 hk1 h4 hy1
    rcases hag with ⟨ha2, hb2⟩ | ⟨ha2, ⟨hb2, hsC⟩ | ⟨hc5, hc6, hfd1, hfd2, hsD⟩⟩
    · -- Both orders fault at their second step.
      obtain ⟨g2, hg2⟩ := (fault_iff_of_encode eA2.2 hc2').1 ha2
      obtain ⟨g4, hg4⟩ := (fault_iff_of_encode eC2.2 hc4').1 hb2
      rw [hg2]
      simp only [Step.canonOther, hc, hg4, bind, Except.bind]
      exact .inr ⟨trivial, trivial⟩
    · -- A's result matches the canonical order's.
      obtain ⟨A, hA, hAacc, hqA, hfA⟩ := runA ha2
      have hC2 := acc_of_encode eC2.2 hc4' hb2
      obtain ⟨Cr, hCr⟩ := hC2.ok
      have hj := AccRel.bind (g := fun c' => Step.runOwn T (c'.withFresh a0.state.fresh) x1) hC1
        fun c' os hr hown hrec hms hfr hn hq hO => by
          rw [hc] at hr; cases hr
          obtain rfl : os = osc := List.append_cancel_left (hown.symm.trans hcown)
          exact AccRel.of_fresh hC2
      rw [hc] at hj
      have hCacc : AccRel M L T (shapes v) a0 (b1.done.join b2.done) b2.fresh 0 (.ok Cr) :=
        AccRel.of_fresh (k := a0.state.fresh + 1)
          (show AccRel M L T (shapes v) (a0.withFresh (a0.state.fresh + 1)) (b1.done.join b2.done) b2.fresh 0 (.ok Cr) by
            unfold EventsOut.join; simpa [bind, Except.bind, hCr] using hj)
      have hqc := Step.runOwn_queue T chk.sites chk.reach (a0.withFresh (a0.state.fresh + 1)) (hinv.congr rfl) hqk x2 hc
      have hinvc : Step.PendingInv P (c.withFresh a0.state.fresh).state :=
        (Step.runOwn_inv T chk.sites chk.reach (a0.withFresh (a0.state.fresh + 1)) (hinv.congr rfl) x2 hc).congr rfl
      have hqCr := Step.runOwn_queue T chk.sites chk.reach (c.withFresh a0.state.fresh) hinvc hqc x1 hCr
      obtain ⟨W, hfix, hrel, hnext, hle⟩ := rel_of_runs chk h0 hAacc hCacc heqE heqN heqO hsameC hsC hw.left hqA hqCr
      have hlt : ∀ i < Cr.state.nextId, wireSwap a0.state.nextId c.state.nextId Cr.state.nextId i < Cr.state.nextId :=
        fun _ h => wireSwap_lt h
      have hrel' := (hrel.withFresh A.state.fresh (a0.state.fresh + 2)).mapWire wireSwap_inj
        (by simpa [Step.Acc.withFresh] using hlt)
      rw [hA]
      simp only [Step.canonOther, hc, hCr, bind, Except.bind, pure, Except.pure]
      refine .inl (.base ⟨PartialBijection.refl, _, hrel', ?_, ?_, ?_, fun _ _ => rfl, fun i hi => ⟨i, hfix i hi, ?_⟩⟩)
      · simp [Step.Acc.mapWire, Step.Acc.withFresh, hfA]
      · simp [Step.Acc.mapWire, Step.Acc.withFresh, hnext]
      · simpa [Step.Acc.withFresh] using hle
      · exact (show wireSwap a0.state.nextId c.state.nextId Cr.state.nextId i = i by
          unfold wireSwap; split <;> (try split) <;> omega).symm
    · -- A's result matches the actual other order's, which agrees with the canonical one.
      obtain ⟨A, hA, hAacc, hqA, hfA⟩ := runA ha2
      have eD1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh hR.nextId hq0 hR.machines x2 hreach2 he2 hk2 h5 hy2
      have hD1 := acc_of_encode eD1.2 hc5 hfd1
      obtain ⟨d, hd⟩ := hD1.ok
      have hD1d : AccRel M L T (shapes v) a0 d1.done d1.fresh 0 (.ok d) := hd ▸ hD1
      obtain ⟨hdr, hdm, hdf, hdn, hdnow, osd, hdown, hdq, -⟩ := hD1d.ends
      have eD2 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) d happ hca senv hdr (hnowOf hdnow) hdf hdn hdq hdm x1 hreach1 he1 hk1 h6 hy1
      have hD2 := acc_of_encode eD2.2 hc6 hfd2
      obtain ⟨D, hD⟩ := hD2.ok
      have hj := AccRel.bind (g := fun d' => Step.runOwn T d' x1) hD1 fun d' os hr hown hrec hms hfr hn hq hO => by
        rw [hd] at hr; cases hr
        obtain rfl : os = osd := List.append_cancel_left (hown.symm.trans hdown)
        exact hD2
      rw [hd] at hj
      have hDacc : AccRel M L T (shapes v) a0 (d1.done.join d2.done) d2.fresh 0 (.ok D) := by
        unfold EventsOut.join; simpa [bind, Except.bind, hD] using hj
      have hqd := Step.runOwn_queue T chk.sites chk.reach a0 hinv hqk x2 hd
      have hinvd := Step.runOwn_inv T chk.sites chk.reach a0 hinv x2 hd
      have hqD := Step.runOwn_queue T chk.sites chk.reach d hinvd hqd x1 hD
      obtain ⟨W, hfix, hrel, hnext, hle⟩ := rel_of_runs chk h0 hAacc hDacc heqE heqN heqO hsameD hsD hw.right hqA hqD
      have hfD : D.state.fresh = a0.state.fresh + 2 := by
        rw [Step.runOwn_fresh T hD, Step.runOwn_fresh T hd]
      have hsame : Step.Same a0.state.fresh a0.state.nextId A D :=
        .base ⟨PartialBijection.refl, W, hrel, hfA.trans hfD.symm, hnext, hle, fun _ _ => rfl, hfix⟩
      have h2 := hac d hd
      rw [hD] at h2
      rw [hA]
      exact Diamond.Agree.trans Diamond.EqvGen.equiv (Or.inl (show Diamond.Lift _ (.ok A) (.ok D) from hsame)) h2
  · have hfb1 : Holds M b1.fault := (fault_iff_of_encode eC1.2 hc3).2 ⟨g, hg⟩
    have ha2 : Holds M a2.fault := Classical.byContradiction fun h =>
      hv1 ((holds_or _ _).2 (.inl ((holds_and _ _).2 ⟨hfb1, (holds_not _).2 h⟩)))
    obtain ⟨g2, hg2⟩ := (fault_iff_of_encode eA2.2 hc2').1 ha2
    rw [hg2]
    trivial
/-- Every internal step two effects' orders run fits the slots: each effect where it runs first, and each after the
other one ran to its end, in the first order, the canonical other order and the actual other order. -/
def CommuteFits (S : Ty → Nat) (T : List TypeDecl) (a0 : Step.Acc v) (e1 e2 : OwnEffectV v.event) : Prop :=
  ownFits S T a0.state e1 ∧ ownFits S T (a0.withFresh (a0.state.fresh + 1)).state e2 ∧
    (∀ b, Step.runOwn T a0 e1 = .ok b → ownFits S T b.state e2) ∧
    (∀ c, Step.runOwn T (a0.withFresh (a0.state.fresh + 1)) e2 = .ok c →
      ownFits S T (c.withFresh a0.state.fresh).state e1) ∧
    ownFits S T a0.state e2 ∧ ∀ d, Step.runOwn T a0 e2 = .ok d → ownFits S T d.state e1

/-- A commute question's condition holds exactly when every internal step its three runs of the two orders take fits
the slots, where the codes' condition holds: what makes its bound question honest. -/
theorem commute_fits {P : List AnySite} (chk : Checked P T v)
    (senv : ServiceEnv L v (shapes v)) {S : SymState L v (shapes v)} {a0 : Step.Acc v} (hR : StateRel M L T (shapes v) S a0.state)
    (hinv : Step.PendingInv P a0.state) (hqk : Step.QueueOk P a0) {t1 t2 : TTerm (.dt senv.dE)} {x1 x2 : OwnEffectV v.event}
    (hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x1) (t1.denote M)) (hx2 : RelV L (.dsl .effect [v.event]) (EffectV.own x2) (t2.denote M))
    (hreach1 : x1.Reach P) (hreach2 : x2.Reach P)
    {k1 k2 : OwnPlace L v.event} (ht1 : Holds M (.is senv.dE (L.ownCtor v.event k1) t1))
    (ht2 : Holds M (.is senv.dE (L.ownCtor v.event k2) t2))
    {o : CommuteOut} {w : Nat} (henc : encodeCommute L T P v senv S t1 t2 k1 k2 w = .ok o) (hcodes : Holds M o.codes) :
    Holds M o.cond ↔ CommuteFits L.count T a0 x1 x2 := by
  obtain ⟨r, hr, henc⟩ := bind_ok.1 henc
  obtain ⟨apply, ca, y1, y2, happ, h1, h2, h3, h4, h5, h6, hq1, hq2, hrc⟩ := commuteSteps_ok hr
  obtain ⟨⟨⟨ko1, a1⟩, c1⟩, ⟨⟨ko2, a2⟩, c2⟩, ⟨⟨ko3, b1⟩, c3⟩, ⟨⟨ko4, b2⟩, c4⟩, ⟨⟨ko5, d1⟩, c5⟩, ⟨⟨ko6, d2⟩, c6⟩, codes⟩ := r
  dsimp only at h1 h2 h3 h4 h5 h6 hrc henc
  subst hrc
  iterate 5 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  obtain rfl := pure_ok.1 henc
  simp only [holds_allT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcodes ⊢
  obtain ⟨hca, hy1, hy2⟩ := hcodes
  replace hy1 := (ownCodesT_exact hq1).1 hy1
  replace hy2 := (ownCodesT_exact hq2).1 hy2
  have hshs : ∀ sh ∈ shapes v, sh.InSites P := fun _ => shapes_inSites chk.reach
  obtain ⟨vals1, he1, hk1⟩ := own_key hx1 ht1 rfl
  obtain ⟨vals2, he2, hk2⟩ := own_key hx2 ht2 rfl
  have hq0 : (TTerm.int 0).denote M = .int ((0 : Nat) : Int) := rfl
  have eA1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh hR.nextId hq0
    hR.machines x1 hreach1 he1 hk1 h1 hy1
  have hfr1 : (TTerm.add S.fresh (.int 1)).denote M =
      .int (Int.ofNat (a0.withFresh (a0.state.fresh + 1)).state.fresh) := by
    simp only [TTerm.denote, hR.fresh, Val.toInt, Step.Acc.withFresh]; push_cast; rfl
  have eC1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) (a0.withFresh (a0.state.fresh + 1)) happ hca senv
    hR.records hR.now hfr1 hR.nextId hq0 hR.machines x2 hreach2 he2 hk2 h3 hy2
  have second1 : Holds M c1 → (Holds M a1.fault ↔ ∃ g, Step.runOwn T a0 x1 = .error g) ∧
      ∀ b, Step.runOwn T a0 x1 = .ok b → (Holds M c2 ↔ ownFits L.count T b.state x2) := fun hc1 => by
    obtain ⟨hfA1, hA1⟩ := eA1.2 hc1
    revert hA1
    cases hko1 : ko1.fault? M with
    | some g =>
      intro hA1
      refine ⟨⟨fun _ => ⟨g, hA1⟩, fun _ => by rw [fault_true hfA1, hko1]; rfl⟩, fun b hb => ?_⟩
      rw [hA1] at hb; cases hb
    | none =>
      intro hA1
      refine ⟨⟨fun h => by rw [fault_true hfA1, hko1] at h; simp at h, fun ⟨g, hg⟩ => ?_⟩, fun b hb => ?_⟩
      · obtain ⟨_, hb⟩ := hA1.ok; rw [hb] at hg; cases hg
      rw [hb] at hA1
      obtain ⟨hbr, hbm, hbf, hbn, hbnow, _, -, hbq, -⟩ := hA1.ends
      have hqb := Step.runOwn_queue T chk.sites chk.reach a0 hinv hqk x1 hb
      exact (ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) b happ hca senv hbr (hR.now.trans (by rw [hbnow])) hbf hbn
        hbq hbm x2 hreach2 he2 hk2 h2 hy2).1
  have eD1 := ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) a0 happ hca senv hR.records hR.now hR.fresh hR.nextId hq0
    hR.machines x2 hreach2 he2 hk2 h5 hy2
  have second5 : Holds M c5 → (Holds M d1.fault ↔ ∃ g, Step.runOwn T a0 x2 = .error g) ∧
      ∀ d, Step.runOwn T a0 x2 = .ok d → (Holds M c6 ↔ ownFits L.count T d.state x1) := fun hc5 => by
    obtain ⟨hfD1, hD1⟩ := eD1.2 hc5
    revert hD1
    cases hko5 : ko5.fault? M with
    | some g =>
      intro hD1
      refine ⟨⟨fun _ => ⟨g, hD1⟩, fun _ => by rw [fault_true hfD1, hko5]; rfl⟩, fun d hd => ?_⟩
      rw [hD1] at hd; cases hd
    | none =>
      intro hD1
      refine ⟨⟨fun h => by rw [fault_true hfD1, hko5] at h; simp at h, fun ⟨g, hg⟩ => ?_⟩, fun d hd => ?_⟩
      · obtain ⟨_, hd⟩ := hD1.ok; rw [hd] at hg; cases hg
      rw [hd] at hD1
      obtain ⟨hdr, hdm, hdf, hdn, hdnow, _, -, hdq, -⟩ := hD1.ends
      exact (ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) d happ hca senv hdr (hR.now.trans (by rw [hdnow])) hdf hdn
        hdq hdm x1 hreach1 he1 hk1 h6 hy1).1
  have second3 : Holds M c3 → (Holds M b1.fault ↔ ∃ g, Step.runOwn T (a0.withFresh (a0.state.fresh + 1)) x2 = .error g) ∧
      ∀ c, Step.runOwn T (a0.withFresh (a0.state.fresh + 1)) x2 = .ok c →
        (Holds M c4 ↔ ownFits L.count T (c.withFresh a0.state.fresh).state x1) := fun hc3 => by
    obtain ⟨hfC1, hC1⟩ := eC1.2 hc3
    revert hC1
    cases hko3 : ko3.fault? M with
    | some g =>
      intro hC1
      refine ⟨⟨fun _ => ⟨g, hC1⟩, fun _ => by rw [fault_true hfC1, hko3]; rfl⟩, fun c hc => ?_⟩
      rw [hC1] at hc; cases hc
    | none =>
      intro hC1
      refine ⟨⟨fun h => by rw [fault_true hfC1, hko3] at h; simp at h, fun ⟨g, hg⟩ => ?_⟩, fun c hc => ?_⟩
      · obtain ⟨_, hc⟩ := hC1.ok; rw [hc] at hg; cases hg
      rw [hc] at hC1
      obtain ⟨hcr, hcm, -, hcn, hcnow, _, -, hcq, -⟩ := hC1.ends
      have hqc := Step.runOwn_queue T chk.sites chk.reach (a0.withFresh (a0.state.fresh + 1)) (hinv.congr rfl) hqk x2 hc
      have hff : S.fresh.denote M = .int (Int.ofNat (c.withFresh a0.state.fresh).state.fresh) := by
        simp only [Step.Acc.withFresh]; rw [hR.fresh]
      have hnow' : S.now.denote M = .int (c.withFresh a0.state.fresh).state.now := by
        simp only [Step.Acc.withFresh] at hcnow ⊢; rw [hcnow]; exact hR.now
      exact (ownKind_encode chk hshs (shapesHold_shapes chk.sites chk.reach) (c.withFresh a0.state.fresh) happ hca senv hcr
        hnow' hff hcn hcq hcm x1 hreach1 he1 hk1 h4 hy1).1
  have ite_iff : ∀ {f g : TTerm .bool} {P Q : Prop}, (Holds M f ↔ P) → (¬ P → (Holds M g ↔ Q)) →
      (Holds M (.ite f tt g) ↔ (¬ P → Q)) := fun {f g P Q} hf hg => by
    rw [holds_ite]
    by_cases hp : Holds M f
    · simp only [show (f.denote M).toBool = true from hp, ↓reduceIte]
      exact ⟨fun _ hn => absurd (hf.1 hp) hn, fun _ => holds_tt⟩
    · have hb : (f.denote M).toBool = false := by simpa [Holds] using hp
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hnp : ¬ P := fun h => hp (hf.2 h)
      exact ⟨fun h _ => (hg hnp).1 h, fun h => (hg hnp).2 (h hnp)⟩
  constructor
  · rintro ⟨hc1, hc3, hc2, hc4, hc5, hc6⟩
    obtain ⟨hf1, hs1⟩ := second1 hc1
    obtain ⟨hf3, hs3⟩ := second3 hc3
    obtain ⟨hf5, hs5⟩ := second5 hc5
    refine ⟨(eA1.1).1 hc1, (eC1.1).1 hc3, fun b hb => (hs1 b hb).1 ?_, fun c hc => (hs3 c hc).1 ?_, (eD1.1).1 hc5,
      fun d hd => (hs5 d hd).1 ?_⟩
    · have := (ite_iff hf1 fun _ => Iff.rfl (a := Holds M c2)).1 hc2
      exact this fun ⟨g, hg⟩ => by rw [hb] at hg; cases hg
    · have := (ite_iff hf3 fun _ => Iff.rfl (a := Holds M c4)).1 hc4
      exact this fun ⟨g, hg⟩ => by rw [hc] at hg; cases hg
    · have := (ite_iff hf5 fun _ => Iff.rfl (a := Holds M c6)).1 hc6
      exact this fun ⟨g, hg⟩ => by rw [hd] at hg; cases hg
  · rintro ⟨hp1, hp3, hp2, hp4, hp5, hp6⟩
    have hc1 := (eA1.1).2 hp1
    have hc3 := (eC1.1).2 hp3
    have hc5 := (eD1.1).2 hp5
    obtain ⟨hf1, hs1⟩ := second1 hc1
    obtain ⟨hf3, hs3⟩ := second3 hc3
    obtain ⟨hf5, hs5⟩ := second5 hc5
    refine ⟨hc1, hc3, (ite_iff hf1 fun _ => Iff.rfl).2 fun hn => ?_, (ite_iff hf3 fun _ => Iff.rfl).2 fun hn => ?_,
      hc5, (ite_iff hf5 fun _ => Iff.rfl).2 fun hn => ?_⟩
    · cases hr : Step.runOwn T a0 x1 with
      | error g => exact absurd ⟨g, hr⟩ hn
      | ok b => exact (hs1 b hr).2 (hp2 b hr)
    · cases hr : Step.runOwn T (a0.withFresh (a0.state.fresh + 1)) x2 with
      | error g => exact absurd ⟨g, hr⟩ hn
      | ok c => exact (hs3 c hr).2 (hp4 c hr)
    · cases hr : Step.runOwn T a0 x2 with
      | error g => exact absurd ⟨g, hr⟩ hn
      | ok d => exact (hs5 d hr).2 (hp6 d hr)

/-- What a commute question's codes condition says: `apply` fits, and so do the functions of each of the two own kinds
the question names. -/
def CommuteCodesFit (L : Layout) (P : List AnySite) (v : ServiceV) (k1 k2 : OwnPlace L v.event) : Prop :=
  (v.apply.fits L.count).1 ∧ ∀ k ∈ [k1, k2], ownCodesFit L.count (ownShape v P (L.ownsOf v.event)[k])

theorem commute_codes {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {S : SymState L v (shapes v)} {t1 t2 : TTerm (.dt senv.dE)}
    {k1 k2 : OwnPlace L v.event} {o : CommuteOut} {w : Nat} (henc : encodeCommute L T P v senv S t1 t2 k1 k2 w = .ok o) :
    Holds M o.codes ↔ CommuteCodesFit L P v k1 k2 := by
  obtain ⟨r, hr, henc⟩ := bind_ok.1 henc
  obtain ⟨apply, ca, y1, y2, happ, -, -, -, -, -, -, hq1, hq2, hrc⟩ := commuteSteps_ok hr
  iterate 5 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  obtain rfl := pure_ok.1 henc
  simp only [hrc, holds_allT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  show Holds M ca ∧ Holds M y1 ∧ Holds M y2 ↔ _
  simp only [(v.apply.code_exact (M := M) happ).1, ownCodesT_exact hq1, ownCodesT_exact hq2, CommuteCodesFit, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

/-- What a commute line's answers say, whichever verdict it reads: its target question is unsat or the two kinds are alone
(`Layout.alone`), and its bound question is unsat or its codes fit and `F` holds, the fit of the steps the line's scope
names. The line reads `Prove.withinBounds` either way (`CommuteVerdict`). -/
def CommuteLine (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (F : Prop) (p : OwnPlace L v.event × OwnPlace L v.event) : Prop :=
  ∃ bq tq, commuteQuestions L T P v senv coded p.1 p.2 = .ok (bq, tq) ∧ (Unsat L tq ∨ L.alone P v senv p.1 p.2 = true) ∧
    (Unsat L bq ∨ CommuteCodesFit L P v p.1 p.2 ∧ F)

theorem CommuteLine.mono {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {coded : StateCoded L v} {F G : Prop} (h : F → G) {p : OwnPlace L v.event × OwnPlace L v.event} :
    CommuteLine L T P v senv coded F p → CommuteLine L T P v senv coded G p
  | ⟨bq, tq, hq, ht, hb⟩ => ⟨bq, tq, hq, ht, hb.imp_right fun ⟨hc, hf⟩ => ⟨hc, h hf⟩⟩

/-- What a listed commute target' line says: its answers (`CommuteLine`), or that it gets no question
(`Layout.commuteAsk`): the two are alone and answered at different sites, so neither is the other's kind and no step's
own effect needs the target's bound question. -/
def CommuteOk (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L v (shapes v))
    (coded : StateCoded L v) (F : Prop) (p : OwnPlace L v.event × OwnPlace L v.event) : Prop :=
  CommuteLine L T P v senv coded F p ∨ L.commuteAsk P v senv p.1 p.2 = .none

theorem CommuteOk.mono {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {F G : Prop} (h : F → G)
    {p : OwnPlace L v.event × OwnPlace L v.event} :
    CommuteOk L T P v senv coded F p → CommuteOk L T P v senv coded G p :=
  Or.imp_left (CommuteLine.mono h)

/-- An own effect is answered at the site of the own kind whose variant codes it. -/
theorem _root_.Tazuna.Ir.OwnKey.holds_site {e : Ty} {key : OwnKey} {x : OwnEffectV e} {vals : List Val} (h : key.Holds L x vals) :
    key.answer.site = x.site := by
  cases key <;> cases x <;> simp only [OwnKey.Holds] at h <;>
    first | exact h.elim | exact h.2.2.2.2.1.symm

/-- Effects of two own kinds that some input kind's step can have waiting together are of kinds that are not
alone. -/
theorem not_alone {P : List AnySite} (senv : ServiceEnv L v (shapes v)) {k1 k2 : OwnPlace L v.event}
    {x1 x2 : OwnEffectV v.event} {vals1 vals2 : List Val} (h1 : (L.ownsOf v.event)[k1].Holds L x1 vals1)
    (h2 : (L.ownsOf v.event)[k2].Holds L x2 vals2)
    (hc : coQueued P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x1.site x2.site = true) :
    L.alone P v senv k1 k2 = false := by
  simp only [Layout.alone, OwnKey.holds_site h1, OwnKey.holds_site h2, hc, Bool.not_true]

/-- An effect a model codes at the variable `n`, of the own kind `k`, whose input its site sends satisfies the kind's
pattern terms (`ownPat`). -/
theorem ownPat_holds {P : List AnySite} (senv : ServiceEnv L v (shapes v)) {k : OwnPlace L v.event} {n : Nat}
    {x : OwnEffectV v.event} (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) (M.vars n))
    (ht : Holds M (.is senv.dE (L.ownCtor v.event k) (.var n)))
    (hf : x.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x.site)) :
    ∀ a ∈ ownPat L P v senv k n, Holds M a := by
  obtain ⟨vals, hz, hh⟩ := own_key hx ht rfl
  rw [← OwnKey.holds_site hh] at hf
  unfold ownPat
  intro a ha
  dsimp only at ha
  split at ha
  · rename_i hc
    simp only [List.mem_singleton] at ha
    subst ha
    have hsel : ∀ {s} vi va, vals = [vi, va] →
        (TTerm.sel (s := s) senv.dE (L.ownCtor v.event k) 0 (.var n)).denote M = vi := fun vi va hv => by
      simp [TTerm.denote, hz, hv]
    revert hh
    revert hf
    revert hc
    generalize (L.ownsOf v.event)[k] = key
    intro hc hf hh
    cases key with
    | command ev name c i j an =>
      cases x with
      | command name' c' i' j' value f =>
        obtain ⟨-, -, rfl, -, -, -, vi, va, hv, hrd, -⟩ := hh
        exact patT_holds _ _ _ _ (by rw [hsel vi va hv]; exact relD_up i' hc.2 value vi hrd) (hf hc.2)
      | query => exact hh.elim
    | query ev name c i o an =>
      cases x with
      | query name' c' i' o' value f =>
        obtain ⟨-, -, rfl, -, -, -, vi, va, hv, hrd, -⟩ := hh
        exact patT_holds _ _ _ _ (by rw [hsel vi va hv]; exact relD_up i' hc.2 value vi hrd) (hf hc.2)
      | command => exact hh.elim
  · cases ha

/-- The pending names term holds exactly when every pending request relates to itself under every renaming that keeps
the counters below the state's, as the requests of a state whose names are below its counter do (`Step.StateSupp`). -/
theorem namesPending_supp {P : List AnySite} (chk : Checked P T v) {S : SymState L v (shapes v)} {s : State v}
    (hR : StateRel M L T (shapes v) S s) {c : TTerm .bool} (h : namesPendingT L (shapes v) S.fresh S.pending = some c) :
    Holds M c ↔ ∀ Q : PartialBijection, Q.Fixes s.fresh → ∀ p ∈ s.pending,
      Step.Pending.Rel ⟨Q, PartialBijection.refl⟩ p p := by
  have hc : (pendingEntry (shapes v)).comparable = true :=
    comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.1
  obtain ⟨tbl, htbl, hperm⟩ := hR.pending
  have hmem : ∀ p ∈ s.pending, ∃ y ∈ tbl.1, p = pendingOf (shapes v) y.1 y.2 := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hperm.mem_iff.2 hp)
    exact ⟨y, hy, rfl⟩
  rw [namesPending_iff hR.fresh hc h htbl]
  constructor
  · intro hy Q hQ p hp
    obtain ⟨y, hy', rfl⟩ := hmem p hp
    have hd := Ty.isData_of_comparable _ hc
    have h0 := Ty.self_of_below hQ _ hc (Ty.rel0_down hd (hy y hy'))
    have h1 := relV_of_down hd rfl rfl h0
    exact ⟨show _ = _ from rfl, pendingOf_alike _ _ _ h1⟩
  · intro hs y hy
    have hp : pendingOf (shapes v) y.1 y.2 ∈ s.pending := hperm.mem_iff.1 (List.mem_map_of_mem hy)
    exact pendingOf_self _ _ (hs _ (PartialBijection.below_fixes _) _ hp).2

/-- A commute target's questions at a model of their variables whose state is one a commute question assumes (within the
written bounds, pending ids below the next id, names below the counter) and whose effect variables hold the target's kinds: the questions' context holds,
so an unsat bound question makes the codes and the condition hold, and an unsat target question leaves only orders
that agree. -/
theorem commute_unfold {P : List AnySite} (chk : Checked P T v) (hL : SortedLayout L)
    (senv : ServiceEnv L v (shapes v))
    {k1 k2 : OwnPlace L v.event} {bq tq : TypedScript} (hq : commuteQuestions L T P v senv coded k1 k2 = .ok (bq, tq))
    (hM : ∀ n (h : n < bq.tys.length), VarSorted L bq.tys[n] (M.vars n))
    (hsel : LayoutSorted L bq.tys M) {s : State v}
    (hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s)
    (hsupp : Step.StateSupp s) (hsb : L.written.state s = true)
    {x1 x2 : OwnEffectV v.event} (hb1 : OwnEffectV.Rel (PartialBijection.below s.fresh) x1 x1)
    (hb2 : OwnEffectV.Rel (PartialBijection.below s.fresh) x2 x2) (hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x1) (M.vars (commuteVar v)))
    (hx2 : RelV L (.dsl .effect [v.event]) (EffectV.own x2) (M.vars (commuteVar v + 1)))
    (ht1 : Holds M (.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v))))
    (ht2 : Holds M (.is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1))))
    (hreach1 : x1.Reach P) (hreach2 : x2.Reach P) :
    ∃ o, encodeCommute L T P v senv (SymState.vars (L := L) 0) (.var (commuteVar v)) (.var (commuteVar v + 1)) k1 k2 (commuteVar v + 2) = .ok o ∧
      (Unsat L bq → Holds M o.codes ∧ Holds M o.cond) ∧
      (Unsat L tq → x1.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x1.site) →
        x2.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x2.site) →
        Holds M o.codes → Holds M o.cond → ¬ Holds M o.viol) := by
  obtain ⟨o, ho, hq⟩ := bind_ok.1 hq
  obtain ⟨w1, hw1, hq⟩ := bind_ok.1 hq
  obtain ⟨w2, hw2, hq⟩ := bind_ok.1 hq
  obtain ⟨n1, hn1, hq⟩ := bind_ok.1 hq
  obtain ⟨n2, hn2, hq⟩ := bind_ok.1 hq
  obtain ⟨np, hnp, hq⟩ := bind_ok.1 hq
  obtain ⟨vars, hvars, hq⟩ := bind_ok.1 hq
  obtain ⟨dts, hdts, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  have hW := hsel _ _ (need_ok.1 hdts) (mapM_need hvars)
  have hR := decode_state hS
  have hf1 := ownFound_of_reach senv.hE hx1 ht1 hreach1
  have hf2 := ownFound_of_reach senv.hE hx2 ht2 hreach2
  have hc := stateContext_holds chk coded hS hsupp
  have hpre : ∀ a ∈ [(stateContext coded).wf, (stateContext coded).below,
      (stateContext coded).names] ++ [TTerm.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v)),
      .is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1))] ++ [w1, w2, n1, n2, np] ++
      (if ownFound P L v.event k1 && ownFound P L v.event k2 then [] else [TTerm.bool false]) ++
      asking [boundsT L (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines], Holds M a := by
    simp only [hf1, hf2, Bool.and_self, ite_true, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, asking, List.mem_filter]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, -⟩)
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
    · exact ht1
    · exact ht2
    · exact ownWf_holds hL senv.hE hx1 ht1 (need_ok.1 hw1)
    · exact ownWf_holds hL senv.hE hx2 ht2 (need_ok.1 hw2)
    · exact ownNames_holds hL senv.hE hx1 ht1 hR.fresh hb1 (need_ok.1 hn1)
    · exact ownNames_holds hL senv.hE hx2 ht2 hR.fresh hb2 (need_ok.1 hn2)
    · exact (namesPending_supp chk hR (need_ok.1 hnp)).2 fun Q hQ => (hsupp Q hQ).2.2
    · exact (boundsT_state hR).2 hsb
  refine ⟨o, ho, fun hbq => ?_, fun htq hp1 hp2 hc hd hv => ?_⟩
  · obtain ⟨a, ha, hna⟩ := hbq.noModel M hM hW
    rcases List.mem_append.1 ha with ha | ha
    · exact (hna (hpre a ha)).elim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    change ¬ Holds M (.or (.not o.codes) (.not o.cond)) at hna
    simp only [holds_or, holds_not, not_or, Classical.not_not] at hna
    exact hna
  · obtain ⟨a, ha, hna⟩ := htq.noModel M hM hW
    rcases List.mem_append.1 ha with ha | ha
    · exact hna (hpre a ha)
    rcases List.mem_append.1 ha with ha | ha
    rcases List.mem_append.1 ha with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hna hc
      · exact hna hd
      · exact hna hv
    · exact hna (ownPat_holds senv hx1 ht1 hp1 a ha)
    · exact hna (ownPat_holds senv hx2 ht2 hp2 a ha)

/-- Two own effects a model codes are effects of a listed commute target, whose tests the model's effect variables
pass (`commutePlaces_complete`). -/
theorem commute_kinds (senv : ServiceEnv L v (shapes v)) {x1 x2 : OwnEffectV v.event}
    (hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x1) (M.vars (commuteVar v)))
    (hx2 : RelV L (.dsl .effect [v.event]) (EffectV.own x2) (M.vars (commuteVar v + 1))) :
    ∃ p ∈ L.commutePlaces v.event, Holds M (.is senv.dE (L.ownCtor v.event p.1) (.var (commuteVar v))) ∧
      Holds M (.is senv.dE (L.ownCtor v.event p.2) (.var (commuteVar v + 1))) := by
  obtain ⟨p, hp, d, n, vals1, vals2, hd, hz1, hz2⟩ := commutePlaces_complete hx1 hx2
  obtain rfl := find_det hd senv.hE
  have htest : ∀ (j : OwnPlace L v.event) (vals : List Val) (i : Nat), M.vars i = .ctor senv.dE (L.ownCtor v.event j) vals →
      Holds M (.is senv.dE (L.ownCtor v.event j) (.var i)) := fun j vals i h => by
    simp [Holds, TTerm.denote, h, Val.toBool]
  exact ⟨p, hp, htest _ _ _ hz1, htest _ _ _ hz2⟩

/-- The variables of a commute target's questions: the state's and the effects', then Int's up to the last index
variable of its encoding. -/
theorem commuteQuestions_tys {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {coded : StateCoded L v}
    {k1 k2 : OwnPlace L v.event}
    {bq tq : TypedScript} (hq : commuteQuestions L T P v senv coded k1 k2 = .ok (bq, tq)) :
    ∃ o, encodeCommute L T P v senv (SymState.vars (L := L) 0) (.var (commuteVar v)) (.var (commuteVar v + 1)) k1 k2
      (commuteVar v + 2) = .ok o ∧ bq.tys = commuteQTys v o.w ∧ tq.tys = commuteQTys v o.w := by
  obtain ⟨o, ho, hq⟩ := bind_ok.1 hq
  iterate 7 obtain ⟨_, -, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  exact ⟨o, ho, rfl, rfl⟩

/-- The encoding's six multiset comparisons read slots that read only variables below their index variables, which
start at `base` or later. -/
theorem encodeCommute_bags {P : List AnySite} {senv : ServiceEnv L v (shapes v)} {S : SymState L v (shapes v)} {t1 t2 : TTerm (.dt senv.dE)}
    {k1 k2 : OwnPlace L v.event} {base : Nat} {o : CommuteOut}
    (henc : encodeCommute L T P v senv S t1 t2 k1 k2 base = .ok o) :
    base ≤ o.w ∧ o.bags.length = 6 ∧ ∀ b ∈ o.bags, ∀ t ∈ slotParts b.left ++ slotParts b.right, t.2.raw.varBound ≤ o.w := by
  iterate 6 obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  refine ⟨Nat.le_max_left _ _, rfl, fun b hb t ht => ?_⟩
  refine Nat.le_trans ?_ (Nat.le_max_right base _)
  rw [TTerm.varBoundsC_empty, TTerm.raws_eq]
  exact Term.varBound_le_of_mem (Nat.le_refl _) (List.mem_map_of_mem (List.mem_flatMap.2 ⟨b, hb, ht⟩))

/-- Models that differ only in a commute question's index variables, which start at `w` and hold `ws`: the models
`commute_sound` picks the index values from. -/
def WitFamily (w : Nat) (Mw : (Nat → Nat) → Model) : Prop :=
  (∀ ws, Mw ws = { Mw (fun _ => 0) with vars := (Mw ws).vars }) ∧
    (∀ ws n, n < w → (Mw ws).vars n = (Mw (fun _ => 0)).vars n) ∧
    ∀ ws i, i < 6 → (Mw ws).vars (w + i) = .int (ws i)

/-- `run_lines`'s commute hypothesis from a commute line: where its bound question is unsat, or its codes fit and the two orders
fit the slots, the two effects of the target's kinds commute from every step in progress whose state models' values decode to,
within the written bounds, with its pending ids below its next id and its names below its counter, and which relates to itself under every
renaming keeping its counters. The models differ only in the question's index variables (`WitFamily`); at the one
whose index values name, for each multiset comparison, a slot whose item the two runs hold a different number of
times, where one exists, each comparison that holds compares as multisets (`WitsOk`), so an unsat target question
leaves only orders that agree. -/
theorem commute_sound {P : List AnySite} (chk : Checked P T v) (hv : v.Equivariant)
    (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v))
    {a0 : Step.Acc v} {x1 x2 : OwnEffectV v.event} {k1 k2 : OwnPlace L v.event}
    (hl : CommuteLine L T P v senv coded (CommuteFits L.count T a0 x1 x2) (k1, k2))
    (hna : L.alone P v senv k1 k2 = false)
    {M0 : Model} {Mw : Nat → (Nat → Nat) → Model} (hfam : ∀ w, commuteVar v + 2 ≤ w → WitFamily w (Mw w))
    (hbase : ∀ w ws n, n < commuteVar v + 2 → (Mw w ws).vars n = M0.vars n)
    (hM : ∀ w ws n (h : n < (commuteQTys v w).length), VarSorted L (commuteQTys v w)[n] ((Mw w ws).vars n))
    (hsel : ∀ w ws, LayoutSorted L (commuteQTys v w) (Mw w ws))
    (hS : ∀ w ws, (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode (Mw w ws) L T = some a0.state)
    (hsupp : Step.StateSupp a0.state)
    (hsb : L.written.state a0.state = true) (hqk : Step.QueueOk P a0) (hsa : Below Step.Acc.Self a0.state.fresh a0)
    (hb1 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh x1)
    (hb2 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh x2)
    (hx1 : RelV L (.dsl .effect [v.event]) (EffectV.own x1) (M0.vars (commuteVar v)))
    (hx2 : RelV L (.dsl .effect [v.event]) (EffectV.own x2) (M0.vars (commuteVar v + 1)))
    (hreach1 : x1.Reach P) (hreach2 : x2.Reach P)
    (ht1 : Holds M0 (.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v))))
    (ht2 : Holds M0 (.is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1))))
    (hp1 : x1.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x1.site))
    (hp2 : x2.Fits (sendPat P (stepInputs (L := L) v (shapes v) senv.nT (stateWidth v)) x2.site)) :
    Step.Commutes T a0 x1 x2 := by
  obtain ⟨bq, tq, hq, htq, hbq⟩ := hl
  replace htq := htq.resolve_right (by rw [hna]; decide)
  obtain ⟨o, ho, hbt, -⟩ := commuteQuestions_tys hq
  obtain ⟨hw, hlen, hlt⟩ := encodeCommute_bags ho
  obtain ⟨hrest, hvars, hwit⟩ := hfam o.w hw
  have hM : ∀ ws n (h : n < bq.tys.length), VarSorted L bq.tys[n] ((Mw o.w ws).vars n) := by rw [hbt]; exact hM o.w
  have hsel : ∀ ws, LayoutSorted L bq.tys (Mw o.w ws) := by rw [hbt]; exact hsel o.w
  have hS := hS o.w
  have hbase := hbase o.w
  generalize Mw o.w = Mo at hrest hvars hwit hM hsel hS hbase
  have hx1w : ∀ ws, RelV L (.dsl .effect [v.event]) (EffectV.own x1) ((Mo ws).vars (commuteVar v)) := fun ws => by
    rw [hbase ws _ (by omega)]; exact hx1
  have hx2w : ∀ ws, RelV L (.dsl .effect [v.event]) (EffectV.own x2) ((Mo ws).vars (commuteVar v + 1)) := fun ws => by
    rw [hbase ws _ (by omega)]; exact hx2
  have ht1w : ∀ ws, Holds (Mo ws) (.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v))) := fun ws => by
    simpa only [Holds, TTerm.raw, TTerm.raws_eq, Term.denote, TTerm.denote, hbase ws _ (show commuteVar v < commuteVar v + 2 by omega), TTerm.raw_denote, TTerm.map_raw_denotes, TTerm.denotes_eq_map] using ht1
  have ht2w : ∀ ws, Holds (Mo ws) (.is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1))) := fun ws => by
    simpa only [Holds, TTerm.raw, TTerm.raws_eq, Term.denote, TTerm.denote, hbase ws _ (show commuteVar v + 1 < commuteVar v + 2 by omega), TTerm.raw_denote, TTerm.map_raw_denotes, TTerm.denotes_eq_map] using ht2
  have hunfold := fun ws => commute_unfold chk hL senv hq (hM ws) (hsel ws) (hS ws) hsupp hsb
    (hb1 _ (PartialBijection.below_fixes _)) (hb2 _ (PartialBijection.below_fixes _)) (hx1w ws) (hx2w ws)
    (ht1w ws) (ht2w ws) hreach1 hreach2
  have hden : ∀ ws {s : SmtSort} (t : TTerm s), t.raw.varBound ≤ o.w → t.denote (Mo ws) = t.denote (Mo fun _ => 0) :=
    fun ws _ t h => by rw [hrest ws]; exact TTerm.denote_vars _ (hvars ws) t h
  have hcodes : ∀ ws {s : SmtSort} (S : List (Slot [s])), (∀ t ∈ slotParts S, t.2.raw.varBound ≤ o.w) →
      codesOf (Mo ws) S = codesOf (Mo fun _ => 0) S := fun ws _ S h => by
    rw [hrest ws]; exact codesOf_vars (hvars ws) h
  let Mis (i n : Nat) : Prop := ∃ (b : CmpBag) (sl : Slot [b.s]), o.bags[i]? = some b ∧
    (b.left ++ b.right)[n]? = some sl ∧ Holds (Mo fun _ => 0) sl.1 ∧
    countBy b.same (sl.2.1.denote (Mo fun _ => 0)) (codesOf (Mo fun _ => 0) b.left) ≠
      countBy b.same (sl.2.1.denote (Mo fun _ => 0)) (codesOf (Mo fun _ => 0) b.right)
  classical
  let pick (i : Nat) : Nat := if h : ∃ n, Mis i n then h.choose else 0
  have hW : WitsOk (Mo pick) o.w o.bags := by
    intro i b hb hI hh
    have hbm : b ∈ o.bags := List.mem_of_getElem? hb
    rw [hcodes _ _ fun t ht => hlt b hbm t (List.mem_append_left _ ht),
      hcodes _ _ fun t ht => hlt b hbm t (List.mem_append_right _ ht)]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨n, sl, hsl, hf, hne'⟩ := mismatch_of hne
    have hex : ∃ n, Mis i n := ⟨n, b, sl, hb, hsl, hf, hne'⟩
    have hp : pick i = hex.choose := by
      show (if h : ∃ n, Mis i n then h.choose else 0) = hex.choose
      split
      · rfl
      · contradiction
    obtain ⟨b', sl', hb', hsl', hf', hne''⟩ := hex.choose_spec
    obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
    have hsm : sl' ∈ b'.left ++ b'.right := List.mem_of_getElem? hsl'
    have hpart : ∀ t ∈ ([⟨_, sl'.1⟩, ⟨_, sl'.2.1⟩] : List (Σ s, TTerm s)), t.2.raw.varBound ≤ o.w := fun t ht => hlt b' hbm t (by
      rw [slotParts, slotParts, ← List.flatMap_append]; exact List.mem_flatMap.2 ⟨sl', hsm, ht⟩)
    have hj : (TTerm.var (s := .int) (o.w + i)).denote (Mo pick) = .int (pick i : Nat) :=
      hwit pick i (hlen ▸ (List.getElem?_eq_some_iff.1 hb).1)
    rw [hp] at hj
    have heq := witT_holds hj hI hh hsl' (by
      simpa only [Holds, hden pick _ (hpart ⟨_, sl'.1⟩ (by simp))] using hf')
    rw [hden pick _ (hpart ⟨_, sl'.2.1⟩ (by simp)),
      hcodes _ _ fun t ht => hlt b' hbm t (List.mem_append_left _ ht),
      hcodes _ _ fun t ht => hlt b' hbm t (List.mem_append_right _ ht)] at heq
    exact hne'' heq
  obtain ⟨o', ho', hb, ht⟩ := hunfold pick
  obtain rfl : o = o' := Except.ok.inj (ho.symm.trans ho')
  have hR := decode_state (hS pick)
  have hinv := decode_inv chk.reach (hS pick)
  have hcc : Holds (Mo pick) o.codes ∧ Holds (Mo pick) o.cond := hbq.elim hb fun ⟨hc, hf⟩ =>
    have hcodes := (commute_codes ho).2 hc
    ⟨hcodes, (commute_fits chk senv hR hinv hqk (hx1w pick) (hx2w pick) hreach1 hreach2 (ht1w pick) (ht2w pick) ho
      hcodes).2 hf⟩
  exact commute_terms chk hv senv hR hinv hqk hsa (t1 := .var (commuteVar v)) (t2 := .var (commuteVar v + 1)) hb1 hb2
    (hx1w pick) (by simpa [Term.denote, TTerm.denote] using hx2w pick) hreach1 hreach2 (ht1w pick) (ht2w pick) ho hcc.1 hcc.2 (ht htq hp1 hp2 hcc.1 hcc.2) hW

end

end Tazuna.Smt
