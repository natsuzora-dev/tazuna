import Tazuna.Ir.Builtin
import Tazuna.Semantics.Gleam
import Tazuna.Semantics.Value

namespace Tazuna.Ir

namespace Builtin

inductive PickFailure where
  | empty
  | tie

/-- The one item whose key wins against every other. -/
def pick {α : Type} (wins : Int → Int → Bool) (key : α → Int) : List α → Except PickFailure α
  | [] => .error .empty
  | x :: rest =>
    let best := rest.foldl (fun m y => if wins (key y) m then key y else m) (key x)
    match (x :: rest).filter (key · == best) with
    | [w] => .ok w
    | _ => .error .tie

def sumBy {α : Type} (f : α → Int) (xs : List α) : Int := (xs.map f).foldl (· + ·) 0

section Table
variable {k v : Carrier}

def sameKey (k : Carrier) (a b : k.1) : Bool := k.2 a b || k.2 b a

def tableEmpty : (Carrier.table k v).1 := ⟨[], .nil⟩

def tableRemove (key : k.1) (t : (Carrier.table k v).1) : (Carrier.table k v).1 :=
  ⟨t.1.filter (!sameKey k key ·.1), t.2.filter _⟩

/-- The table with `key` mapped to `value`: the old entry goes and the new one joins at the end. -/
def tableInsert (key : k.1) (value : v.1) (t : (Carrier.table k v).1) : (Carrier.table k v).1 :=
  ⟨(tableRemove key t).1 ++ [(key, value)], by
    refine List.pairwise_append.2 ⟨(tableRemove key t).2, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [tableRemove, List.mem_filter, sameKey, Bool.not_eq_true', Bool.or_eq_false_iff] at ha
    exact ⟨ha.2.2, ha.2.1⟩⟩

def tableFilter (keep : k.1 → v.1 → Bool) (t : (Carrier.table k v).1) : (Carrier.table k v).1 :=
  ⟨t.1.filter (fun e => keep e.1 e.2), t.2.filter _⟩

def tableMap {w : Carrier} (f : k.1 → v.1 → w.1) (t : (Carrier.table k v).1) : (Carrier.table k w).1 :=
  ⟨t.1.map (fun e => (e.1, f e.1 e.2)), List.pairwise_map.2 (t.2.imp id)⟩

end Table

end Builtin

open Builtin

def Ty.ok {a e : Ty} (x : a.den) : (Ty.result a e).den := .inl (x, ())
def Ty.error {a e : Ty} (x : e.den) : (Ty.result a e).den := .inr (.inl (x, ()))
def Ty.some {a : Ty} (x : a.den) : (Ty.option a).den := .inl (x, ())
def Ty.none {a : Ty} : (Ty.option a).den := .inr (.inl ())

def Ty.ofPick {a : Ty} : Except PickFailure a.den → (Ty.result a .pickError).den
  | .ok x => Ty.ok x
  | .error .empty => Ty.error (e := .pickError) (.inl ())
  | .error .tie => Ty.error (e := .pickError) (.inr (.inl ()))

mutual
theorem Ty.isData_inst {args : List Ty} (h : ∀ t ∈ args, t.isData = true) :
    (t : Ty) → t.isData = true → (t.inst args).isData = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .param k, _ => by
    simp only [Ty.inst]
    cases e : args[k]? with
    | none => rfl
    | some u => exact h u (List.mem_of_getElem? e)
  | .list t, ht | .bag t, ht => by simp only [Ty.isData] at ht ⊢; exact Ty.isData_inst h t ht
  | .tuple ts, ht => by simp only [Ty.isData] at ht ⊢; exact Ty.isDatas_inst h ts ht
  | .fn ps r, ht => by
    simp only [Ty.isData, Ty.inst, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isDatas_inst h ps ht.1, Ty.isData_inst h r ht.2⟩
  | .adt _ _ vs, ht => by simp only [Ty.isData] at ht ⊢; exact Ty.isDatass_inst h vs ht
  | .table k v, ht => by
    simp only [Ty.isData, Ty.inst, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isData_inst h k ht.1, Ty.isData_inst h v ht.2⟩
  | .dsl _ _, ht => by simpa [Ty.isData, Ty.inst] using ht
theorem Ty.isDatas_inst {args : List Ty} (h : ∀ t ∈ args, t.isData = true) :
    (ts : List Ty) → Ty.isDatas ts = true → Ty.isDatas (Ty.insts args ts) = true
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [Ty.isDatas, Ty.insts, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isData_inst h t ht.1, Ty.isDatas_inst h ts ht.2⟩
theorem Ty.isDatass_inst {args : List Ty} (h : ∀ t ∈ args, t.isData = true) :
    (vs : List (Alt Ty)) → Ty.isDatass vs = true → Ty.isDatass (Ty.instss args vs) = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, ht => by
    simp only [Ty.isDatass, Ty.instss, Bool.and_eq_true] at ht ⊢
    exact ⟨Ty.isDataFields_inst h ts ht.1, Ty.isDatass_inst h vs ht.2⟩
theorem Ty.isDataFields_inst {args : List Ty} (h : ∀ t ∈ args, t.isData = true) :
    (ts : List (Field Ty)) → Ty.isDataFields ts = true → Ty.isDataFields (Ty.instFields args ts) = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, ht => by
    simp only [Ty.isDataFields, Ty.instFields, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isData_inst h t ht.1, Ty.isDataFields_inst h ts ht.2⟩
end

theorem Prim.dataOf {p : Prim} {args : List Ty} (h : p.ok args = true) (hp : p.sig.dataArgs = true) :
    ∀ t ∈ args, t.isData = true := by
  exact (Prim.ok_iff.1 h).2.2 hp

theorem Prim.comparableOf {p : Prim} {args : List Ty} (h : p.ok args = true) {k : Fin p.sig.tvars.length}
    {ks : List (Fin p.sig.tvars.length)} (hp : p.sig.needsEq = k :: ks) :
    ((Ty.param k.val).inst args).comparable = true := by
  obtain ⟨hl, hc, -⟩ := Prim.ok_iff.1 h
  have hk : k.val < args.length := by have := k.isLt; omega
  simpa [Ty.inst, List.getElem?_eq_getElem hk] using hc k (by simp [hp])

abbrev Prim.dn {args : List Ty} (h : ∀ t ∈ args, t.isData = true) (t : Ty) (ht : t.isData = true := by rfl)
    (x : (t.inst args).den) : (t.inst args).den0 :=
  Ty.down _ (Ty.isData_inst h t ht) x

abbrev Prim.up {args : List Ty} (h : ∀ t ∈ args, t.isData = true) (k : Nat) (x : ((Ty.param k).inst args).den0) :
    ((Ty.param k).inst args).den :=
  Ty.up _ (Ty.isData_inst h (.param k) rfl) x

def Ty.toOption {t : Ty} : (Ty.option t).den → Option t.den
  | .inl (x, ()) => Option.some x
  | .inr _ => Option.none

def sourceOwner (sources : List (String × String × Ty)) (name : String) (t : Ty) : Option String :=
  (sources.find? fun (_, n, u) => n == name && (Ty.same t u).isSome).map (·.1)

theorem sourceOwner_mem {sources : List (String × String × Ty)} {name : String} {t : Ty} {o : String}
    (h : o ∈ sourceOwner sources name t) : (o, name, t) ∈ sources := by
  simp only [sourceOwner, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨⟨o', n, u⟩, hf, rfl⟩ := h
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, hs⟩ := hp
  obtain ⟨⟨rfl⟩, -⟩ := Option.isSome_iff_exists.1 hs
  exact List.mem_of_find?_eq_some hf

theorem resolve_sourced (services : List ServiceDecl) (externals : List ExternalV)
    (declared : List (String × ExternalDeclaredV)) :
    let sources := services.flatMap (·.sourceEntries) ++ externals.flatMap (·.sourceEntries)
    let vs := services.map (·.resolve declared (sourceOwner sources))
    ∀ v ∈ vs, ∀ sub ∈ v.subscriptions, ∀ o ∈ sub.source,
      (o, sub.name, sub.event) ∈ vs.flatMap (·.sourceEntries) ++ externals.flatMap (·.sourceEntries) := by
  intro sources vs v hv sub hsub o ho
  have hvs : vs.flatMap (·.sourceEntries) = services.flatMap (·.sourceEntries) := by
    simp only [vs, List.flatMap_map]; rfl
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hv
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hsub
  rw [hvs]
  exact sourceOwner_mem ho

def Prim.den : (p : Prim) → PrimAt p → (args : List Ty) → p.ok args = true → (p.ty.inst args).den
  | .length, _, _, _ => fun (s, ()) => Gleam.length s.1
  | .bagFromList, _, _, _ => fun (xs, ()) => xs
  | .bagInsert, _, _, _ => fun (xs, x, ()) => x :: xs
  | .bagSize, _, _, _ => fun (xs, ()) => (xs.length : Int)
  | .bagFilter, _, _, _ => fun (xs, f, ()) => xs.filter fun x => Ty.toBool (f (x, ()))
  | .bagMap, _, _, _ => fun (xs, f, ()) => xs.map fun x => f (x, ())
  | .bagCount, _, _, _ => fun (xs, f, ()) => ((xs.filter fun x => Ty.toBool (f (x, ()))).length : Int)
  | .bagSum, _, _, _ => fun (xs, f, ()) => sumBy (fun x => f (x, ())) xs
  | .bagAny, _, _, _ => fun (xs, f, ()) => Ty.ofBool (xs.any fun x => Ty.toBool (f (x, ())))
  | .bagAll, _, _, _ => fun (xs, f, ()) => Ty.ofBool (xs.all fun x => Ty.toBool (f (x, ())))
  | .bagContains, _, args, _ => fun (xs, x, ()) => Ty.ofBool (xs.any (Ty.deq ((Ty.param 0).inst args) x))
  | .bagMinBy, _, _, _ => fun (xs, f, ()) => Ty.ofPick (pick (· < ·) (fun x => f (x, ())) xs)
  | .bagMaxBy, _, _, _ => fun (xs, f, ()) => Ty.ofPick (pick (· > ·) (fun x => f (x, ())) xs)
  | .tableNew, _, _, _ => fun () => Builtin.tableEmpty
  | .tableFromList, _, _, _ => fun (pairs, ()) => pairs.foldl (fun t (k, v, ()) => Builtin.tableInsert k v t) tableEmpty
  | .tableInsert, _, _, _ => fun (t, k, v, ()) => Builtin.tableInsert k v t
  | .tableRemove, _, _, _ => fun (t, k, ()) => Builtin.tableRemove k t
  | .tableGet, _, args, _ => fun (t, k, ()) => match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | .some v => Ty.ok v
    | .none => Ty.error (e := Ty.nil) (.inl ())
  | .tableSize, _, _, _ => fun (t, ()) => (t.1.length : Int)
  | .tableKeys, _, _, _ => fun (t, ()) => t.1.map (·.1)
  | .tableValues, _, _, _ => fun (t, ()) => t.1.map (·.2)
  | .tableFilter, _, _, _ => fun (t, f, ()) => Builtin.tableFilter (fun k v => Ty.toBool (f (k, v, ()))) t
  | .tableMap, _, _, _ => fun (t, f, ()) => Builtin.tableMap (fun k v => f (k, v, ())) t
  | .tableCount, _, _, _ => fun (t, f, ()) => ((t.1.filter fun (k, v) => Ty.toBool (f (k, v, ()))).length : Int)
  | .tableAny, _, _, _ => fun (t, f, ()) => Ty.ofBool (t.1.any fun (k, v) => Ty.toBool (f (k, v, ())))
  | .tableAll, _, _, _ => fun (t, f, ()) => Ty.ofBool (t.1.all fun (k, v) => Ty.toBool (f (k, v, ())))
  | .dateFromEpochDay, _, _, _ => fun (n, ()) => n
  | .dateAddDays, _, _, _ => fun (d, n, ()) => @HAdd.hAdd Int Int Int _ d n
  | .dateDaysBetween, _, _, _ => fun (a, b, ()) => @HSub.hSub Int Int Int _ b a
  | .durationMilliseconds, _, _, _ => fun (n, ()) => n
  | .durationSeconds, _, _, _ => fun (n, ()) => @HMul.hMul Int Int Int _ n 1000
  | .durationMinutes, _, _, _ => fun (n, ()) => @HMul.hMul Int Int Int _ n 60000
  | .durationHours, _, _, _ => fun (n, ()) => @HMul.hMul Int Int Int _ n 3600000
  | .durationAdd, _, _, _ => fun (a, b, ()) => @HAdd.hAdd Int Int Int _ a b
  | .instantAdd, _, _, _ => fun (d, n, ()) => @HAdd.hAdd Int Int Int _ d n
  | .instantDiff, _, _, _ => fun (a, b, ()) => @HSub.hSub Int Int Int _ b a
  | .instantIsBefore, _, _, _ => fun (a, b, ()) => Ty.ofBool (decide ((show Int from a) < (show Int from b)))
  | .instantIsAfter, _, _, _ => fun (a, b, ()) => Ty.ofBool (decide ((show Int from b) < (show Int from a)))
  | .require, _, _, _ => fun (holds, rejection, next, ()) => if Ty.toBool holds then next () else Ty.error rejection
  | .rule, ⟨pl, _⟩, _, _ => fun (name, holds, ()) => { name, holds, place := pl }
  | .spec, _, _, _ => fun (services, externals, ()) =>
    let services : List ServiceDecl := services
    let externals : List ExternalV := externals
    let declared := externals.flatMap fun x => x.declarations.map (x.name, ·)
    let sources := services.flatMap (·.sourceEntries) ++ externals.flatMap (·.sourceEntries)
    ⟨services.map (·.resolve declared (sourceOwner sources)), externals, resolve_sourced services externals declared,
      by simp [ServiceDecl.resolve, declared]⟩
  | .service, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (name, initial, apply, declarations, subscriptions, machines, reactions, invariants, responses, cascade, scenarios, ()) =>
    let R := (Ty.param 0).inst args
    let E := (Ty.param 1).inst args
    let C := (Ty.param 2).inst args
    let declarations : List (DeclaredV R E C) := declarations
    let v : ServiceDecl :=
      { name := name.1, records := R, event := E, caller := C,
        initial := Prim.dn d (.param 0) rfl initial, apply,
        declarations, subscriptions, machines, reactions,
        invariants, responses, cascade, scenarios, place := pl }
    Subtype.mk (p := fun (v : ServiceDecl) => v.records = R) v rfl
  | .anyService, _, _, _ => fun (v, ()) => v.1
  | .command, ⟨pl, name⟩, args, _ =>
    fun (callers, accepts, decide, ensures, ()) =>
    Subtype.mk (p := fun (x : CommandV _ _ _) => x.input = (Ty.param 3).inst args ∧ x.rejection = (Ty.param 4).inst args)
    { name := name.1, input := (Ty.param 3).inst args, rejection := (Ty.param 4).inst args,
      callers, accepts, decide, ensures, place := pl } ⟨rfl, rfl⟩
  | .query, ⟨pl, name⟩, args, _ =>
    fun (callers, accepts, resolve, ()) =>
    Subtype.mk (p := fun (x : QueryV _ _) => x.input = (Ty.param 2).inst args ∧ x.output = (Ty.param 3).inst args)
    { name := name.1, input := (Ty.param 2).inst args, output := (Ty.param 3).inst args,
      callers, accepts, resolve, place := pl } ⟨rfl, rfl⟩
  | .outside, _, _, h => let d := Prim.dataOf h rfl
    fun (first, others, ()) => (Prim.dn d (.param 0) rfl first :: Prim.dn d (.list (.param 0)) rfl others).map fun c => .inl (c, ())
  | .own, _, _, _ => fun () => [.inr (.inl ())]
  | .outsideAndOwn, _, _, h => let d := Prim.dataOf h rfl
    fun (first, others, ()) =>
      (Prim.dn d (.param 0) rfl first :: Prim.dn d (.list (.param 0)) rfl others).map (fun c => .inl (c, ())) ++ [.inr (.inl ())]
  | .declareCommand, _, _, _ => fun (x, ()) => .command x.1
  | .declareQuery, _, _, _ => fun (x, ()) => .query x.1
  | .declareSource, ⟨pl, _⟩, args, _ => fun (name, ()) => .source name ((Ty.param 3).inst args) pl
  | .declareExternalCommand, ⟨pl, _⟩, args, _ => fun (name, ()) =>
    .externalCommand name ((Ty.param 0).inst args) ((Ty.param 1).inst args) ((Ty.param 2).inst args) pl
  | .declareExternalQuery, ⟨pl, _⟩, args, _ => fun ((name, holds), ()) =>
    .externalQuery name ((Ty.param 0).inst args) ((Ty.param 1).inst args) holds pl
  | .machine, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (name, instances, initial, on, tm, effect, invariants, ()) =>
    Subtype.mk (p := fun (m : MachineV _ _) => m.key = (Ty.param 2).inst args ∧ m.state = (Ty.param 3).inst args)
    { name := name.1, key := (Ty.param 2).inst args, state := (Ty.param 3).inst args,
      instances, initial := Prim.dn d (.param 3) rfl initial, on, timers := tm, effect, invariants, place := pl } ⟨rfl, rfl⟩
  | .timers, _, _, _ => fun (due, firing, ()) => some ⟨due, firing⟩
  | .noTimers, _, _, _ => fun () => none
  | .anyMachine, _, _, _ => fun (m, ()) => m.1
  | .lateByAtMost, ⟨pl, _⟩, _, _ => fun (late, ()) => .lateByAtMost late pl
  | .noBound, _, _, _ => fun () => .noBound
  | .reaction, ⟨pl, _⟩, _, _ => fun (name, react, ()) => { name := name.1, react, place := pl }
  | .external, ⟨pl, _⟩, args, _ => fun (_, name, declarations, ()) =>
    ⟨name.1, (Ty.param 0).inst args, declarations.filterMap DeclaredV.external?, pl⟩
  | .externalCommand, ⟨_, name⟩, _, _ => fun () => name.1
  | .externalQuery, ⟨_, name⟩, _, _ => fun (ensures, ()) => (name.1, ensures)
  | .source, _, _, _ => fun (name, ()) => name.1
  | .requestCommand, _, args, h => let d := Prim.dataOf h rfl
    fun (name, input, onAnswer, ()) => .request
    { name, input := (Ty.param 1).inst args, output := (Ty.param 2).inst args,
      rejection := some ((Ty.param 3).inst args), value := Prim.dn d (.param 1) rfl input, ensures := .command,
      onAnswer }
  | .requestQuery, _, args, h => let d := Prim.dataOf h rfl
    fun ((name, ensures), input, onAnswer, ()) =>
    .request
    { name, input := (Ty.param 1).inst args, output := (Ty.param 2).inst args, rejection := none,
      value := Prim.dn d (.param 1) rfl input, ensures := .query ensures, onAnswer }
  | .sendCommand, _, args, h => let d := Prim.dataOf h rfl
    fun (c, input, onAnswer, ()) =>
    let c : CommandOf ((Ty.param 0).inst args) ((Ty.param 1).inst args) ((Ty.param 2).inst args)
      ((Ty.param 3).inst args) ((Ty.param 4).inst args) := c
    .own (.command c.1.name ((Ty.param 2).inst args) _ _ (Prim.dn d (.param 3) rfl input) onAnswer)
  | .sendQuery, _, args, h => let d := Prim.dataOf h rfl
    fun (q, input, onAnswer, ()) =>
    let q : QueryOf ((Ty.param 0).inst args) ((Ty.param 2).inst args) ((Ty.param 3).inst args)
      ((Ty.param 4).inst args) := q
    .own (.query q.1.name ((Ty.param 2).inst args) _ _ (Prim.dn d (.param 3) rfl input) onAnswer)
  | .subscribe, ⟨pl, _⟩, args, _ => fun (name, wrap, ()) =>
    { name, event := (Ty.param 1).inst args, wrap, place := pl }
  | .model, ⟨pl, _⟩, _, _ => fun (resourceLimit, tries, bs, scopes, ()) => { scopes, resourceLimit, tries, budgets := bs, place := pl }
  | .scope, ⟨pl, _⟩, args, _ => fun (v, b, ex, sr, ()) =>
    let v : { v : ServiceDecl // v.records = (Ty.param 0).inst args } := v
    let b : Int × List (BoundV ((Ty.param 0).inst args)) × SpecPlace := b
    let ex : ExploreV := ex
    { service := v.1.name, records := (Ty.param 0).inst args, atMost := b.1, except := b.2.1, steps := sr.1,
      exploreDepth := ex.depth, exploreStates := ex.states, itemsAtMost := ex.itemsAtMost, waits := ex.waits,
      values := ex.values, place := pl, boundsPlace := b.2.2, explorePlace := ex.place, searchPlace := sr.2 }
  | .bounds, ⟨pl, _⟩, _, _ => fun (most, except, ()) => (most, except, pl)
  | .explore, ⟨pl, _⟩, _, _ => fun (depth, states, itemsAtMost, waits, vs, ()) =>
    { depth, states, itemsAtMost, waits, values := vs, place := pl }
  | .search, ⟨pl, _⟩, _, _ => fun (steps, ()) => (steps, pl)
  | .values, ⟨pl, _⟩, _, _ => fun (input, ints, strings, dates, outsideIds, ()) =>
    ⟨_, input.1, input.2.1, input.2.2, ints, strings, dates, outsideIds, pl⟩
  | .commandInput, _, args, _ => fun (x, ()) => ⟨(Ty.param 1).inst args, (Ty.param 2).inst args, .command x.1⟩
  | .queryInput, _, args, _ => fun (x, ()) => ⟨Ty.nil, (Ty.param 1).inst args, .query x.1⟩
  | .sourceInput, ⟨pl, _⟩, args, _ => fun (name, ()) => ⟨Ty.nil, Ty.nil, .source name ((Ty.param 1).inst args) pl⟩
  | .externalCommandInput, ⟨pl, _⟩, args, _ => fun (name, ()) =>
    ⟨Ty.nil, Ty.nil, .externalCommand name ((Ty.param 1).inst args) ((Ty.param 2).inst args) ((Ty.param 3).inst args) pl⟩
  | .externalQueryInput, ⟨pl, _⟩, args, _ => fun ((name, holds), ()) =>
    ⟨Ty.nil, Ty.nil, .externalQuery name ((Ty.param 1).inst args) ((Ty.param 2).inst args) holds pl⟩
  | .budgets, _, _, _ => fun (questions, states, transitions, ()) =>
    let limit (m : Measure) : Option (Int × SpecPlace) → List BudgetV
      | some (n, pl) => [⟨m, n, pl⟩]
      | none => []
    limit .questions questions ++ limit .states states ++ limit .transitions transitions
  | .atMost, ⟨pl, _⟩, _, _ => fun (n, ()) => some (n, pl)
  | .noLimit, _, _, _ => fun () => none
  | .bound, ⟨pl, _⟩, _, _ => fun (of, most, ()) => { of, atMost := most, place := pl }
  | .tableField, _, args, _ => fun (field, ()) => .table ((Ty.param 1).inst args) ((Ty.param 2).inst args) field
  | .bagField, _, args, _ => fun (field, ()) => .bag ((Ty.param 1).inst args) field
  | .listField, _, args, _ => fun (field, ()) => .list ((Ty.param 1).inst args) field
  | .machineInstances, _, args, _ => fun (m, ()) => .instances m.1.name ((Ty.param 2).inst args) ((Ty.param 3).inst args)
  | .response, ⟨pl, _⟩, _, _ => fun (name, after, then_, within, deadline, ()) => { name := name.1, after, then_, within, deadline, place := pl }
  | .scenario, ⟨pl, _⟩, _, _ => fun (name, first, others, ()) => { name := name.1, steps := first :: others, place := pl }
  | .stepCommand, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (c, caller, input, ()) =>
    let c : CommandOf ((Ty.param 0).inst args) ((Ty.param 1).inst args) ((Ty.param 2).inst args)
      ((Ty.param 3).inst args) ((Ty.param 4).inst args) := c
    .command c.1 (Prim.dn d (.param 2) rfl caller) (cast (congrArg Ty.den0 c.2.1.symm) (Prim.dn d (.param 3) rfl input))
      (fun _ => []) pl
  | .stepCommandThen, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (c, caller, input, next, ()) =>
    let c : CommandOf ((Ty.param 0).inst args) ((Ty.param 1).inst args) ((Ty.param 2).inst args)
      ((Ty.param 3).inst args) ((Ty.param 4).inst args) := c
    .command c.1 (Prim.dn d (.param 2) rfl caller) (cast (congrArg Ty.den0 c.2.1.symm) (Prim.dn d (.param 3) rfl input))
      (fun n => next (n, ())) pl
  | .stepQuery, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (q, caller, input, ()) =>
    let q : QueryOf ((Ty.param 0).inst args) ((Ty.param 2).inst args) ((Ty.param 3).inst args)
      ((Ty.param 4).inst args) := q
    .query q.1 (Prim.dn d (.param 2) rfl caller) (cast (congrArg Ty.den0 q.2.1.symm) (Prim.dn d (.param 3) rfl input)) pl
  | .stepWait, ⟨pl, _⟩, _, _ => fun (ms, ()) => .wait ms pl
  | .stepTimer, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (m, key, ()) =>
    let m : { m : MachineV ((Ty.param 0).inst args) ((Ty.param 1).inst args) //
      m.key = (Ty.param 3).inst args ∧ m.state = (Ty.param 4).inst args } := m
    .timer m.1 (cast (congrArg Ty.den0 m.2.1.symm) (Prim.dn d (.param 3) rfl key)) pl
  | .stepAnswerCommand, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (name, requester, value, ()) =>
    .answer name ((Ty.param 3).inst args) ((Ty.param 4).inst args) (some ((Ty.param 5).inst args)) requester
      ⟨_, Prim.dn d (.result (.param 4) (.param 5)) rfl value⟩ pl
  | .stepAnswerQuery, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun ((name, _), requester, value, ()) =>
    .answer name ((Ty.param 3).inst args) ((Ty.param 4).inst args) none requester ⟨_, Prim.dn d (.param 4) rfl value⟩ pl
  | .stepEvent, ⟨pl, _⟩, args, h => let d := Prim.dataOf h rfl
    fun (name, value, ()) => .event name ⟨(Ty.param 3).inst args, Prim.dn d (.param 3) rfl value⟩ pl
  | .fromMachine, _, args, h => let d := Prim.dataOf h rfl
    fun (m, key, ()) =>
    let m : { m : MachineV ((Ty.param 0).inst args) ((Ty.param 1).inst args) //
      m.key = (Ty.param 2).inst args ∧ m.state = (Ty.param 3).inst args } := m
    .machine m.1.name ⟨(Ty.param 2).inst args, Prim.dn d (.param 2) rfl key⟩
  | .fromReaction, _, args, _ => fun (x, ()) =>
    let x : ReactionV ((Ty.param 0).inst args) ((Ty.param 1).inst args) := x
    .reaction x.name
  | .fresh, _, _, _ => fun (step, label, ()) => IdV.fresh step label
  | .outsideId, _, _, _ => fun (name, ()) => IdV.named name
  | .tableLookup, _, args, _ => fun (t, k, rejection, next, ()) => match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | .some v => next (v, ())
    | .none => Ty.error rejection

section Examples
open Ty (ofBool toBool)

private def I (x : Int) : Int := x
private def pos (x : Int) : Ty.bool.den := ofBool (decide (0 < x))
private def isOk {a e : Ty} : (Ty.result a e).den → Option a.den
  | .inl (x, ()) => .some x
  | .inr _ => .none
private def pickFailure {a : Ty} : (Ty.result a .pickError).den → Option Bool
  | .inr (.inl (.inl (), ())) => .some false
  | .inr (.inl (.inr _, ())) => .some true
  | .inl _ => .none
private def table : (Ty.table .int .str).den := ⟨[((1 : Int), (str! "a")), ((2 : Int), (str! "bb"))], by simp [KeysUnique, Ty.semWith]⟩

example : Prim.length.den default [] rfl (str! "e\u0301", ()) = (2 : Int) := rfl
example : Prim.bagFromList.den default [.int] rfl (([1, 1, 2] : List Int), ()) = ([1, 1, 2] : List Int) := rfl
example : Prim.bagInsert.den default [.int] rfl (([1] : List Int), (1 : Int), ()) = ([1, 1] : List Int) := rfl
example : Prim.bagSize.den default [.int] rfl (([1, 1, 2] : List Int), ()) = (3 : Int) := rfl
example : Prim.bagFilter.den default [.int] rfl (([-1, 2, 3] : List Int), fun (x, ()) => pos x, ()) = ([2, 3] : List Int) := rfl
example : Prim.bagMap.den default [.int, .int] rfl (([1, 2] : List Int), fun (x, ()) => I x * 10, ()) = ([10, 20] : List Int) := rfl
example : Prim.bagCount.den default [.int] rfl (([-1, 2, 3] : List Int), fun (x, ()) => pos x, ()) = (2 : Int) := rfl
example : Prim.bagSum.den default [.int] rfl (([1, 2, 3] : List Int), fun (x, ()) => I x * 10, ()) = (60 : Int) := rfl
example : toBool (Prim.bagAny.den default [.int] rfl (([-1, 2] : List Int), fun (x, ()) => pos x, ())) = true := rfl
example : toBool (Prim.bagAll.den default [.int] rfl (([-1, 2] : List Int), fun (x, ()) => pos x, ())) = false := rfl
example : toBool (Prim.bagContains.den default [.int] rfl (([1, 2] : List Int), (2 : Int), ())) = true := rfl
example : isOk (Prim.bagMinBy.den default [.str] rfl (([(str! "bb"), (str! "a")] : List Str), fun (s, ()) => (s.1.length : Int), ())) = .some (str! "a") := rfl
example : pickFailure (Prim.bagMinBy.den default [.str] rfl (([] : List Str), fun (s, ()) => (s.1.length : Int), ())) = .some false := rfl
example : pickFailure (Prim.bagMinBy.den default [.str] rfl (([(str! "a"), (str! "b")] : List Str), fun (s, ()) => (s.1.length : Int), ())) = .some true := rfl
example : isOk (Prim.bagMaxBy.den default [.str] rfl (([(str! "bb"), (str! "a")] : List Str), fun (s, ()) => (s.1.length : Int), ())) = .some (str! "bb") := rfl
example : (Prim.tableNew.den default [.int, .str] rfl ()).1 = ([] : List (Int × Str)) := rfl
example : (Prim.tableFromList.den default [.int, .str] rfl (([((1 : Int), (str! "a"), ()), ((1 : Int), (str! "b"), ())] : List (Int × Str × Unit)), ())).1 = ([(1, (str! "b"))] : List (Int × Str)) := rfl
example : (Prim.tableInsert.den default [.int, .str] rfl (table, (1 : Int), (str! "c"), ())).1 = ([(2, (str! "bb")), (1, (str! "c"))] : List (Int × Str)) := rfl
example : (Prim.tableInsert.den default [.int, .str] rfl (table, (3 : Int), (str! "c"), ())).1 = ([(1, (str! "a")), (2, (str! "bb")), (3, (str! "c"))] : List (Int × Str)) := rfl
example : (Prim.tableRemove.den default [.int, .str] rfl (table, (1 : Int), ())).1 = ([(2, (str! "bb"))] : List (Int × Str)) := rfl
example : Prim.tableGet.den default [.int, .str] rfl (table, (2 : Int), ()) = Ty.ok (a := .str) (e := Ty.nil) (str! "bb") := rfl
example : Prim.tableGet.den default [.int, .str] rfl (table, (3 : Int), ()) = Ty.error (a := .str) (e := Ty.nil) (.inl ()) := rfl
example : Prim.tableSize.den default [.int, .str] rfl (table, ()) = (2 : Int) := rfl
example : Prim.tableKeys.den default [.int, .str] rfl (table, ()) = ([1, 2] : List Int) := rfl
example : Prim.tableValues.den default [.int, .str] rfl (table, ()) = [(str! "a"), (str! "bb")] := rfl
example : (Prim.tableFilter.den default [.int, .str] rfl (table, fun (k, _, ()) => pos (I k - 1), ())).1 = ([(2, (str! "bb"))] : List (Int × Str)) := rfl
example : (Prim.tableMap.den default [.int, .str, .int] rfl (table, fun (_, v, ()) => (v.1.length : Int), ())).1 =
  ([(1, 1), (2, 2)] : List (Int × Int)) := rfl
example : Prim.tableCount.den default [.int, .str] rfl (table, fun (k, _, ()) => pos k, ()) = (2 : Int) := rfl
example : toBool (Prim.tableAny.den default [.int, .str] rfl (table, fun (k, _, ()) => pos (I k - 1), ())) = true := rfl
example : toBool (Prim.tableAll.den default [.int, .str] rfl (table, fun (k, _, ()) => pos (I k - 1), ())) = false := rfl
example : Prim.dateFromEpochDay.den default [] rfl ((-1 : Int), ()) = (-1 : Int) := rfl
example : Prim.dateAddDays.den default [] rfl ((100 : Int), (-3 : Int), ()) = (97 : Int) := rfl
example : Prim.dateDaysBetween.den default [] rfl ((100 : Int), (97 : Int), ()) = (-3 : Int) := rfl
example : isOk (Prim.require.den default [.int, .str] rfl (ofBool true, (str! "r"), fun () => Ty.ok (e := .str) (1 : Int), ()))
  = .some (1 : Int) := rfl
example : Prim.require.den default [.int, .str] rfl (ofBool false, (str! "r"), fun () => Ty.ok (e := .str) (1 : Int), ()) =
  Ty.error (a := .int) (e := .str) (str! "r") := rfl
example : isOk (Prim.tableLookup.den default [.int, .str, .str, .str] rfl (table, (2 : Int), (str! "r"), fun (v, ()) => Ty.ok (e := .str) v, ()))
  = .some (str! "bb") := rfl
example : Prim.tableLookup.den default [.int, .str, .str, .str] rfl (table, (3 : Int), (str! "r"), fun (v, ()) => Ty.ok (e := .str) v, ()) =
  Ty.error (a := .str) (e := .str) (str! "r") := rfl

end Examples

end Tazuna.Ir
