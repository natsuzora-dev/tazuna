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
theorem Ty.isStructureFree_inst {args : List Ty} (h : ∀ t ∈ args, t.isStructureFree = true) :
    (t : Ty) → t.isStructureFree = true → (t.inst args).isStructureFree = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .param k, _ => by
    simp only [Ty.inst]
    cases e : args[k]? with
    | none => rfl
    | some u => exact h u (List.mem_of_getElem? e)
  | .list t, ht | .bag t, ht => by simp only [Ty.isStructureFree] at ht ⊢; exact Ty.isStructureFree_inst h t ht
  | .tuple ts, ht => by simp only [Ty.isStructureFree] at ht ⊢; exact Ty.isStructureFrees_inst h ts ht
  | .fn ps r, ht => by
    simp only [Ty.isStructureFree, Ty.inst, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isStructureFrees_inst h ps ht.1, Ty.isStructureFree_inst h r ht.2⟩
  | .adt _ _ vs, ht => by simp only [Ty.isStructureFree] at ht ⊢; exact Ty.isStructureFreess_inst h vs ht
  | .table k v, ht => by
    simp only [Ty.isStructureFree, Ty.inst, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isStructureFree_inst h k ht.1, Ty.isStructureFree_inst h v ht.2⟩
  | .dsl _ _, ht => by simpa [Ty.isStructureFree, Ty.inst] using ht
theorem Ty.isStructureFrees_inst {args : List Ty} (h : ∀ t ∈ args, t.isStructureFree = true) :
    (ts : List Ty) → Ty.isStructureFrees ts = true → Ty.isStructureFrees (Ty.insts args ts) = true
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [Ty.isStructureFrees, Ty.insts, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isStructureFree_inst h t ht.1, Ty.isStructureFrees_inst h ts ht.2⟩
theorem Ty.isStructureFreess_inst {args : List Ty} (h : ∀ t ∈ args, t.isStructureFree = true) :
    (vs : List (Alt Ty)) → Ty.isStructureFreess vs = true → Ty.isStructureFreess (Ty.instss args vs) = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, ht => by
    simp only [Ty.isStructureFreess, Ty.instss, Bool.and_eq_true] at ht ⊢
    exact ⟨Ty.isStructureFreeFields_inst h ts ht.1, Ty.isStructureFreess_inst h vs ht.2⟩
theorem Ty.isStructureFreeFields_inst {args : List Ty} (h : ∀ t ∈ args, t.isStructureFree = true) :
    (ts : List (Field Ty)) → Ty.isStructureFreeFields ts = true → Ty.isStructureFreeFields (Ty.instFields args ts) = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, ht => by
    simp only [Ty.isStructureFreeFields, Ty.instFields, Bool.and_eq_true] at ht ⊢; exact ⟨Ty.isStructureFree_inst h t ht.1, Ty.isStructureFreeFields_inst h ts ht.2⟩
end

theorem Prim.structureFreeOf {p : Prim} {args : List Ty} (h : p.ok args = true) (hp : p.sig.structureFreeArgs = true) :
    ∀ t ∈ args, t.isStructureFree = true := by
  exact (Prim.ok_iff.1 h).2.2 hp

theorem Prim.comparableOf {p : Prim} {args : List Ty} (h : p.ok args = true) {k : Fin p.sig.tvars.length}
    {ks : List (Fin p.sig.tvars.length)} (hp : p.sig.needsEq = k :: ks) :
    ((Ty.param k.val).inst args).comparable = true := by
  obtain ⟨hl, hc, -⟩ := Prim.ok_iff.1 h
  have hk : k.val < args.length := by have := k.isLt; omega
  simpa [Ty.inst, List.getElem?_eq_getElem hk] using hc k (by simp [hp])

abbrev Prim.dn {args : List Ty} (h : ∀ t ∈ args, t.isStructureFree = true) (t : Ty) (ht : t.isStructureFree = true := by rfl)
    (x : (t.inst args).den) : (t.inst args).den0 :=
  Ty.down _ (Ty.isStructureFree_inst h t ht) x

abbrev Prim.up {args : List Ty} (h : ∀ t ∈ args, t.isStructureFree = true) (k : Nat) (x : ((Ty.param k).inst args).den0) :
    ((Ty.param k).inst args).den :=
  Ty.up _ (Ty.isStructureFree_inst h (.param k) rfl) x

def Ty.toOption {t : Ty} : (Ty.option t).den → Option t.den
  | .inl (x, ()) => Option.some x
  | .inr _ => Option.none

def topicOwner (topics : List (String × HandleName × Ty)) (name : HandleName) (t : Ty) : Option String :=
  (topics.find? fun (_, n, u) => n == name && (Ty.same t u).isSome).map (·.1)

theorem topicOwner_mem {topics : List (String × HandleName × Ty)} {name : HandleName} {t : Ty} {o : String}
    (h : o ∈ topicOwner topics name t) : (o, name, t) ∈ topics := by
  simp only [topicOwner, Option.mem_def, Option.map_eq_some_iff] at h
  obtain ⟨⟨o', n, u⟩, hf, rfl⟩ := h
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, hs⟩ := hp
  obtain ⟨⟨rfl⟩, -⟩ := Option.isSome_iff_exists.1 hs
  exact List.mem_of_find?_eq_some hf

theorem resolve_topicsDeclared (services : List ServiceDecl) (externals : List ExternalV)
    (declared : List (String × ExternalDeclaredV)) :
    let topics := services.flatMap (·.topicEntries) ++ externals.flatMap (·.topicEntries)
    let vs := services.map (·.resolve declared (topicOwner topics))
    ∀ v ∈ vs, ∀ sub ∈ v.subscriptions, ∀ o ∈ sub.declaredBy,
      (o, sub.handle, sub.event) ∈ vs.flatMap (·.topicEntries) ++ externals.flatMap (·.topicEntries) := by
  intro topics vs v hv sub hsub o ho
  have hvs : vs.flatMap (·.topicEntries) = services.flatMap (·.topicEntries) := by
    simp only [vs, List.flatMap_map]; rfl
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hv
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hsub
  rw [hvs]
  exact topicOwner_mem ho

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
    let topics := services.flatMap (·.topicEntries) ++ externals.flatMap (·.topicEntries)
    ⟨services.map (·.resolve declared (topicOwner topics)), externals, resolve_topicsDeclared services externals declared,
      by simp [ServiceDecl.resolve, declared]⟩
  | .service, ⟨pl, _⟩, args, h => let d := Prim.structureFreeOf h rfl
    fun (name, initial, apply, declarations, subscriptions, machines, reactions, invariants, deadlines, cascadeLimit, ()) =>
    let R := (Ty.param 0).inst args
    let E := (Ty.param 1).inst args
    let C := (Ty.param 2).inst args
    let declarations : List (DeclaredV R E C) := declarations
    let v : ServiceDecl :=
      { name := name.1, records := R, event := E, caller := C,
        initial := Prim.dn d (.param 0) rfl initial, apply,
        declarations, subscriptions, machines, reactions,
        invariants, deadlines, cascadeLimit, place := pl }
    Subtype.mk (p := fun (v : ServiceDecl) => v.records = R) v rfl
  | .anyService, _, _, _ => fun (v, ()) => v.1
  | .command, ⟨pl, name⟩, args, _ =>
    fun (callers, validates, decide, ensures, ()) =>
    Subtype.mk (p := fun (x : CommandV _ _ _) => x.payload = (Ty.param 3).inst args ∧ x.rejection = (Ty.param 4).inst args)
    { handle := name, payload := (Ty.param 3).inst args, rejection := (Ty.param 4).inst args,
      reach := (Ty.param 5).inst args, callers := callers.1, own := callers.2, validates, decide, ensures, place := pl }
    ⟨rfl, rfl⟩
  | .query, ⟨pl, name⟩, args, _ =>
    fun (callers, validates, resolve, ()) =>
    Subtype.mk (p := fun (x : QueryV _ _) => x.payload = (Ty.param 2).inst args ∧ x.result = (Ty.param 3).inst args)
    { handle := name, payload := (Ty.param 2).inst args, result := (Ty.param 3).inst args,
      reach := (Ty.param 4).inst args, callers := callers.1, own := callers.2, validates, resolve, place := pl }
    ⟨rfl, rfl⟩
  | .outside, _, _, h => let d := Prim.structureFreeOf h rfl
    fun (first, others, ()) =>
      ⟨(Prim.dn d (.param 0) rfl first :: Prim.dn d (.list (.param 0)) rfl others).map fun c => .inl (c, ()),
        fun h => by simp [Ty.inst, Ty.insts, Ty.outsideOnly, Ty.ownAllowed] at h⟩
  | .own, _, _, _ => fun () => ⟨[.inr (.inl ())], fun _ => rfl⟩
  | .outsideAndOwn, _, _, h => let d := Prim.structureFreeOf h rfl
    fun (first, others, ()) =>
      ⟨(Prim.dn d (.param 0) rfl first :: Prim.dn d (.list (.param 0)) rfl others).map (fun c => .inl (c, ())) ++ [.inr (.inl ())],
        fun _ => List.any_eq_true.2 ⟨.inr (.inl ()), List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩⟩
  | .declareCommand, _, _, _ => fun (x, ()) => .command x.1
  | .declareQuery, _, _, _ => fun (x, ()) => .query x.1
  | .declareTopic, ⟨pl, _⟩, args, _ => fun (name, ()) => .topic name ((Ty.param 3).inst args) pl
  | .declareExternalCommand, ⟨pl, _⟩, args, _ => fun (name, ()) =>
    .externalCommand name ((Ty.param 0).inst args) ((Ty.param 1).inst args) ((Ty.param 2).inst args) pl
  | .declareExternalQuery, ⟨pl, _⟩, args, _ => fun ((name, holds), ()) =>
    .externalQuery name ((Ty.param 0).inst args) ((Ty.param 1).inst args) holds pl
  | .machine, ⟨pl, _⟩, args, h => let d := Prim.structureFreeOf h rfl
    fun (name, instances, initial, on, tm, entry, invariants, ()) =>
    Subtype.mk (p := fun (m : MachineV _ _) => m.key = (Ty.param 2).inst args ∧ m.state = (Ty.param 3).inst args)
    { name := name.1, key := (Ty.param 2).inst args, state := (Ty.param 3).inst args,
      instances, initial := Prim.dn d (.param 3) rfl initial, on, timers := tm, entry, invariants, place := pl } ⟨rfl, rfl⟩
  | .timers, _, _, _ => fun (due, lateness, ()) => some ⟨due, lateness⟩
  | .noTimers, _, _, _ => fun () => none
  | .anyMachine, _, _, _ => fun (m, ()) => m.1
  | .lateByAtMost, ⟨pl, _⟩, _, _ => fun (late, ()) => .lateByAtMost late pl
  | .unbounded, _, _, _ => fun () => .unbounded
  | .reaction, ⟨pl, _⟩, _, _ => fun (name, react, ()) => { name := name.1, react, place := pl }
  | .external, ⟨pl, _⟩, _, _ => fun (name, declarations, ()) =>
    ⟨name.1, declarations.filterMap DeclaredV.external?, pl⟩
  | .externalCommand, ⟨_, name⟩, _, _ => fun () => name
  | .externalQuery, ⟨_, name⟩, _, _ => fun (ensures, ()) => (name, ensures)
  | .topic, ⟨_, name⟩, _, _ => fun () => name
  | .requestExternalCommand, _, args, h => let d := Prim.structureFreeOf h rfl
    fun (name, payload, onResponse, ()) => .external
    { handle := name, payload := (Ty.param 1).inst args, result := (Ty.param 2).inst args,
      rejection := some ((Ty.param 3).inst args), value := Prim.dn d (.param 1) rfl payload, ensures := .command,
      onResponse }
  | .requestExternalQuery, _, args, h => let d := Prim.structureFreeOf h rfl
    fun ((name, ensures), payload, onResponse, ()) =>
    .external
    { handle := name, payload := (Ty.param 1).inst args, result := (Ty.param 2).inst args, rejection := none,
      value := Prim.dn d (.param 1) rfl payload, ensures := .query ensures, onResponse }
  | .requestCommand, _, args, h => let d := Prim.structureFreeOf h rfl
    fun (c, payload, onResponse, ()) =>
    let c : CommandOf ((Ty.param 0).inst args) ((Ty.param 1).inst args) ((Ty.param 2).inst args)
      ((Ty.param 3).inst args) ((Ty.param 4).inst args) := c
    .own (.command c.1.handle ((Ty.param 2).inst args) _ _ (Prim.dn d (.param 3) rfl payload) onResponse)
  | .requestQuery, _, args, h => let d := Prim.structureFreeOf h rfl
    fun (q, payload, onResponse, ()) =>
    let q : QueryOf ((Ty.param 0).inst args) ((Ty.param 2).inst args) ((Ty.param 3).inst args)
      ((Ty.param 4).inst args) := q
    .own (.query q.1.handle ((Ty.param 2).inst args) _ _ (Prim.dn d (.param 3) rfl payload) onResponse)
  | .subscribe, ⟨pl, _⟩, args, _ => fun (name, wrap, ()) =>
    { handle := name, event := (Ty.param 1).inst args, wrap, place := pl }
  | .model, ⟨pl, _⟩, _, _ => fun (resourceLimit, tryLimit, bs, scopes, ()) => { scopes, resourceLimit, tryLimit, budgets := bs, place := pl }
  | .scope, ⟨pl, _⟩, args, _ => fun (v, b, ex, sr, ()) =>
    let v : { v : ServiceDecl // v.records = (Ty.param 0).inst args } := v
    let b : Int × List (SpecPlace ⊕ BoundV ((Ty.param 0).inst args)) × SpecPlace := b
    let ex : ExploreV := ex
    { service := v.1.name, records := (Ty.param 0).inst args, maxItems := b.1, except := b.2.1.filterMap Sum.getRight?,
      notCollections := b.2.1.filterMap Sum.getLeft?, maxSteps := sr.1,
      maxDepth := ex.maxDepth, maxStates := ex.maxStates, advances := ex.advances,
      values := ex.values, valuesExcept := ex.valuesExcept, place := pl, boundsPlace := b.2.2, explorePlace := ex.place, searchPlace := sr.2 }
  | .bounds, ⟨pl, _⟩, _, _ => fun (most, except, ()) => (most, except, pl)
  | .explore, ⟨pl, _⟩, _, _ => fun (maxDepth, maxStates, advances, vs, except, ()) =>
    { maxDepth, maxStates, advances, values := vs, valuesExcept := except, place := pl }
  | .search, ⟨pl, _⟩, _, _ => fun (steps, ()) => (steps, pl)
  | .values, ⟨pl, _⟩, _, _ => fun (ints, strings, dates, outsideIds, ()) => ⟨ints, strings, dates, outsideIds, pl⟩
  | .valuesFor, ⟨pl, _⟩, _, _ => fun (payload, vs, ()) => ⟨_, payload.1, payload.2.1, payload.2.2, vs, pl⟩
  | .commandInput, _, args, _ => fun (x, ()) => ⟨(Ty.param 1).inst args, (Ty.param 2).inst args, .command x.1⟩
  | .queryInput, _, args, _ => fun (x, ()) => ⟨Ty.nil, (Ty.param 1).inst args, .query x.1⟩
  | .topicInput, ⟨pl, _⟩, args, _ => fun (name, ()) => ⟨Ty.nil, Ty.nil, .topic name ((Ty.param 1).inst args) pl⟩
  | .externalCommandInput, ⟨pl, _⟩, args, _ => fun (name, ()) =>
    ⟨Ty.nil, Ty.nil, .externalCommand name ((Ty.param 1).inst args) ((Ty.param 2).inst args) ((Ty.param 3).inst args) pl⟩
  | .externalQueryInput, ⟨pl, _⟩, args, _ => fun ((name, holds), ()) =>
    ⟨Ty.nil, Ty.nil, .externalQuery name ((Ty.param 1).inst args) ((Ty.param 2).inst args) holds pl⟩
  | .budgets, ⟨pl, _⟩, _, _ => fun (questions, states, stepsRun, ()) =>
    let limit (m : Measure) (n : (Ty.option .int).den) : List BudgetV := (Ty.toOption n).toList.map (⟨m, ·, pl⟩)
    limit .questions questions ++ limit .states states ++ limit .stepsRun stepsRun
  | .bound, ⟨pl, _⟩, args, _ => fun (field, most, ()) => BoundV.ofField most pl ((Ty.param 1).inst args) field
  | .instancesBound, ⟨pl, _⟩, args, _ => fun (m, most, ()) =>
    .inr { of := .instances m.1.name ((Ty.param 2).inst args) ((Ty.param 3).inst args), maxItems := most, place := pl }
  | .deadline, ⟨pl, _⟩, _, _ => fun (name, after, then_, within, at_, ()) => { name := name.1, after, then_, within, at_, place := pl }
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
