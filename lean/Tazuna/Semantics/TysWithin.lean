import Tazuna.Semantics.Reach
import Tazuna.Ir.TyWithin
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

variable {T : TypeTable}

section
variable (Q : Ty → Prop)

def DeclaredV.TysWithin {d e c : Ty} : DeclaredV T d e c → Prop
  | .command x => Q x.payload ∧ Q x.rejection
  | .query x => Q x.payload ∧ Q x.result
  | .ownCommand x => Q x.payload ∧ Q x.rejection
  | .ownQuery x => Q x.payload ∧ Q x.result
  | .externalCommand _ i o j _ => Q i ∧ Q o ∧ Q j
  | .externalQuery _ i o _ _ => Q i ∧ Q o
  | .topic _ t _ => Q t

/-- Every type a service's structure names has `Q`: its data, event and caller, its machines' keys and
states, its declarations' types and its subscriptions' events. -/
structure ServiceOf.TysWithin {Sub : Ty → Type} {N : Type} (sub : ∀ {e : Ty}, Sub e → SubscriptionDecl T e) (v : ServiceOf T Sub N) :
    Prop where
  data : Q v.data
  event : Q v.event
  caller : Q v.caller
  machines : ∀ m ∈ v.machines, Q m.key ∧ Q m.state
  declarations : ∀ d ∈ v.declarations, d.TysWithin Q
  subscriptions : ∀ s ∈ v.subscriptions, Q (sub s).event

abbrev ServiceDecl.TysWithin (v : ServiceDecl T) : Prop := ServiceOf.TysWithin Q (fun s => s) v

structure ServiceIn.TysWithin {O N : Type} (v : ServiceIn T O N) : Prop where
  decl : ServiceOf.TysWithin Q (·.toSubscriptionDecl) v.toServiceOf
  declared : ∀ x ∈ v.declared, x.2.TysWithin Q

def ExternalV.TysWithin (x : ExternalV T) : Prop := ∀ d ∈ x.declarations, d.TysWithin Q

structure UnresolvedSpec.TysWithin (s : UnresolvedSpec T) : Prop where
  services : ∀ v ∈ s.services, v.TysWithin Q
  externals : ∀ x ∈ s.externals, x.TysWithin Q

/-- `TysWithin` of a value of a `tazuna` type: the types its structure names. Apart from `TysWithin`, as no case walks a
value of another type. -/
def DslTysWithin : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den T → Prop
  | .spec, _, s => UnresolvedSpec.TysWithin Q s
  | .service, [_], v => ServiceDecl.TysWithin Q v.1
  | .anyService, _, v => ServiceDecl.TysWithin Q v
  | .machine, [_, _], m => Q (m : MachineV T _ _).key ∧ Q m.state
  | .declared, [_, _, _], d => DeclaredV.TysWithin Q d
  | .external, _, x => ExternalV.TysWithin Q x
  | .subscription, [_], x => Q (x : SubscriptionDecl T _).event
  | _, _, _ => True

/-- Every type the value's structure names, or a function's result at arguments for which this holds, has `Q`.
Evaluation keeps it where every primitive's type arguments have it (`ExprAt.tysIn`): no value names a type but one a
primitive's type arguments give. -/
def TysIn : (t : Ty) → t.den T → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, TysIn t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, TysIn t x
  | .table k v, x => ∀ e ∈ Ty.entries x, TysIn k e.1 ∧ TysIn v e.2
  | .tuple ts, x => Dens.All ts (fun t _ x => TysIn t x) x
  | .adt _ _, x => Alts.All (fun _ y => Dens.All _ (fun t _ x => TysIn t x) y) (Adt.toAlts x)
  | .fn ps r, f => ∀ xs, Dens.All ps (fun t _ x => TysIn t x) xs → TysIn r (f xs)
  | .dsl k a, x => DslTysWithin Q k a x
termination_by t => t.size T

/-- `TysIn` value by value. -/
abbrev TysIns (ts : List Ty) (xs : Ty.dens T ts) : Prop := Dens.All ts (fun t _ x => TysIn Q t x) xs

/-- `TysIn` of the variant's fields. -/
abbrev TysInAlts (vs : List (Alt Ty)) (x : Ty.alts T vs) : Prop := Alts.All (fun v y => TysIns Q (vs.get v).tys y) x

/-! One step of `TysIn` per former (it is well-founded, so it unfolds only by its equations). -/
section TysInStep
variable {Q}
theorem TysIn_list {t : Ty} {xs : (Ty.list t).den T} : TysIn Q (.list t) xs ↔ ∀ x ∈ Ty.listItems xs, TysIn Q t x := by
  simp only [TysIn]
theorem TysIn_bag {t : Ty} {xs : (Ty.bag t).den T} : TysIn Q (.bag t) xs ↔ ∀ x ∈ Ty.bagItems xs, TysIn Q t x := by
  simp only [TysIn]
theorem TysIn_table {k v : Ty} {x : (Ty.table k v).den T} :
    TysIn Q (.table k v) x ↔ ∀ e ∈ Ty.entries x, TysIn Q k e.1 ∧ TysIn Q v e.2 := by simp only [TysIn]
theorem TysIn_tuple {ts : List Ty} {x : (Ty.tuple ts).den T} : TysIn Q (.tuple ts) x ↔ TysIns Q ts x := by
  simp only [TysIn, TysIns]
theorem TysIn_adt {i : Nat} {args : List Ty} {x : (Ty.adt i args).den T} :
    TysIn Q (.adt i args) x ↔ TysInAlts Q _ (Adt.toAlts x) := by simp only [TysIn, TysInAlts, TysIns]
theorem TysIn_fn {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den T} :
    TysIn Q (.fn ps r) f ↔ ∀ xs, TysIns Q ps xs → TysIn Q r (f xs) := by simp only [TysIn, TysIns]
theorem TysIn_dsl {k : Dsl} {a : List Ty} {x : (Ty.dsl k a).den T} : TysIn Q (.dsl k a) x ↔ DslTysWithin Q k a x := by
  simp only [TysIn]
end TysInStep

theorem tysIn_isStructureFree : (t : Ty) → t.isStructureFree T = true → (x : t.den T) → TysIn Q t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by
    simp only [TysIn]
  | .list t, h, xs => TysIn_list.2 fun x _ => tysIn_isStructureFree t (by simpa using h) x
  | .bag t, h, xs => TysIn_bag.2 fun x _ => tysIn_isStructureFree t (by simpa using h) x
  | .table k v, h, x => by
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h
    exact TysIn_table.2 fun e _ => ⟨tysIn_isStructureFree k h.1 e.1, tysIn_isStructureFree v h.2 e.2⟩
  | .tuple ts, h, x => TysIn_tuple.2 (tysIns_all ts (fun t m => tysIn_isStructureFree t
      (Ty.isStructureFrees_iff.1 (by simpa using h) t m)) x)
  | .adt i args, h, x => TysIn_adt.2 (tysInAlts_all _ (fun v => tysIns_all _ (fun t m => tysIn_isStructureFree t
      ((Ty.isStructureFree_adt_iff).1 h _ (List.get_mem _ v) t m))) _)
  | .fn ps r, h, f => by
    simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at h
    exact TysIn_fn.2 fun xs _ => tysIn_isStructureFree r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at h
    subst h
    simp [TysIn_dsl, DslTysWithin]
termination_by t => t.size T
where
  tysIns_all : (ts : List Ty) → (∀ t ∈ ts, ∀ x : t.den T, TysIn Q t x) → (xs : Ty.dens T ts) → TysIns Q ts xs
    | [], _, () => trivial
    | t :: ts, h, (x, xs) => ⟨h t List.mem_cons_self x, tysIns_all ts (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs⟩
  tysInAlts_all : (vs : List (Alt Ty)) → (∀ v (y : Ty.dens T (vs.get v).tys), TysIns Q (vs.get v).tys y) →
      (x : Ty.alts T vs) → TysInAlts Q vs x
    | [], _, x => nomatch x
    | _ :: _, h, .inl x => h ⟨0, by simp⟩ x
    | _ :: vs, h, .inr y => tysInAlts_all vs (fun v => h v.succ) y

theorem tysIn_dsls {k : Dsl} {a : List Ty} {xs : (Ty.list (.dsl k a)).den T} (h : TysIn Q (.list (.dsl k a)) xs) :
    ∀ x ∈ Ty.listItems xs, DslTysWithin Q k a x :=
  fun x hx => TysIn_dsl.1 (TysIn_list.1 h x hx)

theorem TysIn_ofAlts {i : Nat} {args : List Ty} {x : Ty.alts T (TypeDecl.altsAt T i args)} (h : TysInAlts Q _ x) :
    TysIn Q (.adt i args) (Adt.ofAlts x) :=
  TysIn_adt.2 (by rw [Adt.toAlts_ofAlts]; exact h)

end

variable {Q : Ty → Prop}

theorem Var.tysIn : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → TysIns Q Γ ρ → TysIn Q t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.tysIn v _ h.2

theorem Dens.tysIn_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → TysIns Q a xs → TysIns Q b ys →
    TysIns Q (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.tysIn_append xs ys h.2 h'⟩

theorem Dens.tysIn_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → TysIns Q ts xs →
    TysIn Q (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.tysIn_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.tysIn_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    TysIns Q ts xs → TysIn Q t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.tysIn_field xs k _ h.2

theorem Alts.tysIn_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    TysIns Q (vs.get v).tys x → TysInAlts Q vs (Alts.inj v x)
  | _ :: _, ⟨0, _⟩, _, h => h
  | _ :: vs, ⟨k + 1, hk⟩, x, h => Alts.tysIn_inj (vs := vs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.tysIn_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → TysInAlts Q vs x →
    TysIns Q (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => h
  | _ :: vs, .inr y, h => Alts.tysIn_view (vs := vs) y h

theorem Alts.tysIn_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → TysInAlts Q vs x → TysIns Q (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact h
  | _ :: vs, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.tysIn_proj (vs := vs) y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

theorem Alts.tysIn_only {a : Alt Ty} {x : Ty.alts T [a]} (h : TysInAlts Q [a] x) : TysIns Q a.tys (Alts.only x) := by
  match x, h with
  | .inl _, h => exact h

theorem Alts.tysIn_cast {vs ws : List (Alt Ty)} (e : vs = ws) {x : Ty.alts T vs} (h : TysInAlts Q vs x) :
    TysInAlts Q ws (cast (congrArg (Ty.alts T) e) x) := by
  subst e; exact h

mutual
theorem Pat.tysIn_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    TysIn Q t x → TysIns Q Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.tysIn_match ps x hm (TysIn_tuple.1 h)
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.tysIn_match ps y hm (Alts.tysIn_proj (Adt.toAlts x) v hy (TysIn_adt.1 h))
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.tysIn_append (b := [t]) δ (x, ()) (Pat.tysIn_match p x hδ h) ⟨h, trivial⟩
theorem Pats.tysIn_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → TysIns Q ts xs → TysIns Q Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.tysIn_append a b (Pat.tysIn_match p x ha h.1) (Pats.tysIn_match ps xs hb h.2)
end

theorem tysIn_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T)
    (hk : TysIn Q k key)
    (hv : TysIn Q v val) (ht : ∀ e ∈ Ty.entries t, TysIn Q k e.1 ∧ TysIn Q v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t), TysIn Q k e.1 ∧ TysIn Q v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem BinOp.tysIn {a b c : Ty} (op : BinOp T a b c) (x : c.den T) : TysIn Q c x := tysIn_isStructureFree Q c op.result_isStructureFree x

theorem Prim.tysIn (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok T args = true) (ha : ∀ a ∈ args, Q a) :
    TysIn Q (p.ty.inst args) (p.den T pl args h) := by
  have hl := (Prim.ok_iff.1 h).1
  have hp : ∀ k, k < p.sig.tvars.length → Q ((Ty.param k).inst args) := fun k hk => by
    simp only [Ty.inst, List.getElem?_eq_getElem (hl ▸ hk : k < args.length), Option.getD_some]
    exact ha _ (List.getElem_mem _)
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | exact TysIn_fn.2 fun _ _ => tysIn_isStructureFree Q _ rfl _
    | (refine TysIn_fn.2 fun _ _ => TysIn_dsl.2 ?_; trivial)
    | refine TysIn_fn.2 ?_
  case bagFromList => rintro ⟨xs, ⟨⟩⟩ hx; exact TysIn_bag.2 (TysIn_list.1 hx.1)
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩
    refine TysIn_bag.2 fun y hy => ?_
    cases hy with
    | head => exact hx
    | tail _ hy => exact TysIn_bag.1 hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    exact TysIn_bag.2 fun y hy => TysIn_bag.1 hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩
    refine TysIn_bag.2 fun y hy => ?_
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact TysIn_fn.1 hf (x, ()) ⟨TysIn_bag.1 hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    refine TysIn_adt.2 ?_
    change TysInAlts Q _ (Adt.toAlts (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs)))
    cases hq : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨TysIn_bag.1 hb w (pick_mem _ _ _ hq), trivial⟩
    | error b => cases b <;> exact ⟨tysIn_isStructureFree Q _ (by simp [Ty.inst, Ty.pickError, Alt.tys]) _, trivial⟩
  case tableNew => intro _ _; exact TysIn_table.2 fun e he => by cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hq, -⟩
    refine TysIn_table.2 ?_
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, TysIn Q _ e.1 ∧ TysIn Q _ e.2) (TysIns Q [_, _]) _ ?_ pairs _
      (fun a ha => TysIn_tuple.1 (TysIn_list.1 hq a ha)) (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact tysIn_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact TysIn_table.2 (tysIn_insert k v t hk hv (TysIn_table.1 ht))
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact TysIn_table.2 fun e he => TysIn_table.1 ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    refine TysIn_adt.2 ?_
    simp only [Prim.den, Ty.eqV_eq]
    change TysInAlts Q _ (Adt.toAlts (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ())))
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(TysIn_table.1 ht e he).2, trivial⟩
    | none => exact ⟨tysIn_isStructureFree Q _ (by simp [Ty.inst, Ty.nil, Alt.tys]) _, trivial⟩
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine TysIn_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (TysIn_table.1 ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine TysIn_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (TysIn_table.1 ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩
    exact TysIn_table.2 fun e he => TysIn_table.1 ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩
    refine TysIn_table.2 fun e he => ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have h1 := TysIn_table.1 ht e' he'
    exact ⟨h1.1, TysIn_fn.1 hf (e'.1, e'.2, ()) ⟨h1.1, h1.2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, TysIn Q (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact TysIn_adt.2 ⟨hr, trivial⟩
      · exact TysIn_fn.1 hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    simp only [Prim.den, Ty.eqV_eq]
    change TysIn Q _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact TysIn_fn.1 hn (e.2, ()) ⟨(TysIn_table.1 ht e he).2, trivial⟩
    | none => exact TysIn_adt.2 ⟨hr, trivial⟩
  case machine =>
    intro _ _
    exact TysIn_dsl.2 ⟨hp 2 (by decide), hp 3 (by decide)⟩
  case anyService => rintro ⟨v, ⟨⟩⟩ ⟨hv, -⟩; have h' := TysIn_dsl.1 hv; exact TysIn_dsl.2 h'
  case declareCommand =>
    rintro ⟨x, ⟨⟩⟩ -
    exact TysIn_dsl.2 ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareQuery =>
    rintro ⟨x, ⟨⟩⟩ -
    exact TysIn_dsl.2 ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareOwnCommand =>
    rintro ⟨x, ⟨⟩⟩ -
    exact TysIn_dsl.2 ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareOwnQuery =>
    rintro ⟨x, ⟨⟩⟩ -
    exact TysIn_dsl.2 ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareTopic => intro _ _; exact TysIn_dsl.2 (hp 3 (by decide))
  case declareExternalCommand => intro _ _; exact TysIn_dsl.2 ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide)⟩
  case declareExternalQuery => intro _ _; exact TysIn_dsl.2 ⟨hp 0 (by decide), hp 1 (by decide)⟩
  case subscribe => intro _ _; exact TysIn_dsl.2 (hp 1 (by decide))
  case external =>
    rintro ⟨name, ds, ⟨⟩⟩ ⟨-, hd, -⟩
    refine TysIn_dsl.2 fun d hdm => ?_
    obtain ⟨d', hd', he⟩ := List.mem_filterMap.1 hdm
    have := TysIn_dsl.1 (TysIn_list.1 hd d' hd')
    cases d' <;> simp only [DeclaredV.external?, Option.some.injEq, reduceCtorEq] at he <;> subst he <;> exact this
  case service =>
    rintro ⟨name, initial, apply, decl, subs, ms, xs, inv, deadline, bnds, scs, ⟨⟩⟩ ⟨-, -, -, hd, hs, hm, -⟩
    exact TysIn_dsl.2 ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), tysIn_dsls Q hm, tysIn_dsls Q hd, tysIn_dsls Q hs⟩
  case spec =>
    rintro ⟨services, externals, ⟨⟩⟩ ⟨hs, hx, -⟩
    refine TysIn_dsl.2 ⟨fun v hv => ?_, tysIn_dsls Q hx⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have h : ServiceDecl.TysWithin Q w := TysIn_dsl.1 (TysIn_list.1 hs w hw)
    refine ⟨⟨h.data, h.event, h.caller, h.machines, h.declarations, fun s hs' => ?_⟩, fun x hx' => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs'
      exact h.subscriptions y hy
    · obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hx'
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact tysIn_dsls Q hx e he d hd'

section
variable {G : List Ty} (D : Defs T G) (hg : ∀ {t : Ty} (y : Var G t), TysIn Q t (D.get y))
include hg
set_option linter.unusedSectionVars false

/-- The type arguments of each primitive an expression names. -/
abbrev primArgsV : Visit T G Ty where
  own e := match e with
    | .prim _ args _ _ => args
    | _ => []

abbrev ArgsWith (Q : Ty → Prop) (xs : List Ty) : Prop := ∀ u ∈ xs, Q u

abbrev ArgsWithin (n : Nat) (xs : List Ty) : Prop := ArgsWith (·.within n = true) xs

mutual
theorem ExprAt.tysIn {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → ArgsWith Q (e.collect primArgsV) →
    (ρ : Ty.dens T Γ) → TysIns Q Γ ρ → TysIn Q t (e.eval D D.get ρ)
  | .int _, _, _, _ | .str _, _, _, _ | .bool _, _, _, _ => by simp only [TysIn]
  | .var v, _, ρ, hρ => Var.tysIn v ρ hρ
  | .global v, _, _, _ => hg v
  | .ctor v es _, ha, ρ, hρ => TysIn_ofAlts Q (Alts.tysIn_inj v _ (ExprsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ))
  | .field _ k _ e _, ha, ρ, hρ => by
    have he := Alts.tysIn_view _ (TysIn_adt.1 (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ))
    simp only [ExprAt.eval]
    exact Dens.tysIn_field _ k _ he
  | .index e k _, ha, ρ, hρ => Dens.tysIn_get _ k (TysIn_tuple.1 (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ))
  | .update hfs e p _, ha, ρ, hρ =>
    TysIn_ofAlts Q (Alts.tysIn_cast hfs.symm (Alts.tysIn_inj ⟨0, by simp⟩ _
      (PatchAt.tysIn p (fun u hu => ha u (by simp [hu])) ρ hρ _ (Alts.tysIn_only (Alts.tysIn_cast hfs
        (TysIn_adt.1 (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ)))))))
  | .call f args, ha, ρ, hρ => by
    show TysIn Q _ (ExprAt.eval D D.get f ρ (ExprsAt.eval D D.get args ρ))
    exact TysIn_fn.1 (ExprAt.tysIn f (fun u hu => ha u (by simp [hu])) ρ hρ) _
      (ExprsAt.tysIn args (fun u hu => ha u (by simp [hu])) ρ hρ)
  | .lam body, ha, ρ, hρ => TysIn_fn.2 fun xs hxs =>
    ExprAt.tysIn body (fun u hu => ha u (by simp [hu])) _ (Dens.tysIn_append xs ρ hxs hρ)
  | .let_ e body, ha, ρ, hρ =>
    ExprAt.tysIn body (fun u hu => ha u (by simp [hu])) _ ⟨ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ, hρ⟩
  | .case e cs _ _, ha, ρ, hρ =>
    ClausesAt.tysIn cs (fun u hu => ha u (by simp [hu])) ρ hρ _ (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ) _
  | .list items _, ha, ρ, hρ => TysIn_list.2 (ItemsAt.tysIn items (fun u hu => ha u (by simp [hu])) ρ hρ)
  | .tuple es _, ha, ρ, hρ => TysIn_tuple.2 (ExprsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ)
  | .bin op _ _ _, _, _, _ => BinOp.tysIn op _
  | .not _, _, _, _ | .neg _, _, _, _ => by simp only [TysIn]
  | .prim p args h pl, ha, _, _ => Prim.tysIn p pl args h fun u hu => ha u (by simp [hu])
  | .close .., _, _, _ => TysIn_dsl.2 trivial
  | .closeRequest .., _, _, _ => TysIn_dsl.2 trivial
theorem ExprsAt.tysIn {Γ ts : List Ty} : (es : Exprs T G Γ ts) → ArgsWith Q (es.collect primArgsV) →
    (ρ : Ty.dens T Γ) → TysIns Q Γ ρ → TysIns Q ts (ExprsAt.eval D D.get es ρ)
  | .nil, _, _, _ => trivial
  | .cons e es, ha, ρ, hρ =>
    ⟨ExprAt.tysIn e (fun u hu => ha u (by simp only [ExprsAt.collect]; exact List.mem_append_left _ hu)) ρ hρ,
      ExprsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ⟩
theorem ItemsAt.tysIn {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → ArgsWith Q (items.collect primArgsV) →
    (ρ : Ty.dens T Γ) → TysIns Q Γ ρ → ∀ x ∈ ItemsAt.eval D D.get items ρ, TysIn Q t x
  | .nil, _, _, _, _, hx => by cases hx
  | .cons e es, ha, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.tysIn e (fun u hu => ha u (by simp only [ItemsAt.collect]; exact List.mem_append_left _ hu)) ρ hρ
    | tail _ hx => exact ItemsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ x hx
theorem PatchAt.tysIn {Γ ts : List Ty} : (p : Patch T G Γ ts) → ArgsWith Q (p.collect primArgsV) →
    (ρ : Ty.dens T Γ) → TysIns Q Γ ρ → (xs : Ty.dens T ts) → TysIns Q ts xs → TysIns Q ts (PatchAt.eval D D.get p ρ xs)
  | .nil, _, _, _, (), _ => trivial
  | .keep rest, ha, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ xs hx.2⟩
  | .set e rest, ha, ρ, hρ, (_, xs), hx =>
    ⟨ExprAt.tysIn e (fun u hu => ha u (by simp only [PatchAt.collect]; exact List.mem_append_left _ hu)) ρ hρ,
      PatchAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ xs hx.2⟩
theorem ClausesAt.tysIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    ArgsWith Q (cs.collect primArgsV) → (ρ : Ty.dens T Γ) → TysIns Q Γ ρ → (x : t.den T) → TysIn Q t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → TysIn Q r (ClausesAt.eval D D.get cs ρ x h)
  | .nil, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, ha, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.tysIn body (fun u hu => ha u (by simp only [ClausesAt.collect]; exact List.mem_append_left _ hu)) _
        (Dens.tysIn_append δ ρ (Pat.tysIn_match p x hm hx) hρ)
    · exact ClausesAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ x hx _
  | .guarded p guard body rest, ha, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.tysIn body (fun u hu => ha u (by simp only [ClausesAt.collect]; exact List.mem_append_left _ (List.mem_append_right _ hu))) _
          (Dens.tysIn_append δ ρ (Pat.tysIn_match p x hm hx) hρ)
      · exact ClausesAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ x hx h
    · exact ClausesAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ x hx h
end

end

def primArgsC : Collect T Ty := fun _ e => e.collect primArgsV

theorem Defs.tysIn : {G : List Ty} → (D : Defs T G) → ArgsWith Q (D.collect primArgsC) → {t : Ty} → (y : Var G t) →
    TysIn Q t (D.get y)
  | _ :: _, .snoc defs _ body, ha, _, .here =>
    ExprAt.tysIn defs (fun y => Defs.tysIn defs (fun u hu => ha u (by simp [Defs.collect, hu])) y) body
      (fun u hu => ha u (by simp [Defs.collect, primArgsC, hu])) () trivial
  | _ :: _, .snoc defs _ _, ha, _, .there v => Defs.tysIn defs (fun u hu => ha u (by simp [Defs.collect, hu])) v

theorem Program.tysIn {t : Ty} (p : Program T t) (ha : ArgsWith Q (p.defs.collect primArgsC)) : TysIn Q t p.eval :=
  Defs.tysIn p.defs ha p.root

theorem DeclaredV.TysWithin.wire {d e c : Ty} {decl : DeclaredV T d e c} (h : decl.TysWithin Q) :
    ∀ t ∈ decl.wireTypes, Q t := by
  cases decl <;> simp_all [DeclaredV.TysWithin, DeclaredV.wireTypes, DeclaredV.types]

theorem ServiceIn.TysWithin.command {O N : Type} {v : ServiceIn T O N} (h : v.TysWithin Q) {x : CommandV T v.data v.event v.caller}
    (hx : x ∈ v.commands) : Q x.payload ∧ Q x.rejection := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.command?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem ServiceIn.TysWithin.query {O N : Type} {v : ServiceIn T O N} (h : v.TysWithin Q) {x : QueryV T v.data v.caller}
    (hx : x ∈ v.queries) : Q x.payload ∧ Q x.result := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.query?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem ServiceIn.TysWithin.ownCommand {O N : Type} {v : ServiceIn T O N} (h : v.TysWithin Q) {x : OwnCommandV T v.data v.event}
    (hx : x ∈ v.ownCommands) : Q x.payload ∧ Q x.rejection := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.ownCommand?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem ServiceIn.TysWithin.ownQuery {O N : Type} {v : ServiceIn T O N} (h : v.TysWithin Q) {x : OwnQueryV T v.data}
    (hx : x ∈ v.ownQueries) : Q x.payload ∧ Q x.result := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.ownQuery?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem UnresolvedService.tysWithin_canon {v : UnresolvedService T} (h : v.TysWithin Q) : v.canon.TysWithin Q :=
  ⟨⟨h.decl.data, h.decl.event, h.decl.caller, h.decl.machines,
    fun d hd => h.decl.declarations d (mem_byNameThen.1 hd), fun s hs => h.decl.subscriptions s (mem_byNameThen.1 hs)⟩,
    fun x hx => h.declared x (mem_byNameThen.1 hx)⟩

theorem ServiceIn.TysWithin.mono {O N : Type} {Q' : Ty → Prop} (hQ : ∀ t, Q t → Q' t) {v : ServiceIn T O N} (h : v.TysWithin Q) :
    v.TysWithin Q' := by
  have hd : ∀ {r e c : Ty} (d : DeclaredV T r e c), d.TysWithin Q → d.TysWithin Q' := fun d h => by
    cases d <;> simp_all [DeclaredV.TysWithin]
  exact ⟨⟨hQ _ h.decl.data, hQ _ h.decl.event, hQ _ h.decl.caller,
    fun m hm => ⟨hQ _ (h.decl.machines m hm).1, hQ _ (h.decl.machines m hm).2⟩,
    fun d hm => hd d (h.decl.declarations d hm), fun s hs => hQ _ (h.decl.subscriptions s hs)⟩,
    fun x hx => hd x.2 (h.declared x hx)⟩

theorem UnresolvedSpec.tysWithin_canon {s : UnresolvedSpec T} (h : s.TysWithin Q) : s.canon.TysWithin Q := by
  refine ⟨fun v hv => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_byName.1 hv)
    exact UnresolvedService.tysWithin_canon (h.services w hw)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_byName.1 hx)
    exact fun d hd => h.externals y hy d (mem_byNameThen.1 hd)

section
variable {G : List Ty} {P : Ty → Prop} {α : Type} (v : Visit T G α) (Q : α → Prop)
  (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr T G Γ t), e.All P → ∀ x ∈ v.own e, Q x)
include hown

theorem ExprAt.child_within {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) (hparts : e.Parts P → ∀ x ∈ e.parts v, Q x)
    (h : P t ∧ e.Parts P) : ∀ x ∈ v.own e ++ e.parts v, Q x := fun x hx =>
  (List.mem_append.1 hx).elim (hown e h x) (hparts h.2 x)

mutual
theorem ExprAt.parts_within {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → e.Parts P → ∀ x ∈ e.parts v, Q x
  | .int _, _, _, hx | .str _, _, _, hx | .bool _, _, _, hx | .var _, _, _, hx | .global _, _, _, hx
  | .prim .., _, _, hx => by simp [ExprAt.parts] at hx
  | .ctor _ es _, h, x, hx | .tuple es _, h, x, hx => ExprsAt.collect_within es h x (by simpa [ExprAt.parts] using hx)
  | .field _ _ _ e _, h, x, hx | .index e _ _, h, x, hx | .lam e, h, x, hx | .not e, h, x, hx | .neg e, h, x, hx =>
    ExprAt.child_within v Q hown e (ExprAt.parts_within e) h x (by simpa [ExprAt.parts] using hx)
  | .update _ e p _, h, x, hx => by
    simp only [ExprAt.parts, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact PatchAt.collect_within p h.2 x hx
  | .call f args, h, x, hx => by
    simp only [ExprAt.parts, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · exact ExprAt.child_within v Q hown f (ExprAt.parts_within f) h.1 x hx
      · cases hx
    · exact ExprsAt.collect_within args h.2 x hx
  | .let_ e b, h, x, hx | .bin _ e b _, h, x, hx => by
    simp only [ExprAt.parts, List.mem_append] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact hown b h.2 x hx
    · exact ExprAt.parts_within b h.2.2 x hx
  | .case e cs _ _, h, x, hx => by
    simp only [ExprAt.parts, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact ClausesAt.collect_within cs h.2 x hx
  | .list items _, h, x, hx => ItemsAt.collect_within items h x (by simpa [ExprAt.parts] using hx)
  | .close _ env _ _ _ b, h, x, hx | .closeRequest _ env _ _ _ _ b, h, x, hx => by
    simp only [ExprAt.parts, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact ExprsAt.collect_within env h.2.1 x hx
    · exact hown b h.2.2 x hx
    · exact ExprAt.parts_within b h.2.2.2 x hx
theorem ExprsAt.collect_within {Γ ts : List Ty} : (es : Exprs T G Γ ts) → es.All P → ∀ x ∈ es.collect v, Q x
  | .nil, _, _, hx => by simp [ExprsAt.collect] at hx
  | .cons e es, h, x, hx => by
    simp only [ExprsAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact ExprsAt.collect_within es h.2 x hx
theorem ItemsAt.collect_within {Γ : List Ty} {t : Ty} : (es : Items T G Γ t) → es.All P → ∀ x ∈ es.collect v, Q x
  | .nil, _, _, hx => by simp [ItemsAt.collect] at hx
  | .cons e es, h, x, hx => by
    simp only [ItemsAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact ItemsAt.collect_within es h.2 x hx
theorem PatchAt.collect_within {Γ ts : List Ty} : (p : Patch T G Γ ts) → p.All P → ∀ x ∈ p.collect v, Q x
  | .nil, _, _, hx => by simp [PatchAt.collect] at hx
  | .keep rest, h, x, hx => PatchAt.collect_within rest h x (by simpa [PatchAt.collect] using hx)
  | .set e rest, h, x, hx => by
    simp only [PatchAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact PatchAt.collect_within rest h.2 x hx
theorem ClausesAt.collect_within {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : Clauses T G Γ t r sh ne) → cs.All P → ∀ x ∈ cs.collect v, Q x
  | .nil, _, _, hx => by simp [ClausesAt.collect] at hx
  | .cons _ body rest, h, x, hx => by
    simp only [ClausesAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown body h.1 x hx
    · exact ExprAt.parts_within body h.1.2 x hx
    · exact ClausesAt.collect_within rest h.2 x hx
  | .guarded _ g body rest, h, x, hx => by
    simp only [ClausesAt.collect, List.mem_append] at hx
    rcases hx with ((hx | hx) | (hx | hx)) | hx
    · exact hown g h.1 x hx
    · exact ExprAt.parts_within g h.1.2 x hx
    · exact hown body h.2.1 x hx
    · exact ExprAt.parts_within body h.2.1.2 x hx
    · exact ClausesAt.collect_within rest h.2.2 x hx
end

theorem ExprAt.collect_of_within {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) (h : e.All P) : ∀ x ∈ e.collect v, Q x :=
  ExprAt.child_within v Q hown e (ExprAt.parts_within v Q hown e) h

end

theorem Defs.collect_of_within {P : Ty → Prop} {α : Type} (f : Collect T α) (Q : α → Prop)
    (hf : ∀ {G : List Ty} {t : Ty} (D : Defs T G) (body : Expr T G [] t), body.All P → ∀ x ∈ f D body, Q x) :
    {G : List Ty} → (D : Defs T G) → D.All P → ∀ x ∈ D.collect f, Q x
  | [], .nil, _, _, hx => by cases hx
  | _ :: _, .snoc defs _ body, h, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact Defs.collect_of_within f Q hf defs h.1 x hx
    · exact hf defs body h.2 x hx

/-- Every type the program's expressions are at (`tysC`), every type argument of a primitive they name, and every type a
function they write captures is within its type table, which starts with the prelude: so a line can name each declared
type the engine meets. -/
structure Program.TysWithin {r : Ty} (p : Program T r) : Prop where
  prelude : PreludeIn T.size
  nodes : ArgsWithin T.size (p.defs.collect tysC)
  args : ArgsWithin T.size (p.defs.collect primArgsC)
  sites : ∀ s ∈ p.defs.sites, (Ty.tuple s.1).within T.size = true

theorem Program.tysWithin {r : Ty} (p : Program T r) : p.TysWithin where
  prelude := TypeTable.preludeIn T
  nodes := Defs.collect_of_within tysC (fun u => u.within T.size = true) (fun _ body hb u hu =>
      ExprAt.collect_of_within tysV (fun u => u.within T.size = true) (fun e h u hu => by
        cases e <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
          first | (subst hu; exact h.1) | (rcases hu with rfl | rfl; exact h.1; exact h.2.1.1))
        body hb u (by rw [← ExprAt.tys_eq_collect]; exact hu))
    p.defs p.within
  args := Defs.collect_of_within primArgsC _ (fun _ body hb => ExprAt.collect_of_within primArgsV _ (fun e h u hu => by
      cases e <;> simp only [List.not_mem_nil] at hu
      exact h.2 u hu) body hb)
    p.defs p.within
  sites := Defs.collect_of_within sitesC (fun s => (Ty.tuple s.1).within T.size = true) (fun D body hb s hs =>
      ExprAt.collect_of_within (sitesV D) (fun s => (Ty.tuple s.1).within T.size = true) (fun e h s hs => by
        cases e <;> simp only [List.not_mem_nil, List.mem_singleton] at hs <;> (subst hs; exact h.2.1))
        body hb s (by rw [← ExprAt.sites_eq_collect]; exact hs))
    p.defs p.within

theorem Program.argsOk {r : Ty} (p : Program T r) : ArgsWith (Ty.Ok T true) (p.defs.collect primArgsC) :=
  Defs.collect_of_within primArgsC _ (fun _ body hb => ExprAt.collect_of_within primArgsV _ (fun e h u hu => by
      cases e <;> simp only [List.not_mem_nil] at hu
      exact h.2 u hu) body hb)
    p.defs p.ok

theorem Program.sitesOk {r : Ty} (p : Program T r) : ∀ s ∈ p.defs.sites, Ty.Ok T true (Ty.tuple s.1) :=
  Defs.collect_of_within sitesC (fun s => Ty.Ok T true (Ty.tuple s.1)) (fun D body hb s hs =>
      ExprAt.collect_of_within (sitesV D) (fun s => Ty.Ok T true (Ty.tuple s.1)) (fun e h s hs => by
        cases e <;> simp only [List.not_mem_nil, List.mem_singleton] at hs <;> (subst hs; exact h.2.1))
        body hb s (by rw [← ExprAt.sites_eq_collect]; exact hs))
    p.defs p.ok

end Tazuna.Ir
