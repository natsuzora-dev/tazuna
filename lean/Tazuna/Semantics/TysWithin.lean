import Tazuna.Semantics.Reach
import Tazuna.Ir.TyWithin
import Tazuna.Ir.ExprWithin

namespace Tazuna.Ir

section
variable (Q : Ty → Prop)

def DeclaredV.TysWithin {d e c : Ty} : DeclaredV d e c → Prop
  | .command x => Q x.payload ∧ Q x.rejection
  | .query x => Q x.payload ∧ Q x.result
  | .ownCommand x => Q x.payload ∧ Q x.rejection
  | .ownQuery x => Q x.payload ∧ Q x.result
  | .externalCommand _ i o j _ => Q i ∧ Q o ∧ Q j
  | .externalQuery _ i o _ _ => Q i ∧ Q o
  | .topic _ t _ => Q t

/-- Every type a service's structure names has `Q`: its data, event and caller, its machines' keys and
states, its declarations' types and its subscriptions' events. -/
structure ServiceOf.TysWithin {Sub : Ty → Type} {N : Type} (sub : ∀ {e : Ty}, Sub e → SubscriptionDecl e) (v : ServiceOf Sub N) :
    Prop where
  data : Q v.data
  event : Q v.event
  caller : Q v.caller
  machines : ∀ m ∈ v.machines, Q m.key ∧ Q m.state
  declarations : ∀ d ∈ v.declarations, d.TysWithin Q
  subscriptions : ∀ s ∈ v.subscriptions, Q (sub s).event

abbrev ServiceDecl.TysWithin (v : ServiceDecl) : Prop := ServiceOf.TysWithin Q (fun s => s) v

structure ServiceIn.TysWithin {O N : Type} (v : ServiceIn O N) : Prop where
  decl : ServiceOf.TysWithin Q (·.toSubscriptionDecl) v.toServiceOf
  declared : ∀ x ∈ v.declared, x.2.TysWithin Q

def ExternalV.TysWithin (x : ExternalV) : Prop := ∀ d ∈ x.declarations, d.TysWithin Q

structure UnresolvedSpec.TysWithin (s : UnresolvedSpec) : Prop where
  services : ∀ v ∈ s.services, v.TysWithin Q
  externals : ∀ x ∈ s.externals, x.TysWithin Q

/-- `TysWithin` of a value of a `tazuna` type: the types its structure names. Apart from `TysWithin`, as no case walks a
value of another type. -/
def DslTysWithin : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den → Prop
  | .spec, _, s => UnresolvedSpec.TysWithin Q s
  | .service, [_], v => ServiceDecl.TysWithin Q v.1
  | .anyService, _, v => ServiceDecl.TysWithin Q v
  | .machine, [_, _], m => Q (m : MachineV _ _).key ∧ Q m.state
  | .declared, [_, _, _], d => DeclaredV.TysWithin Q d
  | .external, _, x => ExternalV.TysWithin Q x
  | .subscription, [_], x => Q (x : SubscriptionDecl _).event
  | _, _, _ => True

mutual
/-- Every type the value's structure names, or a function's result at arguments for which this holds, has `Q`.
Evaluation keeps it where every primitive's type arguments have it (`ExprAt.tysIn`): no value names a type but one a
primitive's type arguments give. -/
def TysIn : (t : Ty) → t.den → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, TysIn t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, TysIn t x
  | .table k v, x => ∀ e ∈ Ty.entries x, TysIn k e.1 ∧ TysIn v e.2
  | .tuple ts, x => TysIns ts x
  | .adt _ _ vs, x => TysInAlts vs x
  | .fn ps r, f => ∀ xs, TysIns ps xs → TysIn r (f xs)
  | .dsl k a, x => DslTysWithin Q k a x
def TysIns : (ts : List Ty) → Ty.dens ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => TysIn t x ∧ TysIns ts xs
def TysInAlts : (vs : List (Alt Ty)) → Ty.alts vs → Prop
  | [], e => nomatch e
  | ⟨_, fs⟩ :: _, .inl x => TysInFields fs x
  | _ :: vs, .inr y => TysInAlts vs y
def TysInFields : (ts : List (Field Ty)) → Ty.fdens ts → Prop
  | [], _ => True
  | ⟨_, t⟩ :: ts, (x, xs) => TysIn t x ∧ TysInFields ts xs
end

theorem tysInFields_iff : (fs : List (Field Ty)) → (x : Ty.fdens fs) →
    (TysInFields Q fs x ↔ TysIns Q (fs.map Field.ty) (Fields.toDens x))
  | [], _ => Iff.rfl
  | ⟨_, _⟩ :: fs, (_, xs) => and_congr Iff.rfl (tysInFields_iff fs xs)

mutual
theorem tysIn_isStructureFree : (t : Ty) → t.isStructureFree = true → (x : t.den) → TysIn Q t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => trivial
  | .list t, h, _ => fun x _ => tysIn_isStructureFree t (by simpa [Ty.isStructureFree] using h) x
  | .bag t, h, _ => fun x _ => tysIn_isStructureFree t (by simpa [Ty.isStructureFree] using h) x
  | .table k v, h, _ => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    exact fun e _ => ⟨tysIn_isStructureFree k h.1 e.1, tysIn_isStructureFree v h.2 e.2⟩
  | .tuple ts, h, x => tysIns_isStructureFree ts (by simpa [Ty.isStructureFree] using h) x
  | .adt _ _ vs, h, x => tysInAlts_isStructureFree vs (by simpa [Ty.isStructureFree] using h) x
  | .fn ps r, h, f => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    exact fun xs _ => tysIn_isStructureFree r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.isStructureFree, beq_iff_eq] at h
    subst h
    simp [TysIn, DslTysWithin]
theorem tysIns_isStructureFree : (ts : List Ty) → Ty.isStructureFrees ts = true → (xs : Ty.dens ts) → TysIns Q ts xs
  | [], _, _ => trivial
  | t :: ts, h, (x, xs) => by
    simp only [Ty.isStructureFrees, Bool.and_eq_true] at h
    exact ⟨tysIn_isStructureFree t h.1 x, tysIns_isStructureFree ts h.2 xs⟩
theorem tysInAlts_isStructureFree : (vs : List (Alt Ty)) → Ty.isStructureFreess vs = true → (x : Ty.alts vs) → TysInAlts Q vs x
  | [], _, e => nomatch e
  | ⟨_, fs⟩ :: _, h, .inl x => by
    simp only [Ty.isStructureFreess, Bool.and_eq_true] at h
    exact tysInFields_isStructureFree fs h.1 x
  | _ :: vs, h, .inr y => by
    simp only [Ty.isStructureFreess, Bool.and_eq_true] at h
    exact tysInAlts_isStructureFree vs h.2 y
theorem tysInFields_isStructureFree : (fs : List (Field Ty)) → Ty.isStructureFreeFields fs = true → (xs : Ty.fdens fs) →
    TysInFields Q fs xs
  | [], _, _ => trivial
  | ⟨_, t⟩ :: fs, h, (x, xs) => by
    simp only [Ty.isStructureFreeFields, Bool.and_eq_true] at h
    exact ⟨tysIn_isStructureFree t h.1 x, tysInFields_isStructureFree fs h.2 xs⟩
end

end

variable {Q : Ty → Prop}

theorem Var.tysIn : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens Γ) → TysIns Q Γ ρ → TysIn Q t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.tysIn v _ h.2

theorem Dens.tysIn_append : {a b : List Ty} → (xs : Ty.dens a) → (ys : Ty.dens b) → TysIns Q a xs → TysIns Q b ys →
    TysIns Q (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.tysIn_append xs ys h.2 h'⟩

theorem Dens.tysIn_get : {ts : List Ty} → (xs : Ty.dens ts) → (k : Fin ts.length) → TysIns Q ts xs →
    TysIn Q (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.tysIn_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.tysIn_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens ts) → (k : Nat) → (hk : ts[k]? = some t) →
    TysIns Q ts xs → TysIn Q t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.tysIn_field xs k _ h.2

theorem Alts.tysIn_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens (vs.get v).tys) →
    TysIns Q (vs.get v).tys x → TysInAlts Q vs (Alts.inj v x)
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, x, h => by
    show TysInFields Q fs _
    rw [tysInFields_iff]; erw [Fields.toDens_ofDens]; exact h
  | _ :: _, ⟨k + 1, hk⟩, x, h => Alts.tysIn_inj (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.tysIn_view : {vs : List (Alt Ty)} → (x : Ty.alts vs) → TysInAlts Q vs x →
    TysIns Q (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => (tysInFields_iff Q _ _).1 h
  | _ :: _, .inr y, h => Alts.tysIn_view y h

theorem Alts.tysIn_proj : {vs : List (Alt Ty)} → (x : Ty.alts vs) → (v : Fin vs.length) → {y : Ty.dens (vs.get v).tys} →
    Alts.proj x v = some y → TysInAlts Q vs x → TysIns Q (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact (tysInFields_iff Q _ _).1 h
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.tysIn_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

mutual
theorem Pat.tysIn_match {t : Ty} {Δ : List Ty} : (p : Pat t Δ) → (x : t.den) → {δ : Ty.dens Δ} → p.match x = some δ →
    TysIn Q t x → TysIns Q Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.tysIn_match ps x hm h
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.tysIn_match ps y hm (Alts.tysIn_proj x v hy h)
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.tysIn_append (b := [t]) δ (x, ()) (Pat.tysIn_match p x hδ h) ⟨h, trivial⟩
theorem Pats.tysIn_match {ts : List Ty} {Δ : List Ty} : (ps : Pats ts Δ) → (xs : Ty.dens ts) → {δ : Ty.dens Δ} →
    Pats.match ps xs = some δ → TysIns Q ts xs → TysIns Q Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.tysIn_append a b (Pat.tysIn_match p x ha h.1) (Pats.tysIn_match ps xs hb h.2)
end

theorem tysIn_insert {k v : Ty} (key : k.den) (val : v.den) (t : (Ty.table k v).den) (hk : TysIn Q k key)
    (hv : TysIn Q v val) (ht : ∀ e ∈ Ty.entries t, TysIn Q k e.1 ∧ TysIn Q v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert key val t), TysIn Q k e.1 ∧ TysIn Q v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem BinOp.tysIn {a b c : Ty} (op : BinOp a b c) (x : c.den) : TysIn Q c x := tysIn_isStructureFree Q c op.result_isStructureFree x

/-- A primitive's value keeps `TysIn` where its type arguments have `Q`: the types a value of a `tazuna` type names
are its primitive's type arguments, instantiated. -/
theorem Prim.tysIn (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok args = true) (ha : ∀ a ∈ args, Q a) :
    TysIn Q (p.ty.inst args) (p.den pl args h) := by
  have hl := (Prim.ok_iff.1 h).1
  have hp : ∀ k, k < p.sig.tvars.length → Q ((Ty.param k).inst args) := fun k hk => by
    simp only [Ty.inst, List.getElem?_eq_getElem (hl ▸ hk : k < args.length), Option.getD_some]
    exact ha _ (List.getElem_mem _)
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | exact fun _ _ => tysIn_isStructureFree Q _ rfl _
    | (intro _ _; simp [TysIn, DslTysWithin]; done)
    | skip
  case bagFromList => exact fun ⟨xs, ()⟩ hx => hx.1
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩ y hy
    cases hy with
    | head => exact hx
    | tail _ hy => exact hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩ y hy
    exact hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩ y hy
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hf (x, ()) ⟨hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    change TysInAlts Q _ (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs))
    cases hq : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨hb w (pick_mem _ _ _ hq), trivial⟩
    | error b => cases b <;> exact ⟨tysIn_isStructureFree Q _ rfl _, trivial⟩
  case tableNew => intro _ _ e he; cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hq, -⟩
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, TysIn Q _ e.1 ∧ TysIn Q _ e.2) (TysIns Q [_, _]) _ ?_ pairs _ hq
      (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact tysIn_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact tysIn_insert k v t hk hv ht
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    change TysInAlts Q _ (match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ()))
    cases hl : lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(ht e he).2, trivial⟩
    | none => exact ⟨trivial, trivial⟩
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩ y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩ y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩ e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨(ht e' he').1, hf (e'.1, e'.2, ()) ⟨(ht e' he').1, (ht e' he').2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, TysIn Q (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact ⟨hr, trivial⟩
      · exact hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    change TysIn Q _ (match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact hn (e.2, ()) ⟨(ht e he).2, trivial⟩
    | none => exact ⟨hr, trivial⟩
  case machine =>
    intro _ _
    exact ⟨hp 2 (by decide), hp 3 (by decide)⟩
  case anyService => rintro ⟨v, ⟨⟩⟩ ⟨hv, -⟩; exact hv
  case declareCommand =>
    rintro ⟨x, ⟨⟩⟩ -
    exact ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareQuery =>
    rintro ⟨x, ⟨⟩⟩ -
    exact ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareOwnCommand =>
    rintro ⟨x, ⟨⟩⟩ -
    exact ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareOwnQuery =>
    rintro ⟨x, ⟨⟩⟩ -
    exact ⟨x.2.1 ▸ hp 3 (by decide), x.2.2 ▸ hp 4 (by decide)⟩
  case declareTopic => intro _ _; exact hp 3 (by decide)
  case declareExternalCommand => intro _ _; exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide)⟩
  case declareExternalQuery => intro _ _; exact ⟨hp 0 (by decide), hp 1 (by decide)⟩
  case subscribe => intro _ _; exact hp 1 (by decide)
  case external =>
    rintro ⟨name, ds, ⟨⟩⟩ ⟨-, hd, -⟩
    intro d hdm
    obtain ⟨d', hd', he⟩ := List.mem_filterMap.1 hdm
    have := hd d' hd'
    cases d' <;> simp only [DeclaredV.external?, Option.some.injEq, reduceCtorEq] at he <;> subst he <;> exact this
  case service =>
    rintro ⟨name, initial, apply, decl, subs, ms, xs, inv, deadline, bnds, scs, ⟨⟩⟩ ⟨-, -, -, hd, hs, hm, -⟩
    exact ⟨hp 0 (by decide), hp 1 (by decide), hp 2 (by decide), hm, hd, hs⟩
  case spec =>
    rintro ⟨services, externals, ⟨⟩⟩ ⟨hs, hx, -⟩
    refine ⟨fun v hv => ?_, hx⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have h : ServiceDecl.TysWithin Q w := hs w hw
    refine ⟨⟨h.data, h.event, h.caller, h.machines, h.declarations, fun s hs' => ?_⟩, fun x hx' => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs'
      exact h.subscriptions y hy
    · obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hx'
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact hx e he d hd'

section
variable {G : List Ty} (D : Defs G) (hg : ∀ {t : Ty} (y : Var G t), TysIn Q t (y.get D.eval))
include hg
set_option linter.unusedSectionVars false

/-- The type arguments of each primitive an expression names. -/
abbrev primArgsV : Visit G Ty where
  own e := match e with
    | .prim _ args _ _ => args
    | _ => []

abbrev ArgsWith (Q : Ty → Prop) (xs : List Ty) : Prop := ∀ u ∈ xs, Q u

abbrev ArgsWithin (n : Nat) (xs : List Ty) : Prop := ArgsWith (·.within n = true) xs

mutual
/-- An expression's value keeps `TysIn` where its variables, the globals it names and its primitives' type arguments
do. -/
theorem ExprAt.tysIn {Γ : List Ty} {t : Ty} : (e : Expr G Γ t) → ArgsWith Q (e.collect primArgsV) →
    (ρ : Ty.dens Γ) → TysIns Q Γ ρ → TysIn Q t (e.eval D D.eval ρ)
  | .int _, _, _, _ | .str _, _, _, _ | .bool _, _, _, _ => trivial
  | .var v, _, ρ, hρ => Var.tysIn v ρ hρ
  | .global v, _, _, _ => hg v
  | .ctor v es _, ha, ρ, hρ => Alts.tysIn_inj v _ (ExprsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ)
  | .field _ k _ e _, ha, ρ, hρ => by
    have he := Alts.tysIn_view _ (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ)
    simp only [ExprAt.eval]
    exact Dens.tysIn_field _ k _ he
  | .index e k _, ha, ρ, hρ => Dens.tysIn_get _ k (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ)
  | .update e p _, ha, ρ, hρ => by
    have hx := ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ
    simp only [ExprAt.eval]
    refine Alts.tysIn_inj ⟨0, by simp⟩ _ (PatchAt.tysIn p (fun u hu => ha u (by simp [hu])) ρ hρ _ ?_)
    revert hx
    generalize ExprAt.eval D D.eval e ρ = x
    match x with
    | .inl y => exact fun h => (tysInFields_iff Q _ _).1 h
  | .call f args, ha, ρ, hρ => by
    show TysIn Q _ (ExprAt.eval D D.eval f ρ (ExprsAt.eval D D.eval args ρ))
    exact ExprAt.tysIn f (fun u hu => ha u (by simp [hu])) ρ hρ _
      (ExprsAt.tysIn args (fun u hu => ha u (by simp [hu])) ρ hρ)
  | .lam body, ha, ρ, hρ => fun xs hxs =>
    ExprAt.tysIn body (fun u hu => ha u (by simp [hu])) _ (Dens.tysIn_append xs ρ hxs hρ)
  | .let_ e body, ha, ρ, hρ =>
    ExprAt.tysIn body (fun u hu => ha u (by simp [hu])) _ ⟨ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ, hρ⟩
  | .case e cs _ _, ha, ρ, hρ =>
    ClausesAt.tysIn cs (fun u hu => ha u (by simp [hu])) ρ hρ _ (ExprAt.tysIn e (fun u hu => ha u (by simp [hu])) ρ hρ) _
  | .list items _, ha, ρ, hρ => ItemsAt.tysIn items (fun u hu => ha u (by simp [hu])) ρ hρ
  | .tuple es _, ha, ρ, hρ => ExprsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ
  | .bin op _ _ _, _, _, _ => BinOp.tysIn op _
  | .not _, _, _, _ | .neg _, _, _, _ => trivial
  | .prim p args h pl, ha, _, _ => Prim.tysIn p pl args h fun u hu => ha u (by simp [hu])
  | .close .., _, _, _ => by simp [TysIn, DslTysWithin]
  | .closeRequest .., _, _, _ => by simp [TysIn, DslTysWithin]
theorem ExprsAt.tysIn {Γ ts : List Ty} : (es : Exprs G Γ ts) → ArgsWith Q (es.collect primArgsV) →
    (ρ : Ty.dens Γ) → TysIns Q Γ ρ → TysIns Q ts (ExprsAt.eval D D.eval es ρ)
  | .nil, _, _, _ => trivial
  | .cons e es, ha, ρ, hρ =>
    ⟨ExprAt.tysIn e (fun u hu => ha u (by simp only [ExprsAt.collect]; exact List.mem_append_left _ hu)) ρ hρ,
      ExprsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ⟩
theorem ItemsAt.tysIn {Γ : List Ty} {t : Ty} : (items : Items G Γ t) → ArgsWith Q (items.collect primArgsV) →
    (ρ : Ty.dens Γ) → TysIns Q Γ ρ → ∀ x ∈ ItemsAt.eval D D.eval items ρ, TysIn Q t x
  | .nil, _, _, _, _, hx => by cases hx
  | .cons e es, ha, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.tysIn e (fun u hu => ha u (by simp only [ItemsAt.collect]; exact List.mem_append_left _ hu)) ρ hρ
    | tail _ hx => exact ItemsAt.tysIn es (fun u hu => ha u (by simp [hu])) ρ hρ x hx
theorem PatchAt.tysIn {Γ ts : List Ty} : (p : Patch G Γ ts) → ArgsWith Q (p.collect primArgsV) →
    (ρ : Ty.dens Γ) → TysIns Q Γ ρ → (xs : Ty.dens ts) → TysIns Q ts xs → TysIns Q ts (PatchAt.eval D D.eval p ρ xs)
  | .nil, _, _, _, (), _ => trivial
  | .keep rest, ha, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ xs hx.2⟩
  | .set e rest, ha, ρ, hρ, (_, xs), hx =>
    ⟨ExprAt.tysIn e (fun u hu => ha u (by simp only [PatchAt.collect]; exact List.mem_append_left _ hu)) ρ hρ,
      PatchAt.tysIn rest (fun u hu => ha u (by simp [hu])) ρ hρ xs hx.2⟩
theorem ClausesAt.tysIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses G Γ t r sh ne) →
    ArgsWith Q (cs.collect primArgsV) → (ρ : Ty.dens Γ) → TysIns Q Γ ρ → (x : t.den) → TysIn Q t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → TysIn Q r (ClausesAt.eval D D.eval cs ρ x h)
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

def primArgsC : Collect Ty := fun _ e => e.collect primArgsV

/-- A global's value keeps `TysIn` where every primitive the program's bodies name has type arguments that have `Q`. -/
theorem Defs.tysIn : {G : List Ty} → (D : Defs G) → ArgsWith Q (D.collect primArgsC) → {t : Ty} → (y : Var G t) →
    TysIn Q t (y.get D.eval)
  | _ :: _, .snoc defs _ body, ha, _, .here =>
    ExprAt.tysIn defs (fun y => Defs.tysIn defs (fun u hu => ha u (by simp [Defs.collect, hu])) y) body
      (fun u hu => ha u (by simp [Defs.collect, primArgsC, hu])) () trivial
  | _ :: _, .snoc defs _ _, ha, _, .there v => Defs.tysIn defs (fun u hu => ha u (by simp [Defs.collect, hu])) v

theorem Program.tysIn {t : Ty} (p : Program t) (ha : ArgsWith Q (p.defs.collect primArgsC)) : TysIn Q t p.eval :=
  Defs.tysIn p.defs ha p.root

theorem DeclaredV.TysWithin.wire {d e c : Ty} {decl : DeclaredV d e c} (h : decl.TysWithin Q) :
    ∀ t ∈ decl.wireTypes, Q t := by
  cases decl <;> simp_all [DeclaredV.TysWithin, DeclaredV.wireTypes, DeclaredV.types]

theorem ServiceIn.TysWithin.command {O N : Type} {v : ServiceIn O N} (h : v.TysWithin Q) {x : CommandV v.data v.event v.caller}
    (hx : x ∈ v.commands) : Q x.payload ∧ Q x.rejection := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.command?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem ServiceIn.TysWithin.query {O N : Type} {v : ServiceIn O N} (h : v.TysWithin Q) {x : QueryV v.data v.caller}
    (hx : x ∈ v.queries) : Q x.payload ∧ Q x.result := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.query?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem ServiceIn.TysWithin.ownCommand {O N : Type} {v : ServiceIn O N} (h : v.TysWithin Q) {x : OwnCommandV v.data v.event}
    (hx : x ∈ v.ownCommands) : Q x.payload ∧ Q x.rejection := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.ownCommand?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem ServiceIn.TysWithin.ownQuery {O N : Type} {v : ServiceIn O N} (h : v.TysWithin Q) {x : OwnQueryV v.data}
    (hx : x ∈ v.ownQueries) : Q x.payload ∧ Q x.result := by
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.1 hx
  have := h.decl.declarations d hd
  cases d <;> simp only [DeclaredV.ownQuery?, Option.some.injEq, reduceCtorEq] at he
  subst he; exact this

theorem UnresolvedService.tysWithin_canon {v : UnresolvedService} (h : v.TysWithin Q) : v.canon.TysWithin Q :=
  ⟨⟨h.decl.data, h.decl.event, h.decl.caller, h.decl.machines,
    fun d hd => h.decl.declarations d (mem_byNameThen.1 hd), fun s hs => h.decl.subscriptions s (mem_byNameThen.1 hs)⟩,
    fun x hx => h.declared x (mem_byNameThen.1 hx)⟩

theorem ServiceIn.TysWithin.mono {O N : Type} {Q' : Ty → Prop} (hQ : ∀ t, Q t → Q' t) {v : ServiceIn O N} (h : v.TysWithin Q) :
    v.TysWithin Q' := by
  have hd : ∀ {r e c : Ty} (d : DeclaredV r e c), d.TysWithin Q → d.TysWithin Q' := fun d h => by
    cases d <;> simp_all [DeclaredV.TysWithin]
  exact ⟨⟨hQ _ h.decl.data, hQ _ h.decl.event, hQ _ h.decl.caller,
    fun m hm => ⟨hQ _ (h.decl.machines m hm).1, hQ _ (h.decl.machines m hm).2⟩,
    fun d hm => hd d (h.decl.declarations d hm), fun s hs => hQ _ (h.decl.subscriptions s hs)⟩,
    fun x hx => hd x.2 (h.declared x hx)⟩

theorem UnresolvedSpec.TysWithin.mono {Q' : Ty → Prop} (hQ : ∀ t, Q t → Q' t) {s : UnresolvedSpec} (h : s.TysWithin Q) :
    s.TysWithin Q' := by
  have hd : ∀ {r e c : Ty} (d : DeclaredV r e c), d.TysWithin Q → d.TysWithin Q' := fun d h => by
    cases d <;> simp_all [DeclaredV.TysWithin]
  exact ⟨fun v hv => (h.services v hv).mono hQ,
    fun x hx d hm => hd d (h.externals x hx d hm)⟩

theorem UnresolvedSpec.tysWithin_canon {s : UnresolvedSpec} (h : s.TysWithin Q) : s.canon.TysWithin Q := by
  refine ⟨fun v hv => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_byName.1 hv)
    exact UnresolvedService.tysWithin_canon (h.services w hw)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_byName.1 hx)
    exact fun d hd => h.externals y hy d (mem_byNameThen.1 hd)

section
variable {G : List Ty} {P : Ty → Prop} {α : Type} (v : Visit G α) (Q : α → Prop)
  (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr G Γ t), e.All P → ∀ x ∈ v.own e, Q x)
include hown

theorem ExprAt.child_within {Γ : List Ty} {t : Ty} (e : Expr G Γ t) (hparts : e.Parts P → ∀ x ∈ e.parts v, Q x)
    (h : P t ∧ e.Parts P) : ∀ x ∈ v.own e ++ e.parts v, Q x := fun x hx =>
  (List.mem_append.1 hx).elim (hown e h x) (hparts h.2 x)

mutual
theorem ExprAt.parts_within {Γ : List Ty} {t : Ty} : (e : Expr G Γ t) → e.Parts P → ∀ x ∈ e.parts v, Q x
  | .int _, _, _, hx | .str _, _, _, hx | .bool _, _, _, hx | .var _, _, _, hx | .global _, _, _, hx
  | .prim .., _, _, hx => by simp [ExprAt.parts] at hx
  | .ctor _ es _, h, x, hx | .tuple es _, h, x, hx => ExprsAt.collect_within es h x (by simpa [ExprAt.parts] using hx)
  | .field _ _ _ e _, h, x, hx | .index e _ _, h, x, hx | .lam e, h, x, hx | .not e, h, x, hx | .neg e, h, x, hx =>
    ExprAt.child_within v Q hown e (ExprAt.parts_within e) h x (by simpa [ExprAt.parts] using hx)
  | .update e p _, h, x, hx => by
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
theorem ExprsAt.collect_within {Γ ts : List Ty} : (es : Exprs G Γ ts) → es.All P → ∀ x ∈ es.collect v, Q x
  | .nil, _, _, hx => by simp [ExprsAt.collect] at hx
  | .cons e es, h, x, hx => by
    simp only [ExprsAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact ExprsAt.collect_within es h.2 x hx
theorem ItemsAt.collect_within {Γ : List Ty} {t : Ty} : (es : Items G Γ t) → es.All P → ∀ x ∈ es.collect v, Q x
  | .nil, _, _, hx => by simp [ItemsAt.collect] at hx
  | .cons e es, h, x, hx => by
    simp only [ItemsAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact ItemsAt.collect_within es h.2 x hx
theorem PatchAt.collect_within {Γ ts : List Ty} : (p : Patch G Γ ts) → p.All P → ∀ x ∈ p.collect v, Q x
  | .nil, _, _, hx => by simp [PatchAt.collect] at hx
  | .keep rest, h, x, hx => PatchAt.collect_within rest h x (by simpa [PatchAt.collect] using hx)
  | .set e rest, h, x, hx => by
    simp only [PatchAt.collect, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hown e h.1 x hx
    · exact ExprAt.parts_within e h.1.2 x hx
    · exact PatchAt.collect_within rest h.2 x hx
theorem ClausesAt.collect_within {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : Clauses G Γ t r sh ne) → cs.All P → ∀ x ∈ cs.collect v, Q x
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

theorem ExprAt.collect_of_within {Γ : List Ty} {t : Ty} (e : Expr G Γ t) (h : e.All P) : ∀ x ∈ e.collect v, Q x :=
  ExprAt.child_within v Q hown e (ExprAt.parts_within v Q hown e) h

end

theorem Defs.collect_of_within {P : Ty → Prop} {α : Type} (f : Collect α) (Q : α → Prop)
    (hf : ∀ {G : List Ty} {t : Ty} (D : Defs G) (body : Expr G [] t), body.All P → ∀ x ∈ f D body, Q x) :
    {G : List Ty} → (D : Defs G) → D.All P → ∀ x ∈ D.collect f, Q x
  | [], .nil, _, _, hx => by cases hx
  | _ :: _, .snoc defs _ body, h, x, hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact Defs.collect_of_within f Q hf defs h.1 x hx
    · exact hf defs body h.2 x hx

/-- Every type the program's expressions are at (`tysC`), every type argument of a primitive they name, and every type a
function they write captures is within its type table, which starts with the prelude: so a line can name each declared
type the engine meets. -/
structure Program.TysWithin {r : Ty} (p : Program r) : Prop where
  prelude : PreludeIn p.types.length
  nodes : ArgsWithin p.types.length (p.defs.collect tysC)
  args : ArgsWithin p.types.length (p.defs.collect primArgsC)
  sites : ∀ s ∈ p.defs.sites, (Ty.tuple s.1).within p.types.length = true

/-- The loader builds every program within its type table (`Program.within`). -/
theorem Program.tysWithin {r : Ty} (p : Program r) : p.TysWithin where
  prelude := p.preludeIn
  nodes := Defs.collect_of_within tysC _ (fun _ body hb => ExprAt.collect_of_within tysV _ (fun e h u hu => by
      cases e <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
        first | (subst hu; exact h.1) | (rcases hu with rfl | rfl; exact h.1; exact h.2.1.1)) body hb)
    p.defs p.within
  args := Defs.collect_of_within primArgsC _ (fun _ body hb => ExprAt.collect_of_within primArgsV _ (fun e h u hu => by
      cases e <;> simp only [List.not_mem_nil] at hu
      exact h.2 u hu) body hb)
    p.defs p.within
  sites := Defs.collect_of_within sitesC _ (fun D body hb => ExprAt.collect_of_within (sitesV D) _ (fun e h s hs => by
      cases e <;> simp only [List.not_mem_nil, List.mem_singleton] at hs <;> (subst hs; exact h.2.1)) body hb)
    p.defs p.within

/-- Every primitive the program names has type arguments the elaborator keeps, ground. -/
theorem Program.argsOk {r : Ty} (p : Program r) : ArgsWith (Ty.Ok p.types true) (p.defs.collect primArgsC) :=
  Defs.collect_of_within primArgsC _ (fun _ body hb => ExprAt.collect_of_within primArgsV _ (fun e h u hu => by
      cases e <;> simp only [List.not_mem_nil] at hu
      exact h.2 u hu) body hb)
    p.defs p.ok

/-- Every site the program makes captures types the elaborator keeps, ground. -/
theorem Program.sitesOk {r : Ty} (p : Program r) : ∀ s ∈ p.defs.sites, Ty.Ok p.types true (Ty.tuple s.1) :=
  Defs.collect_of_within sitesC _ (fun D body hb => ExprAt.collect_of_within (sitesV D) _ (fun e h s hs => by
      cases e <;> simp only [List.not_mem_nil, List.mem_singleton] at hs <;> (subst hs; exact h.2.1)) body hb)
    p.defs p.ok

end Tazuna.Ir
