import Tazuna.Semantics.PendingInv
import Tazuna.Semantics.StepReorder
import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Ir

variable {T : Program}

def Ty.mentions (T : TypeTable) (name : DeclaredName) : Ty → Bool
  | .adt n a => n == .declared name ||
      (TypeDecl.altsAt T n a).attach.any fun ⟨v, _⟩ => v.tys.attach.any fun ⟨t, _⟩ => Ty.mentions T name t
  | .list t | .bag t => Ty.mentions T name t
  | .tuple ts => ts.attach.any fun ⟨t, _⟩ => Ty.mentions T name t
  | .fn ps r => (ps.attach.any fun ⟨t, _⟩ => Ty.mentions T name t) || Ty.mentions T name r
  | .table k w => Ty.mentions T name k || Ty.mentions T name w
  | .dsl _ a => a.attach.any fun ⟨t, _⟩ => Ty.mentions T name t
  | .int | .str | .param _ | .point _ | .id | .span | .bool => false
termination_by t => t.size T

/-- `Ty.mentions` of some type of the list. -/
def Ty.mentionss (T : TypeTable) (name : DeclaredName) (ts : List Ty) : Bool := Ty.mentions T name (.tuple ts)

section
variable {name : DeclaredName} {ts : List Ty}
@[simp] theorem Ty.mentions_tuple : Ty.mentions T name (.tuple ts) = Ty.mentionss T name ts := rfl
@[simp] theorem Ty.mentionss_nil : Ty.mentionss T name [] = false := by rw [Ty.mentionss, Ty.mentions]; rfl
@[simp] theorem Ty.mentionss_cons {t : Ty} : Ty.mentionss T name (t :: ts) = (Ty.mentions T name t || Ty.mentionss T name ts) := by
  rw [Ty.mentionss, Ty.mentionss, Ty.mentions, Ty.mentions]; simp
@[simp] theorem Ty.mentions_adt {n : TypeName} {a : List Ty} :
    Ty.mentions T name (.adt n a) = (n == .declared name || (TypeDecl.altsAt T n a).any fun v => Ty.mentionss T name v.tys) := by
  rw [Ty.mentions]; simp [Ty.mentionss, Ty.mentions, -Ty.mentions_tuple]
@[simp] theorem Ty.mentions_fn {r : Ty} : Ty.mentions T name (.fn ts r) = (Ty.mentionss T name ts || Ty.mentions T name r) := by
  rw [Ty.mentions, Ty.mentionss, Ty.mentions]
@[simp] theorem Ty.mentions_dsl {k : Dsl} : Ty.mentions T name (.dsl k ts) = Ty.mentionss T name ts := by
  rw [Ty.mentions, Ty.mentionss, Ty.mentions]
@[simp] theorem Ty.mentions_list {t : Ty} : Ty.mentions T name (.list t) = Ty.mentions T name t := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_bag {t : Ty} : Ty.mentions T name (.bag t) = Ty.mentions T name t := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_table {k w : Ty} :
    Ty.mentions T name (.table k w) = (Ty.mentions T name k || Ty.mentions T name w) := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_int : Ty.mentions T name .int = false := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_str : Ty.mentions T name .str = false := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_bool : Ty.mentions T name .bool = false := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_id : Ty.mentions T name .id = false := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_span : Ty.mentions T name .span = false := by rw [Ty.mentions]
@[simp] theorem Ty.mentions_point {u : TimeUnit} : Ty.mentions T name (.point u) = false := by rw [Ty.mentions]
theorem Ty.mentionss_eq_false {name : DeclaredName} {ts : List Ty} : Ty.mentionss T name ts = false ↔ ∀ t ∈ ts, Ty.mentions T name t = false := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]
end

def Alts.index {vs : List (Alt Ty)} (x : Ty.alts T vs) : Nat := (Alts.view x).1.val

section
variable (name : DeclaredName) (okV : Nat → Prop)

/-- The events a request's `on_response` returns at any response of a type that cannot hold a value of the type
declaration `name` pass `p`. -/
def RequestV.OkWith {e : Ty} (p : e.den T → Prop) : RequestV T e → Prop
  | .external _ => True
  | .own (.command _ _ j _ f _) => Ty.mentions T name j = false →
      ∀ y, ∀ z ∈ Ty.listItems ((f.eval : (Ty.fn [Ty.result Ty.nil j] (.list e)).den T) y), p z
  | .own (.query _ _ o _ f _) => Ty.mentions T name o = false →
      ∀ y, ∀ z ∈ Ty.listItems ((f.eval : (Ty.fn [o] (.list e)).den T) y), p z

/-- Every value of the type declaration `name` that the value holds, or that a function returns at arguments for which
this holds, is built with a constructor `okV` allows. A kept function is read by its meaning; an own request by the
events its `on_response` returns at any response of a type that cannot hold such a value. An external request's
`on_response` runs only in a later step, so it is not read. -/
def Ok : (t : Ty) → t.den T → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, Ok t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, Ok t x
  | .table k w, x => ∀ e ∈ Ty.entries x, Ok k e.1 ∧ Ok w e.2
  | .tuple ts, x => Dens.All ts (fun t _ x => Ok t x) x
  | .adt n _, x => (n = .declared name → okV (Alts.index (Adt.toAlts x))) ∧
      Alts.All (fun _ y => Dens.All _ (fun t _ x => Ok t x) y) (Adt.toAlts x)
  | .fn ps r, f => ∀ xs, Dens.All ps (fun t _ x => Ok t x) xs → Ok r (f xs)
  | .dsl .closure [t], f => Ok t (Closure.eval (Fun.toClosure (t := t) f))
  | .dsl .request [e], x => RequestV.OkWith name (fun z => Ok e z) (x : RequestV T e)
  | .dsl .requestClosure [.fn ps r], f =>
    ∀ xs, Dens.All ps (fun t _ x => Ok t x) xs → Ok r (Closure.eval (RequestFun.toClosure (ps := ps) (r := r) f) xs)
  | .dsl _ _, _ => True
termination_by t => t.size T
decreasing_by
  all_goals first
    | decreasing_trivial
    | exact Ty.size_lt_dsl (List.mem_singleton_self _)
    | exact Nat.lt_trans (Ty.size_lt_fn_param ‹_›) (Ty.size_lt_dsl (List.mem_singleton_self _))

/-- `Ok` value by value. -/
abbrev Oks (ts : List Ty) (xs : Ty.dens T ts) : Prop := Dens.All ts (fun t _ x => Ok name okV t x) xs

/-- `Ok` of the variant's fields. -/
abbrev OkAlts (vs : List (Alt Ty)) (x : Ty.alts T vs) : Prop := Alts.All (fun v y => Oks name okV (vs.get v).tys y) x

variable {name okV}

/-! One step of `Ok` per former (it is well-founded, so it unfolds only by its equations). -/
theorem Ok_list {t : Ty} {xs : (Ty.list t).den T} : Ok name okV (.list t) xs ↔ ∀ x ∈ Ty.listItems xs, Ok name okV t x := by
  simp only [Ok]
theorem Ok_bag {t : Ty} {xs : (Ty.bag t).den T} : Ok name okV (.bag t) xs ↔ ∀ x ∈ Ty.bagItems xs, Ok name okV t x := by
  simp only [Ok]
theorem Ok_table {k v : Ty} {x : (Ty.table k v).den T} :
    Ok name okV (.table k v) x ↔ ∀ e ∈ Ty.entries x, Ok name okV k e.1 ∧ Ok name okV v e.2 := by simp only [Ok]
theorem Ok_tuple {ts : List Ty} {x : (Ty.tuple ts).den T} : Ok name okV (.tuple ts) x ↔ Oks name okV ts x := by
  simp only [Ok, Oks]
theorem Ok_adt {n : TypeName} {args : List Ty} {x : (Ty.adt n args).den T} :
    Ok name okV (.adt n args) x ↔ (n = .declared name → okV (Alts.index (Adt.toAlts x))) ∧ OkAlts name okV _ (Adt.toAlts x) := by
  simp only [Ok, OkAlts, Oks]
theorem Ok_fn {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den T} :
    Ok name okV (.fn ps r) f ↔ ∀ xs, Oks name okV ps xs → Ok name okV r (f xs) := by simp only [Ok, Oks]
theorem Ok_closure {t : Ty} {f : (Ty.dsl .closure [t]).den T} :
    Ok name okV (.dsl .closure [t]) f ↔ Ok name okV t (Closure.eval (Fun.toClosure (t := t) f)) := by simp only [Ok]
theorem Ok_request {e : Ty} {x : (Ty.dsl .request [e]).den T} :
    Ok name okV (.dsl .request [e]) x ↔ RequestV.OkWith name (fun z => Ok name okV e z) (x : RequestV T e) := by
  simp only [Ok]

theorem Ok_requestClosure {ps : List Ty} {r : Ty} {f : (Ty.dsl .requestClosure [.fn ps r]).den T} :
    Ok name okV (.dsl .requestClosure [.fn ps r]) f ↔
      ∀ xs, Oks name okV ps xs → Ok name okV r (Closure.eval (RequestFun.toClosure (ps := ps) (r := r) f) xs) := by
  simp only [Ok, Oks]

theorem Ok_dsl_true {k : Dsl} {a : List Ty} {x : (Ty.dsl k a).den T}
    (hk : k ≠ .closure ∧ k ≠ .request ∧ k ≠ .requestClosure) : Ok name okV (.dsl k a) x := by
  obtain ⟨h1, h2, h3⟩ := hk
  cases k <;> simp_all [Ok]

theorem ok_dsl_of (k : Dsl) (a : List Ty) (x : (Ty.dsl k a).den T) (h : Ty.mentionss T name a = false)
    (ih : ∀ t ∈ a, Ty.mentions T name t = false → ∀ x : t.den T, Ok name okV t x)
    (ihr : ∀ ps r, Ty.fn ps r ∈ a → Ty.mentions T name r = false → ∀ x : r.den T, Ok name okV r x) : Ok name okV (.dsl k a) x := by
  have hm := Ty.mentionss_eq_false.1 h
  cases k
  case closure =>
    match a, hm, ih, x with
    | [t], hm, ih, f => exact Ok_closure.2 (ih t (List.mem_singleton_self _) (hm t (List.mem_singleton_self _)) _)
    | [], _, _, _ | _ :: _ :: _, _, _, _ => unfold Ok; trivial
  case request =>
    match a, hm, ih, x with
    | [e], hm, ih, x =>
      refine Ok_request.2 ?_
      match x with
      | .external _ => trivial
      | .own (.command ..) | .own (.query ..) =>
        exact fun _ _ z _ => ih e (List.mem_singleton_self _) (hm e (List.mem_singleton_self _)) z
    | [], _, _, _ | _ :: _ :: _, _, _, _ => unfold Ok; trivial
  case requestClosure =>
    match a, hm, ihr, x with
    | [.fn ps r], hm, ihr, f =>
      have hr : Ty.mentions T name r = false := by
        have := hm _ (List.mem_singleton_self _)
        simp only [Ty.mentions_fn, Bool.or_eq_false_iff] at this; exact this.2
      exact Ok_requestClosure.2 fun xs _ => ihr ps r (List.mem_singleton_self _) hr _
    | [], _, _, _ => unfold Ok; trivial
    | t1 :: _ :: _, _, _, _ => cases t1 <;> (unfold Ok; trivial)
    | [.int], _, _, _ | [.str], _, _, _ | [.list _], _, _, _
    | [.tuple _], _, _, _ | [.adt ..], _, _, _ | [.param _], _, _, _
    | [.bag _], _, _, _ | [.table ..], _, _, _ | [.point _], _, _, _
    | [.id], _, _, _ | [.dsl ..], _, _, _ | [.span], _, _, _ | [.bool], _, _, _ => unfold Ok; trivial
  all_goals unfold Ok; trivial

theorem ok_free : (t : Ty) → Ty.mentions T name t = false → (x : t.den T) → Ok name okV t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by
    simp only [Ok]
  | .list t, h, _ => Ok_list.2 fun x _ => ok_free t (by simpa using h) x
  | .bag t, h, _ => Ok_bag.2 fun x _ => ok_free t (by simpa using h) x
  | .table k w, h, _ => by
    simp only [Ty.mentions_table, Bool.or_eq_false_iff] at h
    exact Ok_table.2 fun e _ => ⟨ok_free k h.1 e.1, ok_free w h.2 e.2⟩
  | .tuple ts, h, x => Ok_tuple.2 (oks_all ts (fun t ht => ok_free t
      (Ty.mentionss_eq_false.1 (by simpa using h) t ht)) x)
  | .adt n a, h, x => by
    simp only [Ty.mentions_adt, Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false,
      Bool.not_eq_true, Ty.mentionss_eq_false] at h
    exact Ok_adt.2 ⟨fun e => absurd e h.1, okAlts_all _ (fun v => oks_all _ (fun t ht =>
      ok_free t (h.2 _ (List.get_mem _ v) t ht))) _⟩
  | .fn ps r, h, f => by
    simp only [Ty.mentions_fn, Bool.or_eq_false_iff] at h
    exact Ok_fn.2 fun xs _ => ok_free r h.2 (f xs)
  | .dsl k a, h, x => ok_dsl_of k a x (by simpa using h) (fun t _ => ok_free t) (fun _ r _ => ok_free r)
termination_by t => t.size T
decreasing_by
  all_goals first
    | decreasing_trivial
    | exact Ty.size_lt_dsl ‹_›
    | exact Nat.lt_trans Ty.size_lt_fn_result (Ty.size_lt_dsl ‹_›)
where
  oks_all : (ts : List Ty) → (∀ t ∈ ts, ∀ x : t.den T, Ok name okV t x) → (xs : Ty.dens T ts) → Oks name okV ts xs
    | [], _, () => trivial
    | t :: ts, h, (x, xs) => ⟨h t List.mem_cons_self x, oks_all ts (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs⟩
  okAlts_all : (vs : List (Alt Ty)) → (∀ v (y : Ty.dens T (vs.get v).tys), Oks name okV (vs.get v).tys y) →
      (x : Ty.alts T vs) → OkAlts name okV vs x
    | [], _, x => nomatch x
    | _ :: _, h, .inl x => h ⟨0, by simp⟩ x
    | _ :: vs, h, .inr y => okAlts_all vs (fun v => h v.succ) y

theorem oks_free (ts : List Ty) (h : Ty.mentionss T name ts = false) (xs : Ty.dens T ts) : Oks name okV ts xs :=
  Ok_tuple.1 (ok_free (.tuple ts) (by simpa using h) xs)

theorem Var.ok : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → Oks name okV Γ ρ → Ok name okV t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.ok v _ h.2

theorem Dens.ok_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → Oks name okV a xs → Oks name okV b ys →
    Oks name okV (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.ok_append xs ys h.2 h'⟩

theorem Dens.ok_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → Oks name okV ts xs →
    Ok name okV (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.ok_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.ok_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    Oks name okV ts xs → Ok name okV t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.ok_field xs k _ h.2

theorem Alts.okAlts_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    Oks name okV (vs.get v).tys x → OkAlts name okV vs (Alts.inj v x)
  | _ :: _, ⟨0, _⟩, _, h => h
  | _ :: vs, ⟨k + 1, hk⟩, x, h => Alts.okAlts_inj (vs := vs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.index_inr {fs : Alt Ty} {vs : List (Alt Ty)} (y : Ty.alts T vs) :
    Alts.index (vs := fs :: vs) (.inr y) = Alts.index y + 1 := by
  simp only [Alts.index, Alts.view, Fin.val_succ]

theorem Alts.index_inj {vs : List (Alt Ty)} (v : Fin vs.length) (x : Ty.dens T (vs.get v).tys) :
    Alts.index (Alts.inj v x) = v.val := by
  simp [Alts.index, Alts.view_inj]

theorem Alts.ok_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → OkAlts name okV vs x →
    Oks name okV (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => h
  | _ :: vs, .inr y, h => Alts.ok_view (vs := vs) y h

theorem Alts.ok_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → OkAlts name okV vs x → Oks name okV (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact h
  | _ :: vs, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.ok_proj (vs := vs) y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

theorem Alts.ok_only {a : Alt Ty} {x : Ty.alts T [a]} (h : OkAlts name okV [a] x) : Oks name okV a.tys (Alts.only x) := by
  match x, h with
  | .inl _, h => exact h

theorem Alts.ok_cast {vs ws : List (Alt Ty)} (e : vs = ws) {x : Ty.alts T vs} (h : OkAlts name okV vs x) :
    OkAlts name okV ws (cast (congrArg (Ty.alts T) e) x) := by
  subst e; exact h

theorem Alts.index_cast {vs ws : List (Alt Ty)} (e : vs = ws) (x : Ty.alts T vs) :
    Alts.index (cast (congrArg (Ty.alts T) e) x) = Alts.index x := by
  subst e; rfl

mutual
theorem Pat.ok_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    Ok name okV t x → Oks name okV Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.ok_match ps x hm (Ok_tuple.1 h)
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.ok_match ps y hm (Alts.ok_proj (Adt.toAlts x) v hy (Ok_adt.1 h).2)
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.ok_append (b := [t]) δ (x, ()) (Pat.ok_match p x hδ h) ⟨h, trivial⟩
theorem Pats.ok_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → Oks name okV ts xs → Oks name okV Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.ok_append a b (Pat.ok_match p x ha h.1) (Pats.ok_match ps xs hb h.2)
end

end

/-- Whether a function is `request_external_command` or `request_external_query`: the request's `on_response` runs in a later step. -/
def externalRequestPrim {T : Signatures} {k : Nat} {Γ ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ _ => p == .requestExternalCommand || p == .requestExternalQuery
  | _ => false

section
variable {T : Signatures} {k : Nat} (name : DeclaredName) (tbl : {s : Signature} → T.At k s → List Nat)

mutual
/-- The constructors of the declaration `name` an expression can build when it runs, by `tbl` for each global and each
kept function: those written in it (a record update builds the type's one constructor), nested functions included,
except in the arguments of an external request. -/
def ExprAt.evs {Γ : List Ty} {t : Ty} : Expr T k Γ t → List Nat
  | .int _ | .str _ | .var _ | .prim .. | .bool _ => []
  | .global v => tbl v.2
  | @ExprAt.ctor _ _ _ _ _ n _ v es _ => (if n = .declared name then [v.val] else []) ++ ExprsAt.evs es
  | .tuple es _ => ExprsAt.evs es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.evs e
  | @ExprAt.update _ _ _ _ _ n _ _ _ e p _ => (if n = .declared name then [0] else []) ++ ExprAt.evs e ++ PatchAt.evs p
  | .call f args => if externalRequestPrim f then [] else ExprAt.evs f ++ ExprsAt.evs args
  | .let_ e body | .bin _ e body _ => ExprAt.evs e ++ ExprAt.evs body
  | .case e cs _ _ => ExprAt.evs e ++ ClausesAt.evs cs
  | .list items _ => ItemsAt.evs items
  | .close s env _ | .closeRequest s env _ _ => ExprsAt.evs env ++ tbl s.2
def ExprsAt.evs {Γ ts : List Ty} : Exprs T k Γ ts → List Nat
  | .nil => []
  | .cons e es => ExprAt.evs e ++ ExprsAt.evs es
def ItemsAt.evs {Γ : List Ty} {t : Ty} : Items T k Γ t → List Nat
  | .nil => []
  | .cons e es => ExprAt.evs e ++ ItemsAt.evs es
def PatchAt.evs {Γ ts : List Ty} : Patch T k Γ ts → List Nat
  | .nil => []
  | .keep rest => PatchAt.evs rest
  | .set e rest => ExprAt.evs e ++ PatchAt.evs rest
def ClausesAt.evs {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ t r sh ne → List Nat
  | .nil => []
  | .cons _ body rest => ExprAt.evs body ++ ClausesAt.evs rest
  | .guarded _ g body rest => ExprAt.evs g ++ ExprAt.evs body ++ ClausesAt.evs rest
end

end

def Code.evs {T : Signatures} (D : Code T) (name : DeclaredName) : Vector (List Nat) T.size :=
  D.table fun e tbl => e.evs name fun h => tbl ⟨h.place, h.place_lt⟩

theorem Code.evs_row {T : Signatures} (D : Code T) (name : DeclaredName) {n : Nat} {s : Signature} (h : T.At n s) :
    h.row (D.evs name) = (D.definition h.place s h.getElem?_place).body.evs name (·.row (D.evs name)) :=
  D.row_table _ h

def AnySite.evs (name : DeclaredName) (s : AnySite T) : List Nat := s.site.found.row (T.code.evs name)

abbrev Closure.evs {t : Ty} (name : DeclaredName) (f : Closure T t) : List Nat := f.asSite.evs name

section
variable {name : DeclaredName} {okV : Nat → Prop}

theorem ok_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T)
    (hk : Ok name okV k key)
    (hv : Ok name okV v val) (ht : ∀ e ∈ Ty.entries t, Ok name okV k e.1 ∧ Ok name okV v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t), Ok name okV k e.1 ∧ Ok name okV v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem Prim.den_ok (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok T args = true) :
    Ok name okV (p.ty.inst args) (p.den T pl args h) := by
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | (refine Ok_fn.2 fun _ _ => ok_free _ ?_ _; simp [Ty.result, Ty.nil, Ty.inst, Alt.tys]; done)
    | exact Ok_fn.2 fun _ _ => Ok_dsl_true (by decide)
    | exact Ok_fn.2 fun _ _ => Ok_request.2 trivial
    | refine Ok_fn.2 ?_
  case bagFromList => exact fun ⟨xs, ()⟩ hx => Ok_bag.2 (Ok_list.1 hx.1)
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩
    refine Ok_bag.2 fun y hy => ?_
    cases hy with
    | head => exact hx
    | tail _ hy => exact Ok_bag.1 hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    exact Ok_bag.2 fun y hy => Ok_bag.1 hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩
    refine Ok_bag.2 fun y hy => ?_
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact Ok_fn.1 hf (x, ()) ⟨Ok_bag.1 hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    refine Ok_adt.2 ⟨nofun, ?_⟩
    change OkAlts name okV _ (Adt.toAlts (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs)))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨Ok_bag.1 hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨ok_free _ (by simp [Ty.pickError, Ty.inst, Alt.tys]) _, trivial⟩
  case tableNew => intro _ _; exact Ok_table.2 fun e he => by cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    refine Ok_table.2 ?_
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, Ok name okV _ e.1 ∧ Ok name okV _ e.2) (Oks name okV [_, _]) _ ?_ pairs _
      (fun a ha => Ok_tuple.1 (Ok_list.1 hp a ha)) (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact ok_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact Ok_table.2 (ok_insert k v t hk hv (Ok_table.1 ht))
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Ok_table.2 fun e he => Ok_table.1 ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Prim.tableGet_ind (Ok name okV _) t k (fun e he => Ok_adt.2 ⟨nofun, (Ok_table.1 ht e he).2, trivial⟩)
      (Ok_adt.2 ⟨nofun, ok_free _ (by simp [Ty.insts, Ty.inst, Ty.nil]) _, trivial⟩)
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine Ok_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (Ok_table.1 ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine Ok_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (Ok_table.1 ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Ok_table.2 fun e he => Ok_table.1 ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩
    refine Ok_table.2 fun e he => ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have h1 := Ok_table.1 ht e' he'
    exact ⟨h1.1, Ok_fn.1 hf (e'.1, e'.2, ()) ⟨h1.1, h1.2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, Ok name okV (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact Ok_adt.2 ⟨nofun, hr, trivial⟩
      · exact Ok_fn.1 hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    exact Prim.tableLookup_ind (Ok name okV _) t k rej next (fun e he => Ok_fn.1 hn (e.2, ()) ⟨(Ok_table.1 ht e he).2, trivial⟩)
      (Ok_adt.2 ⟨nofun, hr, trivial⟩)
  case requestCommand =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    refine Ok_request.2 ?_
    intro hj y z hz
    have hm : Ty.mentionss T name [Ty.result Ty.nil ((Ty.param 3).inst args)] = false := by
      simp only [Ty.inst] at hj; simp [Ty.result, Ty.nil, Ty.inst, Alt.tys, hj]
    exact Ok_list.1 (Ok_fn.1 (Ok_closure.1 ho) y (oks_free _ hm y)) z hz
  case requestQuery =>
    rintro ⟨q, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    refine Ok_request.2 ?_
    intro hj y z hz
    have hm : Ty.mentionss T name [(Ty.param 3).inst args] = false := by simp [hj]
    exact Ok_list.1 (Ok_fn.1 (Ok_closure.1 ho) y (oks_free _ hm y)) z hz
end

section
variable {name : DeclaredName} {okV : Nat → Prop} {k : Nat} (look : {t : Ty} → T.GlobalBelow k t → t.den T)

theorem externalRequestPrim_ok {Γ ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) (hf : externalRequestPrim f = true)
    (ρ : Ty.dens T Γ) (xs : Ty.dens T ps) : Ok name okV r (f.eval look ρ xs) := by
  unfold externalRequestPrim at hf
  split at hf
  · rename_i _ _ q targs hq _
    cases q <;> (try (exfalso; revert hf; decide))
    all_goals
      obtain ⟨a, b, c, ⟨⟩⟩ := xs
      unfold Ok; exact trivial
  · cases hf

end

theorem BinOp.free {name : DeclaredName} {a b c : Ty} : BinOp T a b c → c.mentions T name = false
  | .add | .sub | .mul | .div | .mod | .concat | .lt | .le | .gt | .ge | .and | .or | .eq _ | .ne _ => by simp

section
variable {name : DeclaredName} {okV : Nat → Prop} {k : Nat}
  (hg : ∀ {t : Ty} (g : T.GlobalBelow k t), (∀ i ∈ g.2.row (T.code.evs name), okV i) → Ok name okV t (T.look g))
  (hk : ∀ {Γ : List Ty} {t : Ty} (s : T.SiteBelow k Γ t), (∀ i ∈ s.2.row (T.code.evs name), okV i) →
    ∀ env, Oks (T := T) name okV Γ (Ty.up _ s.hΓ env) → Ok name okV t (Closure.eval ⟨Γ, s.any, env⟩))
include hg hk
set_option linter.unusedSectionVars false

mutual
theorem ExprAt.ok {Γ : List Ty} {t : Ty} : (e : Expr T k Γ t) → (∀ i ∈ e.evs name (·.row (T.code.evs name)), okV i) → (ρ : Ty.dens T Γ) →
    Oks name okV Γ ρ → Ok name okV t (e.eval T.look ρ)
  | .int _, _, _, _ | .str _, _, _, _ | .bool _, _, _, _ => by simp only [Ok]
  | .var v, _, ρ, hρ => Var.ok v ρ hρ
  | .global v, hs, _, _ => hg v hs
  | @ExprAt.ctor _ _ _ _ _ j _ v es _, hs, ρ, hρ => by
    refine Ok_adt.2 ⟨fun e => ?_, ?_⟩
    · simp only [ExprAt.eval, Adt.toAlts_ofAlts, Alts.index_inj]
      exact hs v.val (List.mem_append_left _ (by simp [e]))
    simp only [ExprAt.eval, Adt.toAlts_ofAlts]
    exact Alts.okAlts_inj v _ (ExprsAt.ok es (sub_r hs) ρ hρ)
  | .field _ k hk e _, hs, ρ, hρ => by
    have he := Alts.ok_view _ (Ok_adt.1 (ExprAt.ok e hs ρ hρ)).2
    simp only [ExprAt.eval]
    exact Dens.ok_field _ k _ he
  | .index e k _, hs, ρ, hρ => Dens.ok_get _ k (Ok_tuple.1 (ExprAt.ok e hs ρ hρ))
  | @ExprAt.update _ _ _ _ _ j _ _ hfs e p _, hs, ρ, hρ => by
    have hx := Ok_adt.1 (ExprAt.ok e (sub_r (sub_l hs)) ρ hρ)
    simp only [ExprAt.eval]
    refine Ok_adt.2 ⟨fun h => ?_, ?_⟩
    · rw [Adt.toAlts_ofAlts, Alts.index_cast hfs.symm, Alts.index_inj]
      exact hs 0 (List.mem_append_left _ (List.mem_append_left _ (by simp [h])))
    · rw [Adt.toAlts_ofAlts]
      exact Alts.ok_cast hfs.symm (Alts.okAlts_inj ⟨0, by simp⟩ _ (PatchAt.ok p (sub_r hs) ρ hρ _
        (Alts.ok_only (Alts.ok_cast hfs hx.2))))
  | .call f args, hs, ρ, hρ => by
    simp only [ExprAt.evs] at hs
    split at hs
    · exact externalRequestPrim_ok T.look f (by assumption) ρ _
    · exact Ok_fn.1 (ExprAt.ok f (sub_l hs) ρ hρ) _ (ExprsAt.ok args (sub_r hs) ρ hρ)
  | .lam body, hs, ρ, hρ => Ok_fn.2 fun xs hxs => ExprAt.ok body hs _ (Dens.ok_append xs ρ hxs hρ)
  | .let_ e body, hs, ρ, hρ => ExprAt.ok body (sub_r hs) _ ⟨ExprAt.ok e (sub_l hs) ρ hρ, hρ⟩
  | .case e cs hc _, hs, ρ, hρ => ClausesAt.ok cs (sub_r hs) ρ hρ _ (ExprAt.ok e (sub_l hs) ρ hρ) _
  | .list items _, hs, ρ, hρ => Ok_list.2 (ItemsAt.ok items hs ρ hρ)
  | .tuple es _, hs, ρ, hρ => Ok_tuple.2 (ExprsAt.ok es hs ρ hρ)
  | .bin op _ _ _, _, _, _ => ok_free _ op.free _
  | .not _, _, _, _ => ok_free _ (by simp) _
  | .neg _, _, _, _ => by simp only [Ok]
  | .prim p args h pl, _, _, _ => Prim.den_ok p pl args h
  | .close s env _, hs, ρ, hρ => Ok_closure.2 (hk s (sub_r hs) _ (by
      erw [Ty.up_down]; exact ExprsAt.ok env (sub_l hs) ρ hρ))
  | .closeRequest s env _ _, hs, ρ, hρ => Ok_requestClosure.2 (Ok_fn.1 (hk s (sub_r hs) _ (by
      erw [Ty.up_down]; exact ExprsAt.ok env (sub_l hs) ρ hρ)))
theorem ExprsAt.ok {Γ ts : List Ty} : (es : Exprs T k Γ ts) → (∀ i ∈ ExprsAt.evs name (·.row (T.code.evs name)) es, okV i) →
    (ρ : Ty.dens T Γ) → Oks name okV Γ ρ → Oks name okV ts (ExprsAt.eval T.look es ρ)
  | .nil, _, _, _ => trivial
  | .cons e es, hs, ρ, hρ => ⟨ExprAt.ok e (sub_l hs) ρ hρ, ExprsAt.ok es (sub_r hs) ρ hρ⟩
theorem ItemsAt.ok {Γ : List Ty} {t : Ty} : (items : Items T k Γ t) → (∀ i ∈ ItemsAt.evs name (·.row (T.code.evs name)) items, okV i) →
    (ρ : Ty.dens T Γ) → Oks name okV Γ ρ → ∀ x ∈ ItemsAt.eval T.look items ρ, Ok name okV t x
  | .nil, _, _, _, _, hx => by cases hx
  | .cons e es, hs, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.ok e (sub_l hs) ρ hρ
    | tail _ hx => exact ItemsAt.ok es (sub_r hs) ρ hρ x hx
theorem PatchAt.ok {Γ ts : List Ty} : (p : Patch T k Γ ts) → (∀ i ∈ PatchAt.evs name (·.row (T.code.evs name)) p, okV i) →
    (ρ : Ty.dens T Γ) → Oks name okV Γ ρ → (xs : Ty.dens T ts) → Oks name okV ts xs →
    Oks name okV ts (PatchAt.eval T.look p ρ xs)
  | .nil, _, _, _, (), _ => trivial
  | .keep rest, hs, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.ok rest hs ρ hρ xs hx.2⟩
  | .set e rest, hs, ρ, hρ, (_, xs), hx => ⟨ExprAt.ok e (sub_l hs) ρ hρ, PatchAt.ok rest (sub_r hs) ρ hρ xs hx.2⟩
theorem ClausesAt.ok {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T k Γ t r sh ne) →
    (∀ i ∈ ClausesAt.evs name (·.row (T.code.evs name)) cs, okV i) → (ρ : Ty.dens T Γ) → Oks name okV Γ ρ →
        (x : t.den T) → Ok name okV t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Ok name okV r (ClausesAt.eval T.look cs ρ x h)
  | .nil, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hs, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.ok body (sub_l hs) _ (Dens.ok_append δ ρ (Pat.ok_match p x hm hx) hρ)
    · exact ClausesAt.ok rest (sub_r hs) ρ hρ x hx _
  | .guarded p guard body rest, hs, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.ok body (sub_r (sub_l hs)) _ (Dens.ok_append δ ρ (Pat.ok_match p x hm hx) hρ)
      · exact ClausesAt.ok rest (sub_r hs) ρ hρ x hx h
    · exact ClausesAt.ok rest (sub_r hs) ρ hρ x hx h
end

end

mutual
theorem Program.look_ok {name : DeclaredName} {okV : Nat → Prop} {k : Nat} {t : Ty} (g : T.GlobalBelow k t)
    (h : ∀ i ∈ g.2.row (T.code.evs name), okV i) : Ok name okV t (T.look g) := by
  rw [T.code.evs_row] at h
  rw [Program.look]
  exact ExprAt.ok (fun g' => Program.look_ok g') (fun s' => Program.site_ok s') (T.code.global g) h () trivial
termination_by g.2.place
decreasing_by
  · exact g'.2.place_lt
  · exact s'.2.place_lt
theorem Program.site_ok {name : DeclaredName} {okV : Nat → Prop} {k : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow k Γ t)
    (h : ∀ i ∈ s.2.row (T.code.evs name), okV i) (env : (Ty.tuple Γ).den0 T)
    (henv : Oks (T := T) name okV Γ (Ty.up _ s.hΓ env)) : Ok name okV t (Closure.eval ⟨Γ, s.any, env⟩) := by
  rw [T.code.evs_row] at h
  exact ExprAt.ok (fun g' => Program.look_ok g') (fun s' => Program.site_ok s') (T.code.site s).body h _ henv
termination_by s.2.place
decreasing_by
  · exact g'.2.place_lt
  · exact s'.2.place_lt
end

theorem Closure.ok_eval {name : DeclaredName} {okV : Nat → Prop} {t : Ty} (f : Closure T t)
    (hf : ∀ k ∈ f.evs name, okV k) (henv : Oks (T := T) name okV f.Γ (Ty.up _ f.site.hΓ f.env)) : Ok name okV t f.eval :=
  Program.site_ok f.site hf f.env henv

namespace ServiceV
variable (v : ServiceV T)

def quiet (name : DeclaredName) : Bool :=
  !v.data.mentions T name && !v.caller.mentions T name &&
  v.machines.all (fun m => !m.key.mentions T name && !m.state.mentions T name && !(Ty.tuple m.entry.Γ).mentions T name) &&
  v.commands.all (fun x => !x.payload.mentions T name && !x.rejection.mentions T name && !(Ty.tuple x.decide.Γ).mentions T name) &&
  v.queries.all (fun q => !q.result.mentions T name) &&
  v.ownCommands.all (fun x => !x.payload.mentions T name && !x.rejection.mentions T name && !(Ty.tuple x.decide.Γ).mentions T name) &&
  v.ownQueries.all (fun q => !q.result.mentions T name) &&
  v.reactions.all (fun x => !(Ty.tuple x.react.Γ).mentions T name) &&
  v.subscriptions.all (fun sub => !sub.event.mentions T name && !(Ty.tuple sub.wrap.Γ).mentions T name)

def cascadeEvs (name : DeclaredName) : List Nat :=
  let E := T.code.evs name
  v.machines.flatMap (·.entry.row E) ++ v.reactions.flatMap (·.react.row E) ++ v.ownCommands.flatMap (·.decide.row E)

end ServiceV

structure Quiet (name : DeclaredName) (v : ServiceV T) : Prop where
  data : v.data.mentions T name = false
  caller : v.caller.mentions T name = false
  machines : ∀ m ∈ v.machines,
    m.key.mentions T name = false ∧ m.state.mentions T name = false ∧ (Ty.tuple m.entry.Γ).mentions T name = false
  commands : ∀ x ∈ v.commands,
    x.payload.mentions T name = false ∧ x.rejection.mentions T name = false ∧ (Ty.tuple x.decide.Γ).mentions T name = false
  queries : ∀ q ∈ v.queries, q.result.mentions T name = false
  ownCommands : ∀ x ∈ v.ownCommands,
    x.payload.mentions T name = false ∧ x.rejection.mentions T name = false ∧ (Ty.tuple x.decide.Γ).mentions T name = false
  ownQueries : ∀ q ∈ v.ownQueries, q.result.mentions T name = false
  reactions : ∀ x ∈ v.reactions, (Ty.tuple x.react.Γ).mentions T name = false
  subscriptions : ∀ sub ∈ v.subscriptions, sub.event.mentions T name = false ∧ (Ty.tuple sub.wrap.Γ).mentions T name = false

theorem quiet_facts {v : ServiceV T} {name : DeclaredName} (h : v.quiet name = true) : Quiet name v := by
  simp only [ServiceV.quiet, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h4'⟩, h5'⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, fun m hm => by have := h3 m hm; simp_all, fun x hx => by have := h4 x hx; simp_all,
    fun q hq => by have := h5 q hq; simp_all, fun x hx => by have := h4' x hx; simp_all,
    fun q hq => by have := h5' q hq; simp_all, fun x hx => by have := h6 x hx; simp_all,
    fun x hx => by have := h7 x hx; simp_all⟩

section
variable {name : DeclaredName} {okV : Nat → Prop}

theorem upAlts_index : (vs : List (Alt Ty)) → (h : Ty.isStructureFreess T vs = true) →
    (x : (Ty.semAltsWith Dsl.base T vs).1) → Alts.index (T := T) (Ty.upAlts vs h x) = altIndex vs x
  | [], _, x => nomatch x
  | a :: vs, h, .inl y => by
    rw [Ty.upAlts_inl a vs h (by simp_all) y]; rfl
  | a :: vs, h, .inr y => by
    have hvs : Ty.isStructureFreess T vs = true := by simp_all
    rw [Ty.upAlts_inr a vs h hvs y, Alts.index_inr, upAlts_index vs hvs y]; rfl

theorem altIndex_up {k : TypeName} {a : List Ty} (h : (Ty.adt k a).isStructureFree T = true)
    (x : (Ty.adt k a).den0 T) : Alts.index (Adt.toAlts (Ty.up _ h x)) = altIndex _ (Adt.toAlts x) := by
  rw [Ty.up_adt, Adt.toAlts_ofAlts]; exact upAlts_index _ _ _

theorem ok_variant {V : Option String} {ns : List Nat} {a : List Ty} : (t : Ty) →
    (h : t.isStructureFree T = true) → (x : t.den0 T) → t = .adt (.declared name) a → Ok (T := T) name (· ∈ ns) t (Ty.up t h x) →
    (ns.any fun n => variantName (TypeDecl.altsAt T (.declared name) a) n == V) = false → variantOf t x ≠ V
  | _, h, x, rfl, hok, hns, hv => by
    have hm := (Ok_adt.1 hok).1 rfl
    rw [altIndex_up h x] at hm
    simp only [variantOf] at hv
    have := List.any_eq_false.1 hns _ hm
    simp [hv] at this

theorem oks_up_cons {t : Ty} {ts : List Ty} (h : (Ty.tuple (t :: ts)).isStructureFree T = true) (x : t.den0 T)
    (xs : (Ty.tuple ts).den0 T) (hx : ∀ h' : t.isStructureFree T = true, Ok (T := T) name okV t (Ty.up t h' x))
    (hxs : ∀ h' : (Ty.tuple ts).isStructureFree T = true, Oks (T := T) name okV ts (Ty.up (.tuple ts) h' xs)) :
    Oks (T := T) name okV (t :: ts) (Ty.up (.tuple (t :: ts)) h (x, xs)) := by
  have h' := h
  simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Bool.and_eq_true] at h'
  have hts : (Ty.tuple ts).isStructureFree T = true := h'.2
  erw [Ty.up_tuple t ts h h'.1 hts]
  exact ⟨hx h'.1, hxs hts⟩

theorem down_list {t : Ty} (h : (Ty.list t).isStructureFree T = true) (ht : t.isStructureFree T = true) (xs : List (t.den T)) :
    Ty.down (.list t) h xs = xs.map (Ty.down t ht) := by
  unfold Ty.down; exact cast_list _ _ xs

theorem fn_events {ps : List Ty} {e : Ty} (f : Fun T (.fn ps (.list e))) (hps : (Ty.tuple ps).isStructureFree T = true)
    (xs : (Ty.tuple ps).den0 T) (hf : ∀ z ∈ Ty.listItems (f.eval (Ty.up _ hps xs)), Ok name okV e z) :
    ∀ ev ∈ @id (List (e.den0 T)) (f.fn xs), ∀ h : e.isStructureFree T = true, Ok (T := T) name okV e (Ty.up e h ev) := by
  intro ev hev he
  have hr : (Ty.list e).isStructureFree T = true := he
  have e1 : @id (List (e.den0 T)) (f.fn xs) = (@id (List (e.den T)) (f.eval (Ty.up _ hps xs))).map (Ty.down e he) := by
    rw [Fun.fn_app f hps hr]
    exact down_list hr he _
  rw [e1] at hev
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hev
  rw [Ty.up_down]
  exact hf z hz

end

namespace Step

variable {v : ServiceV T} {name : DeclaredName} {okV : Nat → Prop}

abbrev RequestOk (name : DeclaredName) (okV : Nat → Prop) (req : RequestV T v.event) : Prop := Ok name okV (.dsl .request [v.event]) req

structure AccOk (name : DeclaredName) (okV : Nat → Prop) (b : Bool) (a : Acc v) : Prop where
  events : ∀ ev ∈ a.events, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)
  own : ∀ o ∈ a.own, RequestOk name okV (RequestV.own o.1)
  out : b = true → a.out = [] ∨ a.events ≠ []

theorem accOk_start (b : Bool) (s : State v) : AccOk name okV b ({ state := s } : Acc v) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => .inl rfl⟩

theorem start_ok {b : Bool} : (a : Acc v) → (reqs : List (Requester T × RequestV T v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) →
    AccOk name okV b a → (∀ x ∈ reqs, RequestOk name okV x.2) → (b = true → a.events ≠ []) → AccOk name okV b (start a reqs hok)
  | _, [], _, ha, _, _ => ha
  | a, (_, .external _) :: reqs, _, ha, he, hb =>
    start_ok (a.request _ _ _) reqs _ ⟨ha.events, ha.own, fun hb' => .inr (hb hb')⟩
      (fun y hy => he y (List.mem_cons_of_mem _ hy)) hb
  | a, (snd, .own o) :: reqs, _, ha, he, hb =>
    start_ok _ reqs _ ⟨ha.events, fun o' ho => (List.mem_append.1 ho).elim (ha.own o')
        fun h => by rw [List.mem_singleton.1 h]; exact he (snd, .own o) List.mem_cons_self, ha.out⟩
      (fun y hy => he y (List.mem_cons_of_mem _ hy)) hb

section
variable (hq : Quiet name v) (hc : ∀ k ∈ v.cascadeEvs name, okV k)
include hq hc

theorem enter_ok {m : MachineV T v.data v.event} (hm : m ∈ v.machines) (data : v.data.den0 T) (now : Int)
    (key : m.key.den0 T) (st : m.state.den0 T) : ∀ x ∈ (enter m data now key st).2, RequestOk name okV x.2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  obtain ⟨hk, hs, hΓ⟩ := hq.machines m hm
  have hf := m.entry.ok_eval (okV := okV) (fun k hk' => hc k (by
    simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
    exact .inl (.inl ⟨m, hm, hk'⟩))) (oks_free _ (by simpa using hΓ) _)
  have hy := Ok_fn.1 hf (Ty.up _ m.entry.hps (.inl (data, key, st, now, ()), ())) (oks_free _ (by
    simp [Ty.machineContext, Alt.tys, hk, hs, hq.data]) _)
  exact Ok_list.1 hy req heff

theorem reaction_ok {x : ReactionV T v.data v.event} (hx : x ∈ v.reactions) (ev : v.event.den0 T)
    (hev : ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) (data : v.data.den0 T) (now : Int) :
    ∀ req ∈ x.requestsAt ev data now, RequestOk name okV req := by
  have hf := x.react.ok_eval (okV := okV) (fun k hk' => hc k (by
    simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨x, hx, hk'⟩))) (oks_free _ (by simpa using hq.reactions x hx) _)
  refine Ok_list.1 (Ok_fn.1 hf _ (oks_up_cons _ _ _ (fun _ => ok_free _ (by
    simp [Ty.reactionContext, Alt.tys, hq.data]) _)
    (fun _ => oks_up_cons _ _ _ hev (fun _ => trivial))))

theorem react_ok (s : State v) (ev : v.event.den0 T)
    (hev : ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) :
    ∀ x ∈ (react s ev).2, RequestOk name okV x.2 := by
  let data := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  have hm := mem_reactMachines_effs data s.now ev s.machines
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := hm x h
    simp only [machineStep, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨k, -, rfl⟩, h⟩ := h
    revert h
    unfold reactKey
    split
    · split
      · exact enter_ok hq hc (PerMachine.fst_mem hsm) _ _ _ _ x
      · intro h; cases h
    · exact enter_ok hq hc (PerMachine.fst_mem hsm) _ _ _ _ x
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    exact reaction_ok hq hc hy ev hev data s.now req heff

theorem applyEvents_ok [Runnable v] {b : Bool} : (evs : List (v.event.den0 T)) →
    (∀ ev ∈ evs, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) →
    (a : Acc v) → AccOk name okV b a → AccOk name okV b (applyEvents a evs)
  | [], _, _, ha => ha
  | ev :: evs, hevs, a, ha => by
    rw [applyEvents_cons]
    refine applyEvents_ok evs (fun y hy => hevs y (by simp [hy])) _ ?_
    refine start_ok _ _ _ ?_ (react_ok hq hc a.state ev (hevs ev (by simp))) (fun _ => by simp [Acc.applied])
    refine ⟨fun e he => ?_, ha.own, fun _ => .inr (by simp [Acc.applied])⟩
    rcases List.mem_append.1 he with he | he
    · exact ha.events e he
    · simp only [List.mem_singleton] at he; subst he; exact hevs _ (by simp)

omit hq hc in
theorem result_events {ps : List Ty} {e j : Ty} (f : Fun T (.fn ps (.result (.list e) j)))
    (hps : (Ty.tuple ps).isStructureFree T = true) (xs : (Ty.tuple ps).den0 T)
    (hf : Ok name okV (.result (.list e) j) (f.eval (Ty.up _ hps xs))) {evs : List (e.den0 T)}
    (h : f.fn xs = .inl (evs, ())) : ∀ ev ∈ evs, ∀ he : e.isStructureFree T = true, Ok (T := T) name okV e (Ty.up e he ev) := by
  have hr : (Ty.result (.list e) j).isStructureFree T = true := by
    have := f.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.2
  have hfs : (Ty.tuple [.list e]).isStructureFree T = true := by
    simp [Ty.result, Alt.tys] at hr ⊢; exact hr.1
  have hy : f.eval (Ty.up _ hps xs) = Ty.up _ hr (.inl (evs, ())) := by
    rw [← h, Fun.fn_app f hps hr, Ty.up_down]
  rw [hy] at hf
  have hl : (Ty.list e).isStructureFree T = true := by simpa using hfs
  have hf2 := (Ok_adt.1 hf).2
  erw [Ty.up_adt, Adt.toAlts_ofAlts, Ty.upAlts_inl ⟨"Ok", [⟨none, .list e⟩]⟩ [⟨"Error", [⟨none, j⟩]⟩] _ hfs,
    Ty.up_tuple (.list e) [] hfs hl rfl] at hf2
  intro ev hev he
  have := Ok_list.1 hf2.1
  erw [Ty.up_list e hl he] at this
  exact this _ (List.mem_map_of_mem hev)

theorem execCommand_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk name okV b a) {side : Side}
    (x : CommandEntry T v.data v.event side) (hcm : Ty.mentionss T name [side.commandContext v.data x.payload] = false)
    (hΓ : (Ty.tuple x.decide.Γ).mentions T name = false) (hd : ∀ k ∈ x.decide.evs name, okV k)
    (cx : (side.commandContext v.data x.payload).den0 T) {r : Ran v x.rejection} (h : execCommand a x cx = .ok r) (a' : Acc v)
    (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) : AccOk name okV b a' := by
  have hf := x.decide.ok_eval (okV := okV) hd (oks_free _ (by simpa using hΓ) _)
  have hps : (Ty.tuple [side.commandContext v.data x.payload]).isStructureFree T = true := by
    have := x.decide.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  have ha1 : AccOk name okV b ({ a with state := { a.state with fresh := a.state.fresh + 1 } } : Acc v) :=
    ⟨ha.events, ha.own, ha.out⟩
  simp only [execCommand] at h
  split at h
  · rename_i evs hdec
    split at h
    · cases h
    · cases h
      rcases ha' with h | ⟨_, h⟩ <;> cases h
      refine applyEvents_ok hq hc evs (result_events x.decide hps _ (Ok_fn.1 hf _ (oks_free _ hcm _)) hdec) _ ha1
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact ha1

theorem runCommand_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk name okV b a) (x : OwnCommandV T v.data v.event)
    (hx : x ∈ v.ownCommands) (hd : ∀ k ∈ x.decide.evs name, okV k)
    (payload : x.payload.den0 T) (onResponse : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)))
    (hoa : ∀ y, ∀ z ∈ Ty.listItems (onResponse.eval y), Ok name okV v.event z) {a' : Acc v}
    (h : runCommand a x payload onResponse = .ok a') : AccOk name okV b a' := by
  have hps : (Ty.tuple [Ty.result Ty.nil x.rejection]).isStructureFree T = true := by
    have := onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  simp only [runCommand, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    have hi1 := execCommand_ok hq hc a ha x (by simp [Side.commandContext, Ty.ownCommandContext, Alt.tys, (hq.ownCommands x hx).1, hq.data]) (hq.ownCommands x hx).2.2 hd _ hr
    split at h
    · cases h; exact applyEvents_ok hq hc _ (fn_events onResponse hps _ (hoa _)) _ (hi1 _ (.inl rfl))
    · cases h; exact applyEvents_ok hq hc _ (fn_events onResponse hps _ (hoa _)) _ (hi1 _ (.inr ⟨_, rfl⟩))

theorem runQuery_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk name okV b a) (x : OwnQueryV T v.data)
    (payload : x.payload.den0 T) (onResponse : Fun T (Ty.fn [x.result] (.list v.event)))
    (hoa : ∀ y, ∀ z ∈ Ty.listItems (onResponse.eval y), Ok name okV v.event z) {a' : Acc v}
    (h : runQuery a x payload onResponse = .ok a') : AccOk name okV b a' := by
  have hps : (Ty.tuple [x.result]).isStructureFree T = true := by
    have := onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  simp only [runQuery] at h
  split at h
  · cases h
  · cases h
    refine applyEvents_ok hq hc _ (fn_events onResponse hps _ (hoa _)) _ ?_
    exact ⟨ha.events, ha.own, ha.out⟩

end

section
variable (hq : Quiet name v) (hc : ∀ k ∈ v.cascadeEvs name, okV k)
include hq hc

theorem runOwn_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk name okV b a) (req : OwnSend v)
    (he : RequestOk name okV (RequestV.own req.1)) {a' : Acc v} (h : runOwn a req = .ok a') : AccOk name okV b a' := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩ | ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩
  · have hrej := (hq.ownCommands x hmem).2.1
    refine runCommand_ok hq hc a ha x hmem (fun k hk => hc k ?_) _ _ (Ok_request.1 he hrej) h
    simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
    exact .inr ⟨x, hmem, hk⟩
  · exact runQuery_ok hq hc a ha x _ _ (Ok_request.1 he (hq.ownQueries x hmem)) h

theorem finish_ok [Runnable v] {b : Bool} (s0 : State v) (x : Acc v) (hx : AccOk name okV b x) :
    (∀ ev ∈ (finish s0 x).events, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) ∧
      (b = true → (finish s0 x).out = [] ∨ (finish s0 x).events ≠ []) := by
  unfold finish ended
  split
  · exact ⟨fun _ h => (by cases h), fun _ => .inl rfl⟩
  · rename_i a ha
    split
    · exact ⟨fun _ h => (by cases h), fun _ => .inl rfl⟩
    · have h := settle_keeps (AccOk name okV b) (fun a req rest hown ha a1 h1 =>
        runOwn_ok hq hc { a with own := rest } ⟨ha.events, fun o ho => ha.own o (by rw [hown]; exact List.mem_cons_of_mem _ ho),
          ha.out⟩ req (ha.own req (by rw [hown]; exact List.mem_cons_self)) h1) _ x hx _ ha
      exact ⟨h.events, h.out⟩

theorem fire_ok (s : State v) (t : Option (TimerRef v)) {r : State v × List (Requester T × RequestV T v.event)} :
    fire s t = some r → ∀ x ∈ r.2, RequestOk name okV x.2 := fun h x hx => by
  obtain ⟨ms, hms, k, st, hx⟩ := mem_fire_eff h x hx
  exact enter_ok hq hc (PerMachine.fst_mem hms) _ _ _ _ x hx

end

def EntryOk (name : DeclaredName) (okV : Nat → Prop) : Input v → Prop
  | .command k _ _ => ∀ n ∈ (v.commands.get k).decide.evs name, okV n
  | .query .. => True
  | .response _ ⟨t, _⟩ => t.mentions T name = false ∧ ∀ s ∈ sitesOf T.sites (.fn [t] (.list v.event)),
      (Ty.tuple s.1).mentions T name = false ∧ ∀ n ∈ s.2.any.evs name, okV n
  | .event k _ => ∀ n ∈ (v.subscriptions.get k).wrap.evs name, okV n
  | .clock _ | .timer _ => True

def _root_.Tazuna.Ir.Input.isClock : Input v → Bool
  | .clock _ | .timer _ => true
  | _ => false

theorem step_events [Runnable v] (hq : Quiet name v) (hc : ∀ k ∈ v.cascadeEvs name, okV k)
    (s : State v) (x : Input v) (hx : EntryOk name okV x) :
    (∀ ev ∈ (step v s x).events, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) ∧
      (x.isClock = false → (step v s x).out = [] ∨ (step v s x).events ≠ []) := by
  have fin : ∀ (s0 : State v) (y : Acc v), AccOk name okV true y →
      (∀ ev ∈ (finish s0 y).events, ∀ h : v.event.isStructureFree T = true, Ok name okV v.event (Ty.up _ h ev)) ∧
        (x.isClock = false → (finish s0 y).out = [] ∨ (finish s0 y).events ≠ []) := fun s0 y hy =>
    let h := finish_ok hq hc s0 y hy
    ⟨h.1, fun _ => h.2 rfl⟩
  refine step_cases (fun _ _ => ⟨nofun, fun _ => .inl rfl⟩) (fun a hb => ?_)
  have hca := cascade_inv hb
  cases x with
  | command k caller payload =>
    have hmem : v.commands.get k ∈ v.commands := List.get_mem _ _
    have key : ∀ p : Ty, p.mentions T name = false → Ty.mentionss T name [Ty.commandContext v.data v.caller p] = false :=
      fun p hp => by
        simp [Ty.commandContext, Alt.tys, hp, hq.data, hq.caller]

    exact fin _ _ (execCommand_ok hq hc _ (accOk_start true s) (v.commands.get k) (key _ (hq.commands _ hmem).1)
      (hq.commands _ hmem).2.2 hx _ hca.2 _ (.inl rfl))
  | query => exact hca.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, h, hp, -, rfl⟩ := hca
    refine fin _ _ ?_
    subst h
    obtain ⟨ht, hsites⟩ := hx
    obtain ⟨hΓ, hev⟩ := hsites _ (mem_sitesOf_self (AnySite.mem_sites _))
    have hps : (Ty.tuple [responseTy p.request.result p.request.rejection]).isStructureFree T = true := by
      have := p.request.onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
    have hf := p.request.onResponse.ok_eval (okV := okV) hev (oks_free _ (by simpa using hΓ) _)
    exact applyEvents_ok hq hc _ (fn_events _ hps _ (Ok_list.1 (Ok_fn.1 hf _ (oks_free _ (by
      simp [ht]) _)))) _ (accOk_start true _)
  | event k value =>
    obtain rfl := hca
    refine fin _ _ (applyEvents_ok hq hc _ ?_ _ (accOk_start true _))
    intro ev hev he
    simp only [List.mem_singleton] at hev
    subst hev
    have hsub : v.subscriptions.get k ∈ v.subscriptions := List.get_mem _ _
    obtain ⟨hevt, hΓ⟩ := hq.subscriptions _ hsub
    have hps : (Ty.tuple [(v.subscriptions.get k).event]).isStructureFree T = true := by
      have := (v.subscriptions.get k).wrap.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
    erw [Fun.fn_app _ hps he, Ty.up_down]
    exact Ok_fn.1 (Closure.ok_eval _ hx (oks_free _ (by simpa using hΓ) _)) _ (oks_free _ (by simpa using hevt) _)
  | clock advance =>
    obtain ⟨s', reqs, -, hr, rfl⟩ := hca
    exact ⟨(finish_ok hq hc (b := false) _ _
      (start_ok _ reqs _ (accOk_start false s') (fire_ok hq hc _ _ hr) (fun h => by cases h))).1, fun h' => by cases h'⟩
  | timer t =>
    obtain ⟨s', reqs, -, hr, rfl⟩ := hca
    exact ⟨(finish_ok hq hc (b := false) _ _
      (start_ok _ reqs _ (accOk_start false s') (fire_ok hq hc _ _ hr) (fun h => by cases h))).1, fun h' => by cases h'⟩

end Step

section
variable (name : DeclaredName) (ok : Nat → Bool)

mutual
def Pat.live {t : Ty} {Δ : List Ty} : Pat T t Δ → Bool
  | @Pat.ctor _ n _ _ v ps => (n != .declared name || ok v.val) && Pats.live ps
  | .tuple ps => Pats.live ps
  | .as p => Pat.live p
  | .wild | .bind | .int _ | .str _ | .bool _ => true
def Pats.live {ts : List Ty} {Δ : List Ty} : Pats T ts Δ → Bool
  | .nil => true
  | .cons p ps => Pat.live p && Pats.live ps
end

variable {k : Nat} (E : Vector (List Nat) T.size) (S : Vector (List (AnySite T)) T.size)

def ExprAt.okIn {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : Bool := (e.evs name (·.row E)).all ok

mutual
/-- The kept functions an expression writes when its variables hold only allowed values, with those of every global it
reads (`ExprAt.reachedWith`): a `let` or a `case` whose subject builds only allowed constructors keeps them allowed, and such a
`case` takes only the clauses an allowed value can match. -/
def ExprAt.liveSites {Γ : List Ty} {t : Ty} : Expr T k Γ t → List (AnySite T)
  | .let_ e body => if e.okIn name ok E then e.reachedWith sitesC
      (·.row S) ++ ExprAt.liveSites body else ExprAt.reachedWith sitesC (·.row S) (.let_ e body)
  | .case e cs hc pl => if e.okIn name ok E then e.reachedWith sitesC
      (·.row S) ++ ClausesAt.liveSites cs else ExprAt.reachedWith sitesC (·.row S) (.case e cs hc pl)
  | e => e.reachedWith sitesC (·.row S)
def ClausesAt.liveSites {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ t r sh ne → List (AnySite T)
  | .nil => []
  | .cons p body rest => (if p.live name ok then ExprAt.liveSites body else []) ++ ClausesAt.liveSites rest
  | .guarded p g body rest => (if p.live name ok then g.reachedWith sitesC (·.row S) ++ ExprAt.liveSites body else []) ++
    ClausesAt.liveSites rest
end

def ExprAt.liveUses {Γ : List Ty} {t : Ty} : Expr T k Γ t → List (AnySite T)
  | .lam body => ExprAt.liveSites name ok E S body
  | e => e.reachedWith sitesC (·.row S)

mutual
/-- Whether every value of the declaration `name` the expression's value holds is built with an allowed constructor,
where `A` marks the variables that hold only such values: what a constructor, a list or a function returns, a marked
variable, a global that builds only allowed ones, a call or a part of such values, or any value of a type that cannot
hold one. A `let` marks its variable, and a clause its pattern's, when what they are bound to is such a value. -/
def ExprAt.pure {Γ : List Ty} {t : Ty} (A : List Bool) : Expr T k Γ t → Bool
  | @ExprAt.ctor _ _ _ _ _ n _ v es _ => (n != .declared name || ok v.val) && ExprsAt.pure A es
  | .tuple es _ => ExprsAt.pure A es
  | .list items _ => ItemsAt.pure A items
  | .let_ e body => ExprAt.pure (ExprAt.pure A e :: A) body
  | @ExprAt.lam _ _ _ _ _ ps _ body => ExprAt.pure (List.replicate ps.length true ++ A) body
  | .case e cs _ _ => ClausesAt.pure A (ExprAt.pure A e) cs
  | .global v => !t.mentions T name || (v.2.row E).all ok
  | .var v => !t.mentions T name || A[v.idx]? == some true
  | .call f args => !t.mentions T name || (ExprAt.pure A f && ExprsAt.pure A args)
  | .field _ _ _ e _ | .index e _ _ => !t.mentions T name || ExprAt.pure A e
  | .prim .. => true
  | _ => !t.mentions T name
def ExprsAt.pure {Γ ts : List Ty} (A : List Bool) : Exprs T k Γ ts → Bool
  | .nil => true
  | .cons e es => ExprAt.pure A e && ExprsAt.pure A es
def ItemsAt.pure {Γ : List Ty} {t : Ty} (A : List Bool) : Items T k Γ t → Bool
  | .nil => true
  | .cons e es => ExprAt.pure A e && ItemsAt.pure A es
def ClausesAt.pure {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (A : List Bool) (subject : Bool) :
    Clauses T k Γ t r sh ne → Bool
  | .nil => true
  | @ClausesAt.cons _ _ _ _ _ _ _ _ _ Δ _ body rest | @ClausesAt.guarded _ _ _ _ _ _ _ _ _ Δ _ _ body rest =>
    ExprAt.pure (List.replicate Δ.length subject ++ A) body && ClausesAt.pure A subject rest
end

def ExprAt.pureFn {Γ : List Ty} {t : Ty} : Expr T k Γ t → Bool
  | .lam body => ExprAt.pure name ok E [] body
  | _ => false

end

def RequestFun.liveUses (name : DeclaredName) (ok : Nat → Bool) (E : Vector (List Nat) T.size) (S : T.code.ReachedOf sitesC)
    {ps : List Ty} {r : Ty} (f : RequestFun T ps r) : List (AnySite T) :=
  (T.code.site f.site).body.liveUses name ok E S.1

theorem Alts.index_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) →
    {y : Ty.dens T (vs.get v).tys} → Alts.proj x v = some y → Alts.index x = v.val
  | _ :: _, .inl _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp => by
    erw [Alts.index_inr, Alts.index_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp]
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp => by cases hp

/-- The variables `A` marks hold only values built with allowed constructors. -/
def Marked (name : DeclaredName) (okV : Nat → Prop) : List Bool → (Γ : List Ty) → Ty.dens T Γ → Prop
  | a :: A, t :: Γ, (x, xs) => (a = true → Ok name okV t x) ∧ Marked name okV A Γ xs
  | _, _, _ => True

section
variable {name : DeclaredName} {okV : Nat → Prop}

theorem Marked.get : {A : List Bool} → {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → {ρ : Ty.dens T Γ} → Marked name okV A Γ ρ →
    A[v.idx]? = some true → Ok name okV t (v.get ρ)
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, _, .here, (_, _), hA, h => hA.1 (by simpa [Var.idx] using h)
  | _ :: _, _ :: _, _, .there v, (_, _), hA, h => Marked.get v hA.2 (by simpa [Var.idx] using h)

theorem Marked.append {b : Bool} {A : List Bool} {Γ : List Ty} {ρ : Ty.dens T Γ} (hA : Marked name okV A Γ ρ) :
    {Δ : List Ty} → (δ : Ty.dens T Δ) → (b = true → Oks name okV Δ δ) →
    Marked name okV (List.replicate Δ.length b ++ A) (Δ ++ Γ) (Dens.append δ ρ)
  | [], (), _ => hA
  | _ :: _, (_, δ), h => ⟨fun hb => (h hb).1, Marked.append hA δ fun hb => (h hb).2⟩

end

section
variable {name : DeclaredName} {okV : Nat → Prop} {ok : Nat → Bool}

mutual
theorem Pat.live_of_match (hok : ∀ k, okV k → ok k = true) {t : Ty} {Δ : List Ty} :
    (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ → Ok name okV t x → p.live name ok = true
  | @Pat.ctor _ n _ _ v ps, x, _, hm, hx => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    simp only [Pat.live, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    replace hx := Ok_adt.1 hx
    refine ⟨?_, Pats.live_of_match hok ps y hm (Alts.ok_proj _ v hy hx.2)⟩
    by_cases hj : n = .declared name
    · have := hx.1 hj
      rw [Alts.index_proj _ v hy] at this
      exact .inr (hok _ this)
    · exact .inl hj
  | .tuple ps, x, _, hm, hx => by
    simp only [Pat.live]
    exact Pats.live_of_match hok ps x hm (Ok_tuple.1 hx)
  | .as p, x, _, hm, hx => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, -⟩ := hm
    simp only [Pat.live]
    exact Pat.live_of_match hok p x hδ hx
  | .wild, _, _, _, _ | .bind, _, _, _, _ | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => rfl
theorem Pats.live_of_match (hok : ∀ k, okV k → ok k = true) {ts : List Ty} {Δ : List Ty} :
    (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} → Pats.match ps xs = some δ → Oks name okV ts xs →
    Pats.live name ok ps = true
  | .nil, _, _, _, _ => rfl
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, -⟩ := hm
    simp only [Pats.live, Bool.and_eq_true]
    exact ⟨Pat.live_of_match hok p x ha h.1, Pats.live_of_match hok ps xs hb h.2⟩
end

variable {n : Nat} (hok : ∀ k, ok k = true → okV k)
include hok

set_option linter.unusedSectionVars false

mutual
theorem ExprAt.ok_pure {Γ : List Ty} {t : Ty} {A : List Bool} : (e : Expr T n Γ t) →
    ExprAt.pure name ok (T.code.evs name) A e = true → (ρ : Ty.dens T Γ) → Marked name okV A Γ ρ → Ok name okV t (e.eval T.look ρ)
  | @ExprAt.ctor _ _ _ _ _ j _ v es _, h, ρ, hρ => by
    simp only [ExprAt.pure, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    refine Ok_adt.2 ⟨fun e => ?_, ?_⟩
    · simp only [ExprAt.eval, Adt.toAlts_ofAlts, Alts.index_inj]
      exact hok _ (h.1.resolve_left (fun hn => hn e))
    simp only [ExprAt.eval, Adt.toAlts_ofAlts]
    exact Alts.okAlts_inj v _ (ExprsAt.ok_pure es h.2 ρ hρ)
  | .tuple es _, h, ρ, hρ => Ok_tuple.2 (ExprsAt.ok_pure es h ρ hρ)
  | .list items _, h, ρ, hρ => Ok_list.2 (ItemsAt.ok_pure items h ρ hρ)
  | .let_ e body, h, ρ, hρ => ExprAt.ok_pure body h _ ⟨fun he => ExprAt.ok_pure e he ρ hρ, hρ⟩
  | .lam body, h, _, hρ => Ok_fn.2 fun xs hxs => ExprAt.ok_pure body h _ (hρ.append xs fun _ => hxs)
  | .case e cs _ _, h, ρ, hρ => ClausesAt.ok_pure cs h ρ hρ _ (fun he => ExprAt.ok_pure e he ρ hρ) _
  | .global v, h, _, _ => by
    simp only [ExprAt.pure, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact ok_free _ h _
    · exact Program.look_ok v (fun k hk => hok k (List.all_eq_true.1 h k hk))
  | .var v, h, ρ, hρ => by
    simp only [ExprAt.pure, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact h.elim (fun h => ok_free _ h _) fun h => hρ.get v (eq_of_beq h)
  | .call f args, h, ρ, hρ => by
    simp only [ExprAt.pure, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
    exact h.elim (fun h => ok_free _ h _) fun h => Ok_fn.1 (ExprAt.ok_pure f h.1 ρ hρ) _ (ExprsAt.ok_pure args h.2 ρ hρ)
  | .field _ k _ e _, h, ρ, hρ => by
    simp only [ExprAt.pure, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact h.elim (fun h => ok_free _ h _) fun h => Dens.ok_field _ k _ (Alts.ok_view _ (Ok_adt.1 (ExprAt.ok_pure e h ρ hρ)).2)
  | .index e k _, h, ρ, hρ => by
    simp only [ExprAt.pure, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact h.elim (fun h => ok_free _ h _) fun h => Dens.ok_get _ k (Ok_tuple.1 (ExprAt.ok_pure e h ρ hρ))
  | .prim p args hp pl, _, _, _ => Prim.den_ok p pl args hp
  | .int _, _, _, _ | .str _, _, _, _ | .neg _, _, _, _ | .bool _, _, _, _ => by simp only [Ok]
  | .update .., h, _, _ | .bin .., h, _, _ | .not _, h, _, _ | .close .., h, _, _ | .closeRequest .., h, _, _ =>
    ok_free _ (by revert h; simp [ExprAt.pure]) _
theorem ExprsAt.ok_pure {Γ ts : List Ty} {A : List Bool} : (es : Exprs T n Γ ts) →
    ExprsAt.pure name ok (T.code.evs name) A es = true → (ρ : Ty.dens T Γ) → Marked name okV A Γ ρ →
    Oks name okV ts (ExprsAt.eval T.look es ρ)
  | .nil, _, _, _ => trivial
  | .cons e es, h, ρ, hρ => by
    simp only [ExprsAt.pure, Bool.and_eq_true] at h
    exact ⟨ExprAt.ok_pure e h.1 ρ hρ, ExprsAt.ok_pure es h.2 ρ hρ⟩
theorem ItemsAt.ok_pure {Γ : List Ty} {t : Ty} {A : List Bool} : (items : Items T n Γ t) →
    ItemsAt.pure name ok (T.code.evs name) A items = true → (ρ : Ty.dens T Γ) → Marked name okV A Γ ρ →
    ∀ x ∈ ItemsAt.eval T.look items ρ, Ok name okV t x
  | .nil, _, _, _, _, hx => by cases hx
  | .cons e es, h, ρ, hρ, x, hx => by
    simp only [ItemsAt.pure, Bool.and_eq_true] at h
    cases hx with
    | head => exact ExprAt.ok_pure e h.1 ρ hρ
    | tail _ hx => exact ItemsAt.ok_pure es h.2 ρ hρ x hx
theorem ClausesAt.ok_pure {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} {A : List Bool} {subject : Bool} :
    (cs : Clauses T n Γ t r sh ne) → ClausesAt.pure name ok (T.code.evs name) A subject cs = true → (ρ : Ty.dens T Γ) →
    Marked name okV A Γ ρ → (x : t.den T) → (subject = true → Ok name okV t x) → (h : ∃ s ∈ sh, Shape.Matches t s x) →
    Ok name okV r (ClausesAt.eval T.look cs ρ x h)
  | .nil, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hp, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.pure, Bool.and_eq_true] at hp
    simp only [ClausesAt.eval]
    split
    · rename_i hm
      exact ExprAt.ok_pure body hp.1 _ (hρ.append _ fun hs => Pat.ok_match p x hm (hx hs))
    · exact ClausesAt.ok_pure rest hp.2 ρ hρ x hx _
  | .guarded p g body rest, hp, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.pure, Bool.and_eq_true] at hp
    simp only [ClausesAt.eval]
    split
    · rename_i hm
      split
      · exact ExprAt.ok_pure body hp.1 _ (hρ.append _ fun hs => Pat.ok_match p x hm (hx hs))
      · exact ClausesAt.ok_pure rest hp.2 ρ hρ x hx h
    · exact ClausesAt.ok_pure rest hp.2 ρ hρ x hx h
end

theorem ExprAt.ok_pureFn {Γ ps : List Ty} {r : Ty} (e : Expr T n Γ (.fn ps r)) (h : ExprAt.pureFn name ok (T.code.evs name) e = true)
    (ρ : Ty.dens T Γ) (xs : Ty.dens T ps) : Ok name okV r (e.eval T.look ρ xs) := by
  revert h
  unfold ExprAt.pureFn
  split
  · rename_i h1 h2
    simp only [Ty.fn.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases eq_of_heq h2
    intro h
    exact ExprAt.ok_pure hok _ h _ trivial
  · intro h; cases h

end

section
variable {name : DeclaredName} {okV : Nat → Prop} {ok : Nat → Bool}
  {P : List (AnySite T)} {n : Nat}
  (hok : ∀ k, okV k ↔ ok k = true)
include hok

set_option linter.unusedSectionVars false

theorem ExprAt.okIn_ok {Γ : List Ty} {t : Ty} (e : Expr T n Γ t) (h : e.okIn name ok (T.code.evs name) = true) (ρ : Ty.dens T Γ)
    (hρ : Oks name okV Γ ρ) : Ok name okV t (e.eval T.look ρ) :=
  ExprAt.ok Program.look_ok Program.site_ok e (fun k hk => (hok k).2 (List.all_eq_true.1 h k hk)) ρ hρ

theorem ExprAt.reach_uses {Γ : List Ty} {t : Ty} (e : Expr T n Γ t) (hs : ∀ s ∈ e.reachedWith sitesC (·.row (T.code.reached sitesC)), s ∈ P)
    (ρ : Ty.dens T Γ) (hρ : Reaches P (fun _ => True) Γ ρ) : Reach P (fun _ => True) t (e.eval T.look ρ) := by
  have h := uses_split P hs
  exact ExprAt.reach P _ T.look (Program.reach_look P _ T.code.placed_true) e (e.placed_of_all fun _ => trivial) h.1 h.2 ρ hρ

mutual
theorem ExprAt.reach_live {Γ : List Ty} {t : Ty} : (e : Expr T n Γ t) →
    (∀ s ∈ ExprAt.liveSites name ok (T.code.evs name) (T.code.reached sitesC) e, s ∈ P) →
    (ρ : Ty.dens T Γ) → Reaches P (fun _ => True) Γ ρ → Oks name okV Γ ρ →
    Reach P (fun _ => True) t (e.eval T.look ρ)
  | .let_ e body, hs, ρ, hρ, hoρ => by
    simp only [ExprAt.liveSites] at hs
    by_cases hk : e.okIn name ok (T.code.evs name) = true
    · simp only [hk, ite_true] at hs
      have hx := ExprAt.reach_uses hok e (sub_l hs) ρ hρ
      simp only [ExprAt.eval]
      exact ExprAt.reach_live body (sub_r hs) _ ⟨hx, hρ⟩ ⟨ExprAt.okIn_ok hok e hk ρ hoρ, hoρ⟩
    · simp only [hk] at hs
      exact ExprAt.reach_uses hok _ hs ρ hρ
  | .case e cs hc _, hs, ρ, hρ, hoρ => by
    simp only [ExprAt.liveSites] at hs
    by_cases hk : e.okIn name ok (T.code.evs name) = true
    · simp only [hk, ite_true] at hs
      have hx := ExprAt.reach_uses hok e (sub_l hs) ρ hρ
      simp only [ExprAt.eval]
      exact ClausesAt.reach_live cs (sub_r hs) ρ hρ hoρ _ hx (ExprAt.okIn_ok hok e hk ρ hoρ) _
    · simp only [hk] at hs
      exact ExprAt.reach_uses hok _ hs ρ hρ
  | .int _, hs, ρ, hρ, _ | .str _, hs, ρ, hρ, _ | .var _, hs, ρ, hρ, _
  | .global _, hs, ρ, hρ, _ | .ctor .., hs, ρ, hρ, _ | .field .., hs, ρ, hρ, _
  | .index .., hs, ρ, hρ, _ | .update .., hs, ρ, hρ, _ | .call .., hs, ρ, hρ, _
  | .lam _, hs, ρ, hρ, _ | .list _ _, hs, ρ, hρ, _ | .tuple _ _, hs, ρ, hρ, _
  | .bin .., hs, ρ, hρ, _ | .not _, hs, ρ, hρ, _ | .neg _, hs, ρ, hρ, _
  | .prim .., hs, ρ, hρ, _ | .close .., hs, ρ, hρ, _ | .closeRequest .., hs, ρ, hρ, _ | .bool _, hs, ρ, hρ, _ =>
    ExprAt.reach_uses hok _ hs ρ hρ
theorem ClausesAt.reach_live {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : Clauses T n Γ t r sh ne) → (∀ s ∈ ClausesAt.liveSites name ok (T.code.evs name) (T.code.reached sitesC) cs, s ∈ P) →
    (ρ : Ty.dens T Γ) →
    Reaches P (fun _ => True) Γ ρ → Oks name okV Γ ρ → (x : t.den T) → Reach P (fun _ => True) t x → Ok name okV t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Reach P (fun _ => True) r (ClausesAt.eval T.look cs ρ x h)
  | .nil, _, _, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hs, ρ, hρ, hoρ, x, hx, hox, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      have hl := Pat.live_of_match (fun k => (hok k).1) p x hm hox
      simp only [ClausesAt.liveSites, hl, ite_true] at hs
      exact ExprAt.reach_live body (sub_l hs) _
        (Dens.reach_append P _ δ ρ (Pat.reach_match P _ p x hm hx) hρ)
        (Dens.ok_append δ ρ (Pat.ok_match p x hm hox) hoρ)
    · simp only [ClausesAt.liveSites] at hs
      exact ClausesAt.reach_live rest (sub_r hs) ρ hρ hoρ x hx hox _
  | .guarded p guard body rest, hs, ρ, hρ, hoρ, x, hx, hox, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      have hl := Pat.live_of_match (fun k => (hok k).1) p x hm hox
      simp only [ClausesAt.liveSites, hl, ite_true] at hs
      split
      · exact ExprAt.reach_live body (sub_r (sub_l hs)) _
          (Dens.reach_append P _ δ ρ (Pat.reach_match P _ p x hm hx) hρ)
          (Dens.ok_append δ ρ (Pat.ok_match p x hm hox) hoρ)
      · exact ClausesAt.reach_live rest (sub_r hs) ρ hρ hoρ x hx hox h
    · simp only [ClausesAt.liveSites] at hs
      exact ClausesAt.reach_live rest (sub_r hs) ρ hρ hoρ x hx hox h
end

end

theorem RequestFun.reach_live {name : DeclaredName} {okV : Nat → Prop} {ok : Nat → Bool}
    (hok : ∀ k, okV k ↔ ok k = true) {P' : List (AnySite T)} {ps : List Ty} {r : Ty}
    (f : RequestFun T ps r) (hP' : ∀ s ∈ f.liveUses name ok (T.code.evs name) (T.code.reachedOf sitesC), s ∈ P')
    (hΓ : (Ty.tuple f.Γ).mentions T name = false) (xs : (Ty.tuple ps).den0 T) (hxs : Oks (T := T) name okV ps (Ty.up _ f.hps xs)) :
    Tazuna.Ir.Reach P' (fun _ => True) r (f.apply xs) := by
  unfold RequestFun.apply Closure.eval
  unfold RequestFun.liveUses at hP'
  revert hP'
  generalize (T.code.site f.site).body = body
  intro hP'
  have hρ : Reaches P' (fun _ => True) f.Γ (Ty.up _ f.site.hΓ f.env) :=
    Reach_tuple.1 (reach_isStructureFree P' _ (.tuple f.Γ) f.site.hΓ _)
  have hps : Reaches P' (fun _ => True) ps (Ty.up _ f.hps xs) := Reach_tuple.1 (reach_isStructureFree P' _ (.tuple ps) f.hps _)
  have hdflt : (∀ s ∈ body.reachedWith sitesC (·.row (T.code.reached sitesC)), s ∈ P') → Tazuna.Ir.Reach P' (fun _ => True) r
      (body.eval T.look (Ty.up _ f.site.hΓ f.env) (Ty.up _ f.hps xs)) := fun h =>
    Reach_fn.1 (ExprAt.reach_uses hok body h _ hρ) _ hps
  unfold ExprAt.liveUses at hP'
  revert hP' hdflt
  split
  · rename_i h1 h2
    simp only [Ty.fn.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases eq_of_heq h2
    intro hP' _
    simp only [ExprAt.eval]
    exact ExprAt.reach_live hok _ hP' _ (Dens.reach_append P' _ (Ty.up _ f.hps xs) _ hps hρ)
      (Dens.ok_append _ _ hxs (oks_free _ (by simpa using hΓ) _))
  · intro hP' hdflt
    exact hdflt hP'

/-- The declaration of a custom type of the program's own whose variants hold no value of it, and the variant a value
of it is. -/
def stateIndex : (t : Ty) → t.den0 T → Option (DeclaredName × Nat)
  | .adt (.declared name) a, x => if !(TypeDecl.altsAt T (.declared name) a).any (fun v => Ty.mentionss T name v.tys) then
      some (name, altIndex _ (Adt.toAlts x)) else none
  | _, _ => none

/-- For a machine whose state is such a type `name` (`stateIndex`): `name` and the states a step without a clock line can
enter, its `initial` and those its `on` builds, where `on` returns only states it builds (`ExprAt.pureFn`) and no other
value its `entry` reads can hold a state. -/
def MachineV.enters {d e : Ty} (m : MachineV T d e) : Option (DeclaredName × List Nat) :=
  (stateIndex m.state m.initial).bind fun (name, k) =>
    let E := T.code.evs name
    let ns := k :: m.on.site.found.row E
    if !m.key.mentions T name && !d.mentions T name && !(Ty.tuple m.entry.Γ).mentions T name &&
        (T.code.site m.on.site).body.pureFn name (fun n => ns.contains n) E then some (name, ns) else none

/-- The kept functions a machine's `entry` can write in a step: every one at a clock line, where a timer may enter
any state; else those it writes for the states the step can enter (`MachineV.enters`). -/
def MachineV.liveSites {d e : Ty} (m : MachineV T d e) (S : T.code.ReachedOf sitesC) (clock : Bool) : List (AnySite T) :=
  match clock, m.enters with
  | false, some (name, ns) => m.entry.liveUses name (fun n => ns.contains n) (T.code.evs name) S
  | _, _ => m.entry.row S.1

theorem stateIndex_some : {t : Ty} → {x : t.den0 T} → {name : DeclaredName} → {k : Nat} → stateIndex t x = some (name, k) →
    ∀ (okV : Nat → Prop), okV k → ∀ h : t.isStructureFree T = true, Ok (T := T) name okV t (Ty.up t h x)
  | .adt (.declared n) a, x, name, k, hs => by
    simp only [stateIndex] at hs
    split at hs
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hc
      refine fun okV hk h => Ok_adt.2 ⟨fun _ => by rw [altIndex_up h x]; exact hk, ?_⟩
      exact ok_free.okAlts_all _ (fun v => oks_free _ (hc _ (List.get_mem _ v))) _
    · cases hs
  | .adt (.prelude _) _, _, _, _, hs | .int, _, _, _, hs | .str, _, _, _, hs | .param _, _, _, _, hs | .point _, _, _, _, hs | .id, _, _, _, hs
  | .list _, _, _, _, hs | .bag _, _, _, _, hs | .table .., _, _, _, hs | .tuple _, _, _, _, hs
  | .fn .., _, _, _, hs | .dsl .., _, _, _, hs => by cases hs

theorem MachineV.enters_some {d e : Ty} {m : MachineV T d e} {name : DeclaredName} {ns : List Nat} (h : m.enters = some (name, ns)) :
    (∀ hs : m.state.isStructureFree T = true, Ok (T := T) name (· ∈ ns) m.state (Ty.up _ hs m.initial)) ∧
      m.key.mentions T name = false ∧ d.mentions T name = false ∧ (Ty.tuple m.entry.Γ).mentions T name = false ∧
      (T.code.site m.on.site).body.pureFn name (fun n => ns.contains n) (T.code.evs name) = true := by
  unfold MachineV.enters at h
  obtain ⟨⟨n, k⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hk, hr⟩, hΓ⟩, hp⟩ := hc
    have hok := stateIndex_some hs
    exact ⟨hok _ (List.mem_cons_self ..), hk, hr, hΓ, hp⟩
  · cases h

theorem MachineV.on_enters {d e : Ty} {m : MachineV T d e} {name : DeclaredName} {ns : List Nat} (hm : m.enters = some (name, ns))
    (xs : (Ty.tuple [Ty.machineContext d m.key m.state, e]).den0 T) {s : m.state.den0 T}
    (h : m.on.fn xs = .inr (.inl (s, ()))) (hs : m.state.isStructureFree T = true) : Ok (T := T) name (· ∈ ns) m.state (Ty.up _ hs s) := by
  obtain ⟨-, -, -, -, hp⟩ := MachineV.enters_some hm
  have hps : (Ty.tuple [Ty.machineContext d m.key m.state, e]).isStructureFree T = true := by
    have := m.on.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  have hr : (Ty.next m.state).isStructureFree T = true := by
    have := m.on.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.2
  have hok := ExprAt.ok_pureFn (okV := (· ∈ ns)) (fun k hk => List.mem_of_elem_eq_true hk) (T.code.site m.on.site).body hp
    (Ty.up _ m.on.site.hΓ m.on.env) (Ty.up _ hps xs)
  have hy : m.on.eval (Ty.up _ hps xs) = Ty.up _ hr (.inr (.inl (s, ()))) := by
    rw [← h, Fun.fn_app m.on hps hr, Ty.up_down]
  change Ok name _ _ (m.on.eval (Ty.up _ hps xs)) at hok
  rw [hy] at hok
  have hfs : (Ty.tuple [m.state]).isStructureFree T = true := by simp [hs]
  have hok2 := (Ok_adt.1 hok).2
  erw [Ty.up_adt, Adt.toAlts_ofAlts, Ty.upAlts_inr ⟨"Stay", []⟩ [⟨"Enter", [⟨none, m.state⟩]⟩] _ (by simp [hs]),
    Ty.upAlts_inl ⟨"Enter", [⟨none, m.state⟩]⟩ [] _ hfs, Ty.up_tuple m.state [] hfs hs rfl] at hok2
  exact hok2.1

theorem MachineV.reach_live_entryAt {d e : Ty} (m : MachineV T d e) {P' : List (AnySite T)} {name : DeclaredName} {ns : List Nat}
    (he : m.enters = some (name, ns))
    (hP' : ∀ s ∈ m.entry.liveUses name (fun n => ns.contains n) (T.code.evs name) (T.code.reachedOf sitesC), s ∈ P')
        (key : m.key.den0 T) (st : m.state.den0 T)
    (data : d.den0 T) (now : Int) (hst : ∀ h : m.state.isStructureFree T = true, Ok (T := T) name (· ∈ ns) m.state (Ty.up _ h st)) :
    ∀ req ∈ m.entryAt key st data now, req.Reach P' := by
  obtain ⟨-, hk, hr, hΓ, -⟩ := MachineV.enters_some he
  have hx := RequestFun.reach_live (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩)
    m.entry hP' hΓ (.inl (data, key, st, now, ()), ()) (by
      refine oks_up_cons _ _ _ (fun hc => ?_) (fun _ => trivial)
      have hfs : (Ty.tuple [d, m.key, m.state, .point .ms]).isStructureFree T = true := by
        simp_all [Ty.machineContext]
      refine Ok_adt.2 ⟨nofun, ?_⟩
      erw [Ty.up_adt, Adt.toAlts_ofAlts, Ty.upAlts_inl ⟨"MachineContext", [⟨some "data", d⟩, ⟨some "key", m.key⟩,
        ⟨some "state", m.state⟩, ⟨some "now", .point .ms⟩]⟩ [] _ hfs]
      exact oks_up_cons (t := d) (ts := [m.key, m.state, .point .ms]) hfs data (key, st, now, ()) (fun _ => ok_free _ hr _) (fun _ => oks_up_cons _ _ _ (fun _ => ok_free _ hk _) (fun _ =>
        oks_up_cons _ _ _ hst (fun _ => oks_up_cons (t := .point .ms) (ts := []) _ _ _ (fun _ => ok_free _ (by simp) _)
          (fun _ => trivial)))))
  exact fun req h => Reach_dsl.1 (Reach_list.1 hx req h)

def ServiceV.liveSites (v : ServiceV T) (name : DeclaredName) (ok : Nat → Bool) (clock : Bool) : List (AnySite T) :=
  let E := T.code.evs name
  let S := T.code.reachedOf sitesC
  v.machines.flatMap (·.liveSites S clock) ++ v.reactions.flatMap (·.react.liveUses name ok E S)

namespace Step

variable {v : ServiceV T} {name : DeclaredName} {okV : Nat → Prop} {ok : Nat → Bool}

section
variable (hq : Quiet name v) (hc : ∀ k ∈ v.cascadeEvs name, okV k)
  (hok : ∀ k, okV k ↔ ok k = true) {clock : Bool} {P' : List (AnySite T)} (hP' : ∀ s ∈ v.liveSites name ok clock, s ∈ P')
include hq hc hok hP'

set_option linter.unusedSectionVars false

theorem enter_live {m : MachineV T v.data v.event} (hm : m ∈ v.machines) (data : v.data.den0 T) (now : Int)
    (key : m.key.den0 T) (st : m.state.den0 T) (hst : clock = false → ∀ name ns, m.enters = some (name, ns) →
      ∀ h : m.state.isStructureFree T = true, Ok (T := T) name (· ∈ ns) m.state (Ty.up _ h st)) :
    RequestsReach P' (enter m data now key st).2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  have hin : ∀ s ∈ m.liveSites (T.code.reachedOf sitesC) clock, s ∈ P' := fun s hs => hP' s (by
    simp only [ServiceV.liveSites, List.mem_append, List.mem_flatMap]; exact .inl ⟨m, hm, hs⟩)
  revert hin
  unfold MachineV.liveSites
  split
  · rename_i name ns hen
    intro hin
    exact MachineV.reach_live_entryAt m hen hin key st data now (hst rfl name ns hen) req heff
  · intro hin
    exact MachineV.reach_entryAt P' m hin key st data now req heff

theorem react_live (s : State v) (ev : v.event.den0 T)
    (hev : ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) : RequestsReach P' (react s ev).2 := by
  let data := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  have hm := mem_reactMachines_effs data s.now ev s.machines
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := hm x h
    simp only [machineStep, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨k, -, rfl⟩, h⟩ := h
    revert h
    unfold reactKey
    split
    · split
      · rename_i hon
        exact enter_live hq hc hok hP' (PerMachine.fst_mem hsm) _ _ _ _
          (fun _ _ _ hen hs => MachineV.on_enters hen _ hon hs) x
      · intro h; cases h
    · exact enter_live hq hc hok hP' (PerMachine.fst_mem hsm) _ _ _ _
        (fun _ _ _ hen hs => (MachineV.enters_some hen).1 hs) x
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    have hr := RequestFun.reach_live hok y.react (fun s hs => hP' s (by
      simp only [ServiceV.liveSites, List.mem_append, List.mem_flatMap]; exact .inr ⟨y, hy, hs⟩))
      (hq.reactions y hy) (.inl (data, s.now, ()), ev, ()) (oks_up_cons _ _ _ (fun _ => ok_free _ (by
        simp [Ty.reactionContext, Alt.tys, hq.data]) _)
        (fun _ => oks_up_cons _ _ _ hev (fun _ => trivial)))
    exact Reach_dsl.1 (Reach_list.1 hr req heff)

theorem applyEvents_live [Runnable v] : (evs : List (v.event.den0 T)) →
    (∀ ev ∈ evs, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) →
    (a : Acc v) → QueueOk P' a → QueueOk P' (applyEvents a evs)
  | [], _, _, ha => ha
  | ev :: evs, hevs, a, ha => by
    rw [applyEvents_cons]
    exact applyEvents_live evs (fun y hy => hevs y (by simp [hy])) _
      (start_queue _ _ _ ha (react_live hq hc hok hP' a.state ev (hevs ev (by simp))))

theorem execCommand_live [Runnable v] (a : Acc v) (hqa : QueueOk P' a) {side : Side}
    (x : CommandEntry T v.data v.event side) (hcm : Ty.mentionss T name [side.commandContext v.data x.payload] = false)
    (hΓ : (Ty.tuple x.decide.Γ).mentions T name = false) (hd : ∀ k ∈ x.decide.evs name, okV k)
    (cx : (side.commandContext v.data x.payload).den0 T) {r : Ran v x.rejection}
    (h : execCommand a x cx = .ok r) (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) :
    QueueOk P' a' := by
  have hf := x.decide.ok_eval (okV := okV) hd (oks_free _ (by simpa using hΓ) _)
  have hps : (Ty.tuple [side.commandContext v.data x.payload]).isStructureFree T = true := by
    have := x.decide.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  simp only [execCommand] at h
  split at h
  · rename_i evs hdec
    split at h
    · cases h
    · cases h
      rcases ha' with h | ⟨_, h⟩ <;> cases h
      exact applyEvents_live hq hc hok hP' evs (result_events x.decide hps _ (Ok_fn.1 hf _ (oks_free _ hcm _))
        hdec) { a with state := { a.state with fresh := a.state.fresh + 1 } } hqa
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact hqa

theorem runOwn_live [Runnable v] (a : Acc v) (hqa : QueueOk P' a) (req : OwnSend v)
    (he : RequestOk name okV (RequestV.own req.1)) {a' : Acc v} (h : runOwn a req = .ok a') : QueueOk P' a' := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩ | ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩
  · have hrej := (hq.ownCommands x hmem).2.1
    have hd : ∀ k ∈ x.decide.evs name, okV k := fun k hk => hc k (by
      simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
      exact .inr ⟨x, hmem, hk⟩)
    have hps : (Ty.tuple [Ty.result Ty.nil x.rejection]).isStructureFree T = true := by
      have := onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i r hr
      have hcm : Ty.mentionss T name [Ty.ownCommandContext v.data x.payload] = false := by
        simp [Ty.ownCommandContext, Alt.tys,
          (hq.ownCommands x hmem).1, hq.data]
      have hl := execCommand_live hq hc hok hP' a hqa x hcm (hq.ownCommands x hmem).2.2 hd _ hr
      split at h
      · cases h; exact applyEvents_live hq hc hok hP' _ (fn_events _ hps _ (Ok_request.1 he hrej _)) _ (hl _ (.inl rfl))
      · cases h
        exact applyEvents_live hq hc hok hP' _ (fn_events _ hps _ (Ok_request.1 he hrej _)) _ (hl _ (.inr ⟨_, rfl⟩))
  · have hps : (Ty.tuple [x.result]).isStructureFree T = true := by
      have := onResponse.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
    simp only [runQuery] at h
    split at h
    · cases h
    · cases h
      exact applyEvents_live hq hc hok hP' _ (fn_events _ hps _ (Ok_request.1 he (hq.ownQueries x hmem) _)) a hqa

def LiveOk (name : DeclaredName) (okV : Nat → Prop) (P' : List (AnySite T)) (a : Acc v) : Prop := AccOk name okV false a ∧ QueueOk P' a

theorem liveOk_runOwn [Runnable v] (a : Acc v) (ha : LiveOk name okV P' a) (req : OwnSend v)
    (he : RequestOk name okV (RequestV.own req.1)) {a' : Acc v} (h : runOwn a req = .ok a') : LiveOk name okV P' a' :=
  ⟨runOwn_ok hq hc a ha.1 req he h, runOwn_live hq hc hok hP' a ha.2 req he h⟩

theorem fire_live (hcl : clock = true) (s : State v) (t : Option (TimerRef v))
    {r : State v × List (Requester T × RequestV T v.event)} : fire s t = some r → RequestsReach P' r.2 := fun h x hx => by
  obtain ⟨ms, hms, k, st, hx⟩ := mem_fire_eff h x hx
  exact enter_live hq hc hok hP' (PerMachine.fst_mem hms) _ _ _ _
    (fun h => absurd (hcl.symm.trans h) (by decide)) x hx

end

end Step

/-- The declaration of the service's event type, a custom type of the spec's own; none for any other type. -/
def eventDecl (v : ServiceV T) : Option DeclaredName :=
  match v.event with
  | .adt (.declared name) _ => some name
  | _ => none

theorem eventDecl_some {v : ServiceV T} {name : DeclaredName} (h : eventDecl v = some name) : ∃ a, v.event = .adt (.declared name) a := by
  unfold eventDecl at h
  split at h
  · rename_i j a he; cases h; exact ⟨a, he⟩
  · cases h

/-- The sites that may make the events a step writes: each command's and own command's `decide`, and every site of the
program that has the type of an `on_response` for the service's event.
A subscription's `wrap` is none: the event it makes of an event line's value is applied, never written. -/
def eventSites (v : ServiceV T) : List (AnySite T) :=
  v.commands.map (·.decide.asSite) ++ v.ownCommands.map (·.decide.asSite) ++
    T.sites.filter fun s => match s.t with
      | .fn [_] r => r == .list v.event
      | _ => false

/-- Whether a site neither captures nor takes a value that can hold one of the declaration `name`, so each such value it
returns is one its body builds. -/
def AnySite.quiet (name : DeclaredName) (s : AnySite T) : Bool :=
  !(Ty.tuple s.Γ).mentions T name && match s.t with
    | .fn ps _ => !Ty.mentionss T name ps
    | _ => true

/-- The variants of `t` whose index `keep` keeps, in their order; every variant of a type that is no custom type. -/
def variantsWhere (T : TypeTable) (keep : Nat → Bool) : Ty → List (Option String)
  | .adt name a => ((List.range (TypeDecl.altsAt T name a).length).filter keep).map (variantName (TypeDecl.altsAt T name a))
  | t => variantsOf T t

/-- The variants of the service's events a step can write, in their order: of an event type of the spec's own whose
event sites (`eventSites`) are all quiet, those the sites' bodies build; otherwise every variant. -/
def writtenVariants (v : ServiceV T) : List (Option String) :=
  match eventDecl v with
  | some name =>
    let E := T.code.evs name
    let ns := (eventSites v).flatMap (·.site.found.row E)
    if (eventSites v).all (·.quiet name) then variantsWhere T (fun k => ns.contains k) v.event
    else variantsOf T v.event
  | none => variantsOf T v.event

theorem variantOf_where {name : DeclaredName} {ns : List Nat} : (t : Ty) → (h : t.isStructureFree T = true) → (x : t.den0 T) →
    (∃ a, t = .adt (.declared name) a) → Ok (T := T) name (· ∈ ns) t (Ty.up t h x) →
      variantOf t x ∈ variantsWhere T (fun k => ns.contains k) t := by
  intro t h x ⟨a, he⟩ hok
  subst he
  have hm := (Ok_adt.1 hok).1 rfl
  rw [altIndex_up h x] at hm
  exact List.mem_map.2 ⟨altIndex _ (Adt.toAlts x), List.mem_filter.2 ⟨List.mem_range.2 (altIndex_lt _ _),
    by simpa using hm⟩, rfl⟩

namespace Step

variable {v : ServiceV T} {name : DeclaredName} {okV : Nat → Prop}

/-- What makes the events a site returns built only with constructors `okV` allows. -/
structure SiteOk (name : DeclaredName) (okV : Nat → Prop) (s : AnySite T) : Prop where
  env : (Ty.tuple s.Γ).mentions T name = false
  params : ∀ ps r, s.t = .fn ps r → Ty.mentionss T name ps = false
  evs : ∀ k ∈ s.evs name, okV k

/-- `a`'s events after `pre` are built only with constructors `okV` allows. -/
def EventsOk (name : DeclaredName) (okV : Nat → Prop) (pre : List (v.event.den0 T)) (a : Acc v) : Prop :=
  ∃ rest, a.events = pre ++ rest ∧ ∀ ev ∈ rest, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)

theorem start_events : (a : Acc v) → (reqs : List (Requester T × RequestV T v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) →
    (start a reqs hok).events = a.events
  | _, [], _ => rfl
  | _, (_, .external _) :: reqs, _ => start_events _ reqs _
  | _, (_, .own _) :: reqs, _ => start_events _ reqs _

theorem applyEvents_eventsOk [Runnable v] {pre : List (v.event.den0 T)} : (evs : List (v.event.den0 T)) →
    (∀ ev ∈ evs, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev)) →
    (a : Acc v) → EventsOk name okV pre a → EventsOk name okV pre (applyEvents a evs)
  | [], _, _, ha => ha
  | ev :: evs, hevs, a, ⟨rest, he, hr⟩ => by
    rw [applyEvents_cons]
    refine applyEvents_eventsOk evs (fun y hy => hevs y (List.mem_cons_of_mem _ hy)) _ ⟨rest ++ [ev], ?_, fun y hy => ?_⟩
    · rw [start_events]; simp [Acc.applied, he]
    · rcases List.mem_append.1 hy with hy | hy
      · exact hr y hy
      · rw [List.mem_singleton.1 hy]; exact hevs _ List.mem_cons_self

section

theorem fn_eventsOk {ps : List Ty} {e : Ty} (f : Fun T (.fn ps (.list e))) (hs : SiteOk name okV f.asSite)
    (xs : (Ty.tuple ps).den0 T) : ∀ ev ∈ @id (List (e.den0 T)) (f.fn xs), ∀ h : e.isStructureFree T = true, Ok (T := T) name okV e (Ty.up e h ev) := by
  have hps : (Ty.tuple ps).isStructureFree T = true := by
    have := f.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  exact fn_events f hps xs (Ok_list.1 (Ok_fn.1 (f.ok_eval hs.evs (oks_free _ (by rw [← Ty.mentions_tuple]; exact hs.env) _)) _
    (oks_free _ (hs.params ps _ rfl) _)))

theorem execCommand_eventsOk [Runnable v] {pre : List (v.event.den0 T)} (a : Acc v) (ha : EventsOk name okV pre a) {side : Side}
    (x : CommandEntry T v.data v.event side) (hs : SiteOk name okV x.decide.asSite)
    (cx : (side.commandContext v.data x.payload).den0 T) {r : Ran v x.rejection} (h : execCommand a x cx = .ok r) (a' : Acc v)
    (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) : EventsOk name okV pre a' := by
  have hf := x.decide.ok_eval hs.evs (oks_free _ (by rw [← Ty.mentions_tuple]; exact hs.env) _)
  have hps : (Ty.tuple [side.commandContext v.data x.payload]).isStructureFree T = true := by
    have := x.decide.ht; simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at this; exact this.1
  have ha1 : EventsOk name okV pre ({ a with state := { a.state with fresh := a.state.fresh + 1 } } : Acc v) := ha
  simp only [execCommand] at h
  split at h
  · rename_i evs hdec
    split at h
    · cases h
    · cases h
      rcases ha' with h | ⟨_, h⟩ <;> cases h
      exact applyEvents_eventsOk evs (result_events x.decide hps _ (Ok_fn.1 hf _ (oks_free _ (hs.params _ _ rfl) _)) hdec) _ ha1
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact ha1

variable (hS : ∀ s ∈ eventSites v, SiteOk name okV s)
include hS

theorem onResponse_site {t : Ty} (f : Fun T (.fn [t] (.list v.event))) : SiteOk name okV f.asSite :=
  hS _ (List.mem_append_right _ (List.mem_filter.2 ⟨AnySite.mem_sites _, by simp [Closure.asSite]⟩))

theorem runOwn_eventsOk [Runnable v] {pre : List (v.event.den0 T)} (a : Acc v) (ha : EventsOk name okV pre a) (req : OwnSend v)
    {a' : Acc v} (h : runOwn a req = .ok a') : EventsOk name okV pre a' := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩ | ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩
  · have hd : SiteOk name okV x.decide.asSite :=
      hS _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hmem, rfl⟩)))
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i r hr'
      split at h
      · cases h
        exact applyEvents_eventsOk _ (fn_eventsOk onResponse (onResponse_site hS onResponse) _) _
          (execCommand_eventsOk a ha x hd _ hr' _ (.inl rfl))
      · cases h
        exact applyEvents_eventsOk _ (fn_eventsOk onResponse (onResponse_site hS onResponse) _) _
          (execCommand_eventsOk a ha x hd _ hr' _ (.inr ⟨_, rfl⟩))
  · simp only [runQuery] at h
    split at h
    · cases h
    · cases h
      exact applyEvents_eventsOk _ (fn_eventsOk onResponse (onResponse_site hS onResponse) _) _ ha

theorem finish_eventsOk [Runnable v] {pre : List (v.event.den0 T)} (s0 : State v) (a : Acc v) (he : EventsOk name okV pre a) :
    (finish s0 a).events = [] ∨ ∃ rest, (finish s0 a).events = pre ++ rest ∧
      ∀ ev ∈ rest, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev) := by
  unfold finish ended
  split
  · exact .inl rfl
  · rename_i b hb
    split
    · exact .inl rfl
    · exact .inr (settle_keeps (EventsOk name okV pre)
        (fun a req rest _ ha b h => runOwn_eventsOk hS { a with own := rest } ha req h) _ a he _ hb)

/-- Every event a step writes, so every one but the event a subscription's `wrap` makes of an event line's value, is
built only with constructors `okV` allows, where every event site is. -/
theorem step_eventsOk [Runnable v] (s : State v) (x : Input v) :
    ∀ ev ∈ x.shownEvents (step v s x).events, ∀ h : v.event.isStructureFree T = true, Ok (T := T) name okV v.event (Ty.up _ h ev) := by
  have fin : ∀ (pre : List (v.event.den0 T)) (a : Acc v), (∀ rest, x.shownEvents (pre ++ rest) = rest) →
      EventsOk name okV pre a →
      ∀ ev ∈ x.shownEvents (finish s a).events, ∀ h : v.event.isStructureFree T = true,
        Ok name okV v.event (Ty.up _ h ev) := fun pre a hpre he => by
    rcases finish_eventsOk hS s a he with h | ⟨rest, h, hr⟩
    · rw [h]; intro ev hev; simp [Input.shownEvents] at hev
    · rw [h, hpre]; exact hr
  have none0 : EventsOk name okV ([] : List (v.event.den0 T)) ({ state := s } : Acc v) := ⟨[], rfl, fun _ h => by cases h⟩
  refine step_cases (fun _ _ => by intro ev hev; simp [Input.shownEvents] at hev) (fun a hb => ?_)
  have hca := cascade_inv hb
  cases x with
  | command k caller payload =>
    have hd : SiteOk name okV (v.commands.get k).decide.asSite :=
      hS _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))
    exact fin [] a (fun _ => rfl) (execCommand_eventsOk _ none0 _ hd _ hca.2 a (.inl rfl))
  | query => exact hca.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, h, hp, -, rfl⟩ := hca
    subst h
    exact fin [] _ (fun _ => rfl)
      (applyEvents_eventsOk _ (fn_eventsOk _ (onResponse_site hS _) _) _ ⟨[], rfl, fun _ h => by cases h⟩)
  | event k value =>
    obtain rfl := hca
    refine fin [(v.subscriptions.get k).wrap.fn (value, ())] _ (fun _ => rfl) ⟨[], ?_, fun _ h => by cases h⟩
    rw [applyEvents_cons, applyEvents_nil, start_events]; rfl
  | clock advance =>
    obtain ⟨s', reqs, -, -, rfl⟩ := hca
    exact fin [] _ (fun _ => rfl)
      ⟨[], by rw [start_events]; rfl, fun _ h => by cases h⟩
  | timer t =>
    obtain ⟨s', reqs, -, -, rfl⟩ := hca
    exact fin [] _ (fun _ => rfl)
      ⟨[], by rw [start_events]; rfl, fun _ h => by cases h⟩

end

end Step

/-- The variant of every event a step writes is one of `writtenVariants`. -/
theorem step_written {v : ServiceV T} [Runnable v] (s : State v) (x : Input v) :
    ∀ ev ∈ x.shownEvents (step v s x).events, variantOf v.event ev ∈ writtenVariants v := by
  intro ev hev
  unfold writtenVariants
  split
  · rename_i name hi
    obtain ⟨a, he⟩ := eventDecl_some hi
    split
    · rename_i hq
      have hS : ∀ s ∈ eventSites v, Step.SiteOk name (· ∈ (eventSites v).flatMap
          (·.site.found.row (T.code.evs name))) s := fun s hs => by
        have := List.all_eq_true.1 hq s hs
        simp only [AnySite.quiet, Bool.and_eq_true, Bool.not_eq_true'] at this
        refine ⟨this.1, fun ps r ht => ?_, fun k hk => List.mem_flatMap.2 ⟨s, hs, hk⟩⟩
        have h2 := this.2
        rw [ht] at h2
        simpa using h2
      exact variantOf_where v.event v.event_isStructureFree ev ⟨a, he⟩
        (Step.step_eventsOk hS s x ev hev _)
    · exact variantOf_mem _ ev
  · exact variantOf_mem _ ev

end Tazuna.Ir
