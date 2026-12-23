import Tazuna.Semantics.Reach

namespace Tazuna.Ir

variable {T : TypeTable}

section
variable (I : IdV → Prop)

/-- Every id the value holds, or a function returns at arguments for which this holds, is one of `I`, and the value
holds no fresh source. Evaluation keeps it: no expression makes an id but `fresh`, which needs a source, and
`outside_id`, which makes a named one (`ExprAt.ids`). -/
def IdsIn : (t : Ty) → t.den T → Prop
  | .id, x => I x
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, IdsIn t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, IdsIn t x
  | .table k w, x => ∀ e ∈ Ty.entries x, IdsIn k e.1 ∧ IdsIn w e.2
  | .tuple ts, x => Dens.All ts (fun t _ x => IdsIn t x) x
  | .adt _ _, x => Alts.All (fun _ y => Dens.All _ (fun t _ x => IdsIn t x) y) (Adt.toAlts x)
  | .fn ps r, f => ∀ xs, Dens.All ps (fun t _ x => IdsIn t x) xs → IdsIn r (f xs)
  | .dsl k _, _ => k ≠ .fresh
termination_by t => t.size T

/-- `IdsIn` value by value. -/
abbrev IdsIns (ts : List Ty) (xs : Ty.dens T ts) : Prop := Dens.All ts (fun t _ x => IdsIn I t x) xs

/-- `IdsIn` of the variant's fields. -/
abbrev IdsInAlts (vs : List (Alt Ty)) (x : Ty.alts T vs) : Prop := Alts.All (fun v y => IdsIns I (vs.get v).tys y) x

end

variable {I : IdV → Prop}

/-! One step of `IdsIn` per former (it is well-founded, so it unfolds only by its equations). -/
section IdsStep
theorem IdsIn_id {x : Ty.id.den T} : IdsIn I .id x ↔ I x := by simp only [IdsIn]
theorem IdsIn_list {t : Ty} {xs : (Ty.list t).den T} : IdsIn I (.list t) xs ↔ ∀ x ∈ Ty.listItems xs, IdsIn I t x := by
  simp only [IdsIn]
theorem IdsIn_bag {t : Ty} {xs : (Ty.bag t).den T} : IdsIn I (.bag t) xs ↔ ∀ x ∈ Ty.bagItems xs, IdsIn I t x := by
  simp only [IdsIn]
theorem IdsIn_table {k v : Ty} {x : (Ty.table k v).den T} :
    IdsIn I (.table k v) x ↔ ∀ e ∈ Ty.entries x, IdsIn I k e.1 ∧ IdsIn I v e.2 := by simp only [IdsIn]
theorem IdsIn_tuple {ts : List Ty} {x : (Ty.tuple ts).den T} : IdsIn I (.tuple ts) x ↔ IdsIns I ts x := by
  simp only [IdsIn, IdsIns]
theorem IdsIn_adt {n : TypeName} {args : List Ty} {x : (Ty.adt n args).den T} :
    IdsIn I (.adt n args) x ↔ IdsInAlts I _ (Adt.toAlts x) := by simp only [IdsIn, IdsInAlts, IdsIns]
theorem IdsIn_fn {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den T} :
    IdsIn I (.fn ps r) f ↔ ∀ xs, IdsIns I ps xs → IdsIn I r (f xs) := by simp only [IdsIn, IdsIns]
theorem IdsIn_dsl {k : Dsl} {a : List Ty} {x : (Ty.dsl k a).den T} : IdsIn I (.dsl k a) x ↔ k ≠ .fresh := by
  simp only [IdsIn]
theorem IdsIn_int {x : Ty.int.den T} : IdsIn I .int x := by simp only [IdsIn]
theorem IdsIn_str {x : Ty.str.den T} : IdsIn I .str x := by simp only [IdsIn]
theorem IdsIn_bool {x : Ty.bool.den T} : IdsIn I .bool x := by simp only [IdsIn]
theorem IdsIn_span {x : Ty.span.den T} : IdsIn I .span x := by simp only [IdsIn]
theorem IdsIn_point {u : TimeUnit} {x : (Ty.point u).den T} : IdsIn I (.point u) x := by simp only [IdsIn]
end IdsStep

theorem Var.ids : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → IdsIns I Γ ρ → IdsIn I t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.ids v _ h.2

theorem Dens.ids_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → IdsIns I a xs → IdsIns I b ys →
    IdsIns I (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.ids_append xs ys h.2 h'⟩

theorem Dens.ids_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → IdsIns I ts xs →
    IdsIn I (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.ids_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.ids_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    IdsIns I ts xs → IdsIn I t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.ids_field xs k _ h.2

theorem Alts.ids_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    IdsIns I (vs.get v).tys x → IdsInAlts I vs (Alts.inj v x)
  | _ :: _, ⟨0, _⟩, _, h => h
  | _ :: vs, ⟨k + 1, hk⟩, x, h => Alts.ids_inj (vs := vs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.ids_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → IdsInAlts I vs x →
    IdsIns I (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => h
  | _ :: vs, .inr y, h => Alts.ids_view (vs := vs) y h

theorem Alts.ids_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → IdsInAlts I vs x → IdsIns I (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact h
  | _ :: vs, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.ids_proj (vs := vs) y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

theorem Alts.ids_only {a : Alt Ty} {x : Ty.alts T [a]} (h : IdsInAlts I [a] x) : IdsIns I a.tys (Alts.only x) := by
  match x, h with
  | .inl _, h => exact h

theorem Alts.ids_cast {vs ws : List (Alt Ty)} (e : vs = ws) {x : Ty.alts T vs} (h : IdsInAlts I vs x) :
    IdsInAlts I ws (cast (congrArg (Ty.alts T) e) x) := by
  subst e; exact h

theorem IdsIn_ofAlts {n : TypeName} {args : List Ty} {x : Ty.alts T (TypeDecl.altsAt T n args)} (h : IdsInAlts I _ x) :
    IdsIn I (.adt n args) (Adt.ofAlts x) :=
  IdsIn_adt.2 (by rw [Adt.toAlts_ofAlts]; exact h)

mutual
theorem Pat.ids_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    IdsIn I t x → IdsIns I Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.ids_match ps x hm (IdsIn_tuple.1 h)
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.ids_match ps y hm (Alts.ids_proj (Adt.toAlts x) v hy (IdsIn_adt.1 h))
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.ids_append (b := [t]) δ (x, ()) (Pat.ids_match p x hδ h) ⟨h, trivial⟩
theorem Pats.ids_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → IdsIns I ts xs → IdsIns I Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.ids_append a b (Pat.ids_match p x ha h.1) (Pats.ids_match ps xs hb h.2)
end

theorem ids_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T)
    (hk : IdsIn I k key)
    (hv : IdsIn I v val) (ht : ∀ e ∈ Ty.entries t, IdsIn I k e.1 ∧ IdsIn I v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t), IdsIn I k e.1 ∧ IdsIn I v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

/-- Closes `IdsIn` of a value of a type that holds no id. -/
local macro "ids_scalar" : tactic => `(tactic| first
  | exact IdsIn_int | exact IdsIn_str | exact IdsIn_bool | exact IdsIn_span | exact IdsIn_point
  | exact IdsIn_dsl.2 (by simp))

theorem Prim.ids (hI : ∀ s, I (.named s)) (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok T args = true) :
    IdsIn I (p.ty.inst args) (p.den T pl args h) := by
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals refine IdsIn_fn.2 ?_
  all_goals first
    | (intro _ _; ids_scalar)
    | skip
  case fresh => rintro ⟨_, _, ⟨⟩⟩ ⟨h, -⟩; exact absurd rfl (IdsIn_dsl.1 h)
  case outsideId => rintro ⟨n, ⟨⟩⟩ -; exact IdsIn_id.2 (hI n)
  case bagFromList => rintro ⟨xs, ⟨⟩⟩ hx; exact IdsIn_bag.2 (IdsIn_list.1 hx.1)
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩
    refine IdsIn_bag.2 fun y hy => ?_
    cases hy with
    | head => exact hx
    | tail _ hy => exact IdsIn_bag.1 hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    exact IdsIn_bag.2 fun y hy => IdsIn_bag.1 hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩
    refine IdsIn_bag.2 fun y hy => ?_
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact IdsIn_fn.1 hf (x, ()) ⟨IdsIn_bag.1 hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    refine IdsIn_adt.2 ?_
    change IdsInAlts I _ (Adt.toAlts (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs)))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨IdsIn_bag.1 hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨IdsIn_adt.2 trivial, trivial⟩
  case tableNew => intro _ _; exact IdsIn_table.2 fun e he => by cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    refine IdsIn_table.2 ?_
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, IdsIn I _ e.1 ∧ IdsIn I _ e.2) (IdsIns I [_, _]) _ ?_ pairs _
      (fun a ha => IdsIn_tuple.1 (IdsIn_list.1 hp a ha)) (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact ids_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact IdsIn_table.2 (ids_insert k v t hk hv (IdsIn_table.1 ht))
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact IdsIn_table.2 fun e he => IdsIn_table.1 ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    refine IdsIn_adt.2 ?_
    simp only [Prim.den, Ty.eqV_eq]
    change IdsInAlts I _ (Adt.toAlts (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ())))
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(IdsIn_table.1 ht e he).2, trivial⟩
    | none => exact ⟨IdsIn_adt.2 trivial, trivial⟩
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine IdsIn_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (IdsIn_table.1 ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine IdsIn_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (IdsIn_table.1 ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩
    exact IdsIn_table.2 fun e he => IdsIn_table.1 ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩
    refine IdsIn_table.2 fun e he => ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have h1 := IdsIn_table.1 ht e' he'
    exact ⟨h1.1, IdsIn_fn.1 hf (e'.1, e'.2, ()) ⟨h1.1, h1.2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, IdsIn I (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact IdsIn_adt.2 ⟨hr, trivial⟩
      · exact IdsIn_fn.1 hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    simp only [Prim.den, Ty.eqV_eq]
    change IdsIn I _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact IdsIn_fn.1 hn (e.2, ()) ⟨(IdsIn_table.1 ht e he).2, trivial⟩
    | none => exact IdsIn_adt.2 ⟨hr, trivial⟩

theorem BinOp.ids {a b c : Ty} (op : BinOp T a b c) (x : c.den T) : IdsIn I c x := by
  cases op <;> simp only [IdsIn]

section
variable {G : List Ty} (D : Defs T G) (hI : ∀ s, I (.named s)) (hg : ∀ {t : Ty} (y : Var G t), IdsIn I t (D.get y))
include hI hg
set_option linter.unusedSectionVars false

mutual
theorem ExprAt.ids {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → (ρ : Ty.dens T Γ) → IdsIns I Γ ρ →
    IdsIn I t (e.eval D D.get ρ)
  | .int _, _, _ => IdsIn_int
  | .str _, _, _ => IdsIn_str
  | .bool _, _, _ => IdsIn_bool
  | .var v, ρ, hρ => Var.ids v ρ hρ
  | .global v, _, _ => hg v
  | .ctor v es _, ρ, hρ => IdsIn_ofAlts (Alts.ids_inj v _ (ExprsAt.ids es ρ hρ))
  | .field _ k _ e _, ρ, hρ => by
    have he := Alts.ids_view _ (IdsIn_adt.1 (ExprAt.ids e ρ hρ))
    simp only [ExprAt.eval]
    exact Dens.ids_field _ k _ he
  | .index e k _, ρ, hρ => Dens.ids_get _ k (IdsIn_tuple.1 (ExprAt.ids e ρ hρ))
  | .update hfs e p _, ρ, hρ =>
    IdsIn_ofAlts (Alts.ids_cast hfs.symm (Alts.ids_inj ⟨0, by simp⟩ _ (PatchAt.ids p ρ hρ _
      (Alts.ids_only (Alts.ids_cast hfs (IdsIn_adt.1 (ExprAt.ids e ρ hρ)))))))
  | .call f args, ρ, hρ => by
    show IdsIn I _ (ExprAt.eval D D.get f ρ (ExprsAt.eval D D.get args ρ))
    exact IdsIn_fn.1 (ExprAt.ids f ρ hρ) _ (ExprsAt.ids args ρ hρ)
  | .lam body, ρ, hρ => IdsIn_fn.2 fun xs hxs => ExprAt.ids body _ (Dens.ids_append xs ρ hxs hρ)
  | .let_ e body, ρ, hρ => ExprAt.ids body _ ⟨ExprAt.ids e ρ hρ, hρ⟩
  | .case e cs _ _, ρ, hρ => ClausesAt.ids cs ρ hρ _ (ExprAt.ids e ρ hρ) _
  | .list items _, ρ, hρ => IdsIn_list.2 (ItemsAt.ids items ρ hρ)
  | .tuple es _, ρ, hρ => IdsIn_tuple.2 (ExprsAt.ids es ρ hρ)
  | .bin op _ _ _, _, _ => BinOp.ids op _
  | .not _, _, _ => IdsIn_bool
  | .neg _, _, _ => IdsIn_int
  | .prim p args h pl, _, _ => Prim.ids hI p pl args h
  | .close .., _, _ => IdsIn_dsl.2 (by simp)
  | .closeRequest .., _, _ => IdsIn_dsl.2 (by simp)
theorem ExprsAt.ids {Γ ts : List Ty} : (es : Exprs T G Γ ts) → (ρ : Ty.dens T Γ) → IdsIns I Γ ρ →
    IdsIns I ts (ExprsAt.eval D D.get es ρ)
  | .nil, _, _ => trivial
  | .cons e es, ρ, hρ => ⟨ExprAt.ids e ρ hρ, ExprsAt.ids es ρ hρ⟩
theorem ItemsAt.ids {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → (ρ : Ty.dens T Γ) → IdsIns I Γ ρ →
    ∀ x ∈ ItemsAt.eval D D.get items ρ, IdsIn I t x
  | .nil, _, _, _, hx => by cases hx
  | .cons e es, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.ids e ρ hρ
    | tail _ hx => exact ItemsAt.ids es ρ hρ x hx
theorem PatchAt.ids {Γ ts : List Ty} : (p : Patch T G Γ ts) → (ρ : Ty.dens T Γ) → IdsIns I Γ ρ →
    (xs : Ty.dens T ts) → IdsIns I ts xs → IdsIns I ts (PatchAt.eval D D.get p ρ xs)
  | .nil, _, _, (), _ => trivial
  | .keep rest, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.ids rest ρ hρ xs hx.2⟩
  | .set e rest, ρ, hρ, (_, xs), hx => ⟨ExprAt.ids e ρ hρ, PatchAt.ids rest ρ hρ xs hx.2⟩
theorem ClausesAt.ids {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    (ρ : Ty.dens T Γ) → IdsIns I Γ ρ → (x : t.den T) → IdsIn I t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → IdsIn I r (ClausesAt.eval D D.get cs ρ x h)
  | .nil, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.ids body _ (Dens.ids_append δ ρ (Pat.ids_match p x hm hx) hρ)
    · exact ClausesAt.ids rest ρ hρ x hx _
  | .guarded p guard body rest, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.ids body _ (Dens.ids_append δ ρ (Pat.ids_match p x hm hx) hρ)
      · exact ClausesAt.ids rest ρ hρ x hx h
    · exact ClausesAt.ids rest ρ hρ x hx h
end

end

theorem Defs.ids (hI : ∀ s, I (.named s)) : {G : List Ty} → (D : Defs T G) → {t : Ty} → (y : Var G t) →
    IdsIn I t (D.get y)
  | _ :: _, .snoc defs _ body, _, .here => ExprAt.ids defs hI (fun y => Defs.ids hI defs y) body () trivial
  | _ :: _, .snoc defs _ _, _, .there v => Defs.ids hI defs v

theorem Closure.ids (hI : ∀ s, I (.named s)) {t : Ty} (f : Closure T t)
    (henv : IdsIns (T := T) I f.Γ (Ty.up _ f.source.hΓ f.env)) : IdsIn I t f.eval :=
  ExprAt.ids f.source.defs hI (fun y => Defs.ids hI f.source.defs y) f.source.body _ henv

end Tazuna.Ir
