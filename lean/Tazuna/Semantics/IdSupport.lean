import Tazuna.Semantics.Reach

namespace Tazuna.Ir

section
variable (I : IdV → Prop)

mutual
/-- Every id the value holds, or a function returns at arguments for which this holds, is one of `I`, and the value
holds no fresh source. Evaluation keeps it: no expression makes an id but `fresh`, which needs a source, and
`outside_id`, which makes a named one (`ExprAt.ids`). -/
def IdsIn : (t : Ty) → t.den → Prop
  | .id, x => I x
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, IdsIn t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, IdsIn t x
  | .table k w, x => ∀ e ∈ Ty.entries x, IdsIn k e.1 ∧ IdsIn w e.2
  | .tuple ts, x => IdsIns ts x
  | .adt _ _ vs, x => IdsInAlts vs x
  | .fn ps r, f => ∀ xs, IdsIns ps xs → IdsIn r (f xs)
  | .dsl .fresh _, _ => False
  | .dsl _ _, _ => True
def IdsIns : (ts : List Ty) → Ty.dens ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => IdsIn t x ∧ IdsIns ts xs
def IdsInAlts : (vs : List (Alt Ty)) → Ty.alts vs → Prop
  | [], e => nomatch e
  | ⟨_, fs⟩ :: _, .inl x => IdsInFields fs x
  | _ :: vs, .inr y => IdsInAlts vs y
def IdsInFields : (ts : List (Field Ty)) → Ty.fdens ts → Prop
  | [], _ => True
  | ⟨_, t⟩ :: ts, (x, xs) => IdsIn t x ∧ IdsInFields ts xs
end

theorem idsInFields_iff : (fs : List (Field Ty)) → (x : Ty.fdens fs) →
    (IdsInFields I fs x ↔ IdsIns I (fs.map Field.ty) (Fields.toDens x))
  | [], _ => Iff.rfl
  | ⟨_, _⟩ :: fs, (_, xs) => and_congr Iff.rfl (idsInFields_iff fs xs)

end

variable {I : IdV → Prop}

theorem Var.ids : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens Γ) → IdsIns I Γ ρ → IdsIn I t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.ids v _ h.2

theorem Dens.ids_append : {a b : List Ty} → (xs : Ty.dens a) → (ys : Ty.dens b) → IdsIns I a xs → IdsIns I b ys →
    IdsIns I (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.ids_append xs ys h.2 h'⟩

theorem Dens.ids_get : {ts : List Ty} → (xs : Ty.dens ts) → (k : Fin ts.length) → IdsIns I ts xs →
    IdsIn I (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.ids_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.ids_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens ts) → (k : Nat) → (hk : ts[k]? = some t) →
    IdsIns I ts xs → IdsIn I t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.ids_field xs k _ h.2

theorem Alts.ids_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens (vs.get v).tys) →
    IdsIns I (vs.get v).tys x → IdsInAlts I vs (Alts.inj v x)
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, x, h => by
    show IdsInFields I fs _
    rw [idsInFields_iff]; erw [Fields.toDens_ofDens]; exact h
  | _ :: _, ⟨k + 1, hk⟩, x, h => Alts.ids_inj (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.ids_view : {vs : List (Alt Ty)} → (x : Ty.alts vs) → IdsInAlts I vs x →
    IdsIns I (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => (idsInFields_iff _ _ _).1 h
  | _ :: _, .inr y, h => Alts.ids_view y h

theorem Alts.ids_proj : {vs : List (Alt Ty)} → (x : Ty.alts vs) → (v : Fin vs.length) → {y : Ty.dens (vs.get v).tys} →
    Alts.proj x v = some y → IdsInAlts I vs x → IdsIns I (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact (idsInFields_iff _ _ _).1 h
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.ids_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

mutual
theorem Pat.ids_match {t : Ty} {Δ : List Ty} : (p : Pat t Δ) → (x : t.den) → {δ : Ty.dens Δ} → p.match x = some δ →
    IdsIn I t x → IdsIns I Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.ids_match ps x hm h
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.ids_match ps y hm (Alts.ids_proj x v hy h)
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.ids_append (b := [t]) δ (x, ()) (Pat.ids_match p x hδ h) ⟨h, trivial⟩
theorem Pats.ids_match {ts : List Ty} {Δ : List Ty} : (ps : Pats ts Δ) → (xs : Ty.dens ts) → {δ : Ty.dens Δ} →
    Pats.match ps xs = some δ → IdsIns I ts xs → IdsIns I Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.ids_append a b (Pat.ids_match p x ha h.1) (Pats.ids_match ps xs hb h.2)
end

theorem ids_insert {k v : Ty} (key : k.den) (val : v.den) (t : (Ty.table k v).den) (hk : IdsIn I k key)
    (hv : IdsIn I v val) (ht : ∀ e ∈ Ty.entries t, IdsIn I k e.1 ∧ IdsIn I v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert key val t), IdsIn I k e.1 ∧ IdsIn I v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

/-- A primitive's value keeps `IdsIn`, given that `I` holds every named id: `outside_id` makes one, and `fresh` needs
a fresh source, which no value `IdsIn` holds. -/
theorem Prim.ids (hI : ∀ s, I (.named s)) (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok args = true) :
    IdsIn I (p.ty.inst args) (p.den pl args h) := by
  cases p
  all_goals simp only [Prim.ty, Prim.coreParams, Prim.literalName, Prim.sig, List.tail_cons, List.map, Ty.inst, Ty.insts, Ty.sendable]
  all_goals first
    | (intro _ _; simp [IdsIn]; done)
    | skip
  case fresh => rintro ⟨_, _, ⟨⟩⟩ ⟨h, -⟩; exact h.elim
  case outsideId => rintro ⟨n, ⟨⟩⟩ -; exact hI n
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
    change IdsInAlts I _ (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨trivial, trivial⟩
  case tableNew => intro _ _ e he; cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, IdsIn I _ e.1 ∧ IdsIn I _ e.2) (IdsIns I [_, _]) _ ?_ pairs _ hp
      (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact ids_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact ids_insert k v t hk hv ht
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    change IdsInAlts I _ (match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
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
    have key : ∀ c : Bool, IdsIn I (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact ⟨hr, trivial⟩
      · exact hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    change IdsIn I _ (match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact hn (e.2, ()) ⟨(ht e he).2, trivial⟩
    | none => exact ⟨hr, trivial⟩

theorem BinOp.ids {a b c : Ty} (op : BinOp a b c) (x : c.den) : IdsIn I c x := by
  cases op <;> trivial

section
variable {G : List Ty} (D : Defs G) (hI : ∀ s, I (.named s)) (hg : ∀ {t : Ty} (y : Var G t), IdsIn I t (y.get D.eval))
include hI hg
set_option linter.unusedSectionVars false

mutual
/-- An expression's value keeps `IdsIn` where its variables and the globals it names do. -/
theorem ExprAt.ids {Γ : List Ty} {t : Ty} : (e : Expr G Γ t) → (ρ : Ty.dens Γ) → IdsIns I Γ ρ →
    IdsIn I t (e.eval D D.eval ρ)
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ => trivial
  | .var v, ρ, hρ => Var.ids v ρ hρ
  | .global v, _, _ => hg v
  | .ctor v es _, ρ, hρ => Alts.ids_inj v _ (ExprsAt.ids es ρ hρ)
  | .field _ k _ e _, ρ, hρ => by
    have he := Alts.ids_view _ (ExprAt.ids e ρ hρ)
    simp only [ExprAt.eval]
    exact Dens.ids_field _ k _ he
  | .index e k _, ρ, hρ => Dens.ids_get _ k (ExprAt.ids e ρ hρ)
  | .update e p _, ρ, hρ => by
    have hx := ExprAt.ids e ρ hρ
    simp only [ExprAt.eval]
    refine Alts.ids_inj ⟨0, by simp⟩ _ (PatchAt.ids p ρ hρ _ ?_)
    revert hx
    generalize ExprAt.eval D D.eval e ρ = x
    match x with
    | .inl y => exact fun h => (idsInFields_iff _ _ _).1 h
  | .call f args, ρ, hρ => by
    show IdsIn I _ (ExprAt.eval D D.eval f ρ (ExprsAt.eval D D.eval args ρ))
    exact ExprAt.ids f ρ hρ _ (ExprsAt.ids args ρ hρ)
  | .lam body, ρ, hρ => fun xs hxs => ExprAt.ids body _ (Dens.ids_append xs ρ hxs hρ)
  | .let_ e body, ρ, hρ => ExprAt.ids body _ ⟨ExprAt.ids e ρ hρ, hρ⟩
  | .case e cs _ _, ρ, hρ => ClausesAt.ids cs ρ hρ _ (ExprAt.ids e ρ hρ) _
  | .list items _, ρ, hρ => ItemsAt.ids items ρ hρ
  | .tuple es _, ρ, hρ => ExprsAt.ids es ρ hρ
  | .bin op _ _ _, _, _ => BinOp.ids op _
  | .not _, _, _ | .neg _, _, _ => trivial
  | .prim p args h pl, _, _ => Prim.ids hI p pl args h
  | .close .., _, _ => by simp [IdsIn]
  | .closeEffect .., _, _ => by simp [IdsIn]
theorem ExprsAt.ids {Γ ts : List Ty} : (es : Exprs G Γ ts) → (ρ : Ty.dens Γ) → IdsIns I Γ ρ →
    IdsIns I ts (ExprsAt.eval D D.eval es ρ)
  | .nil, _, _ => trivial
  | .cons e es, ρ, hρ => ⟨ExprAt.ids e ρ hρ, ExprsAt.ids es ρ hρ⟩
theorem ItemsAt.ids {Γ : List Ty} {t : Ty} : (items : Items G Γ t) → (ρ : Ty.dens Γ) → IdsIns I Γ ρ →
    ∀ x ∈ ItemsAt.eval D D.eval items ρ, IdsIn I t x
  | .nil, _, _, _, hx => by cases hx
  | .cons e es, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.ids e ρ hρ
    | tail _ hx => exact ItemsAt.ids es ρ hρ x hx
theorem PatchAt.ids {Γ ts : List Ty} : (p : Patch G Γ ts) → (ρ : Ty.dens Γ) → IdsIns I Γ ρ →
    (xs : Ty.dens ts) → IdsIns I ts xs → IdsIns I ts (PatchAt.eval D D.eval p ρ xs)
  | .nil, _, _, (), _ => trivial
  | .keep rest, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.ids rest ρ hρ xs hx.2⟩
  | .set e rest, ρ, hρ, (_, xs), hx => ⟨ExprAt.ids e ρ hρ, PatchAt.ids rest ρ hρ xs hx.2⟩
theorem ClausesAt.ids {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses G Γ t r sh ne) →
    (ρ : Ty.dens Γ) → IdsIns I Γ ρ → (x : t.den) → IdsIn I t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → IdsIn I r (ClausesAt.eval D D.eval cs ρ x h)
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

/-- A global's value keeps `IdsIn`: it closes over nothing. -/
theorem Defs.ids (hI : ∀ s, I (.named s)) : {G : List Ty} → (D : Defs G) → {t : Ty} → (y : Var G t) →
    IdsIn I t (y.get D.eval)
  | _ :: _, .snoc defs _ body, _, .here => ExprAt.ids defs hI (fun y => Defs.ids hI defs y) body () trivial
  | _ :: _, .snoc defs _ _, _, .there v => Defs.ids hI defs v

/-- A closure's value keeps `IdsIn` where what it captured does. -/
theorem Closure.ids (hI : ∀ s, I (.named s)) {t : Ty} (f : Closure t)
    (henv : IdsIns I f.Γ (Ty.up _ f.source.hΓ f.env)) : IdsIn I t f.eval :=
  ExprAt.ids f.source.defs hI (fun y => Defs.ids hI f.source.defs y) f.source.body _ henv

end Tazuna.Ir
