import Tazuna.Smt.EncodeExact
import Tazuna.Smt.State

/-! A request's admission, which commands and queries share before they differ: whether the origin is listed and the
`accepts` rules' terms (`encodeAdmit`, `admit_rel`, `admit_exact`), the contexts their functions read (`encodeContext`,
`encodeQueryContext`), and the rules' terms every step kind reads (`ruleTerms`, `brokenIn`). -/

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

/-- A subterm of `a` with the value of field `j` of constructor `k` of datatype `d` of `a` in every model: an argument
of a constructor term, reached through shared terms and selectors on constructor terms. -/
def Term.field (d k j : Nat) : (a : Term) → Option {x : Term // sizeOf x < sizeOf a}
  | .ctor d' k' args =>
    if d' = d ∧ k' = k then
      match hx : args[j]? with
      | some x => some ⟨x, by
          have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hx)
          simp only [Term.ctor.sizeOf_spec]; omega⟩
      | none => none
    else none
  | .shared _ _ b => (Term.field d k j b).map fun x => ⟨x.1, by have := x.2; simp only [Term.shared.sizeOf_spec]; omega⟩
  | .sel d2 k2 j2 b => match Term.field d2 k2 j2 b with
    | some y => (Term.field d k j y.1).map fun x => ⟨x.1, by
        have := x.2; have := y.2; simp only [Term.sel.sizeOf_spec]; omega⟩
    | none => none
  | _ => none
termination_by a => sizeOf a
decreasing_by all_goals first | (simp only [Term.shared.sizeOf_spec]; omega) | (have := y.2; simp only [Term.sel.sizeOf_spec]; omega) | (simp only [Term.sel.sizeOf_spec]; omega)

/-- The value a term has in every model: literals, constructors of such terms, a selector on a constructor term (its
argument, whatever the others are), branches and connectives one argument decides. -/
def Term.const? : Term → Option Val
  | .int n => some (.int n)
  | .str s => some (.str s)
  | .bool b => some (.bool b)
  | .not a => a.const?.map fun w => .bool !w.toBool
  | .and a b => match a.const?, b.const? with
    | some x, some y => some (.bool (x.toBool && y.toBool))
    | some x, none => if x.toBool then none else some (.bool false)
    | none, some y => if y.toBool then none else some (.bool false)
    | none, none => none
  | .or a b => match a.const?, b.const? with
    | some x, some y => some (.bool (x.toBool || y.toBool))
    | some x, none => if x.toBool then some (.bool true) else none
    | none, some y => if y.toBool then some (.bool true) else none
    | none, none => none
  | .ite c a b => c.const?.bind fun w => if w.toBool then a.const? else b.const?
  | .ctor d k args => (args.mapM Term.const?).map (.ctor d k)
  | .sel d k j a => match Term.field d k j a with
    | some x => x.1.const?
    | none => none
  | .shared _ _ a => a.const?
  | _ => none
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [Term.not.sizeOf_spec, Term.and.sizeOf_spec, Term.or.sizeOf_spec, Term.ite.sizeOf_spec, Term.ctor.sizeOf_spec, Term.sel.sizeOf_spec, Term.shared.sizeOf_spec]
    try have := x.2
    try have := List.sizeOf_lt_of_mem ‹_ ∈ _›
    omega

theorem Term.denotes_getElem (M : Model) : (ts : List Term) → {j : Nat} → {x : Term} → ts[j]? = some x →
    (Term.denotes M ts)[j]? = some (x.denote M)
  | [], _, _, h => by simp at h
  | t :: ts, 0, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | _ :: ts, j + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [Term.denotes] using Term.denotes_getElem M ts h

theorem Term.field_denote (M : Model) (d k j : Nat) : (a : Term) → {x : {x : Term // sizeOf x < sizeOf a}} →
    Term.field d k j a = some x → (Term.sel d k j a).denote M = x.1.denote M
  | .ctor d' k' args, x, h => by
    simp only [Term.field] at h
    split at h
    · rename_i hdk
      obtain ⟨rfl, rfl⟩ := hdk
      split at h
      · rename_i y hy
        cases h
        simp [Term.denote, Term.denotes_getElem M args hy]
      · cases h
    · cases h
  | .shared _ hh b, x, h => by
    simp only [Term.field] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [Term.denote] using Term.field_denote M d k j b hy
  | .sel d2 k2 j2 b, x, h => by
    simp only [Term.field] at h
    split at h
    · rename_i y hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      have e1 := Term.field_denote M d2 k2 j2 b hy
      have e2 := Term.field_denote M d k j y.1 hz
      simp only [Term.denote] at e1 e2 ⊢
      rw [e1, e2]
    · cases h
  | .var _, _, h | .int _, _, h | .str _, _, h | .bool _, _, h | .not _, _, h | .and _ _, _, h | .or _ _, _, h
  | .ite _ _ _, _, h | .eq _ _, _, h | .lt _ _, _, h | .le _ _, _, h | .add _ _, _, h | .sub _ _, _, h
  | .mul _ _, _, h | .div _ _, _, h | .mod _ _, _, h | .len _, _, h | .cat _ _, _, h | .slt _ _, _, h
  | .is _ _ _, _, h | .app _ _, _, h => by simp [Term.field] at h
termination_by a => sizeOf a
decreasing_by
  all_goals
    try simp only [Term.shared.sizeOf_spec, Term.sel.sizeOf_spec]
    try have := y.2
    omega

theorem Term.const?_denote (M : Model) (t : Term) {w : Val} (h : t.const? = some w) : t.denote M = w := by
    match t with
    | .int _ | .str _ | .bool _ => simp only [Term.const?, Option.some.injEq] at h; subst h; rfl
    | .not a =>
      simp only [Term.const?] at h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [Term.denote, Term.const?_denote M a hx]
    | .and a b =>
      simp only [Term.const?] at h
      split at h
      · rename_i x y hx hy
        cases h; simp [Term.denote, Term.const?_denote M a hx, Term.const?_denote M b hy]
      · rename_i x hx _
        split at h
        · cases h
        · cases h; simp_all [Term.denote, Term.const?_denote M a hx]
      · rename_i y _ hy
        split at h
        · cases h
        · cases h; simp_all [Term.denote, Term.const?_denote M b hy]
      · cases h
    | .or a b =>
      simp only [Term.const?] at h
      split at h
      · rename_i x y hx hy
        cases h; simp [Term.denote, Term.const?_denote M a hx, Term.const?_denote M b hy]
      · rename_i x hx _
        split at h
        · cases h; simp_all [Term.denote, Term.const?_denote M a hx]
        · cases h
      · rename_i y _ hy
        split at h
        · cases h; simp_all [Term.denote, Term.const?_denote M b hy]
        · cases h
      · cases h
    | .ite c a b =>
      simp only [Term.const?] at h
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Term.denote, Term.const?_denote M c hx]
      split at h
      · simp_all [Term.const?_denote M a h]
      · simp_all [Term.const?_denote M b h]
    | .ctor d k args =>
      simp only [Term.const?] at h
      obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 h
      clear h
      have ih : ∀ a ∈ args, ∀ {w : Val}, a.const? = some w → a.denote M = w := fun a _ _ h => Term.const?_denote M a h
      have : Term.denotes M args = ws := by
        induction args generalizing ws with
        | nil => simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hws; subst hws; rfl
        | cons a as iha =>
          simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at hws
          obtain ⟨y, hy, hws⟩ := Option.bind_eq_some_iff.1 hws
          obtain ⟨ys, hys, hws⟩ := Option.bind_eq_some_iff.1 hws
          cases hws
          simp [Term.denotes, ih a (by simp) hy, iha _ hys fun b hb => ih b (.tail _ hb)]
      simp [Term.denote, this]
    | .sel d k j a =>
      simp only [Term.const?] at h
      split at h
      · rename_i x hx
        rw [Term.field_denote M d k j a hx, Term.const?_denote M x.1 h]
      · cases h
    | .shared _ _ a => simp only [Term.const?] at h; simp [Term.denote, Term.const?_denote M a h]
    | .var _ | .eq _ _ | .lt _ _ | .le _ _ | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .mod _ _ | .len _ | .cat _ _
    | .slt _ _ | .is _ _ _ | .app _ _ => simp [Term.const?] at h
termination_by sizeOf t
decreasing_by
  all_goals
    try simp only [Term.not.sizeOf_spec, Term.and.sizeOf_spec, Term.or.sizeOf_spec, Term.ite.sizeOf_spec, Term.ctor.sizeOf_spec, Term.sel.sizeOf_spec, Term.shared.sizeOf_spec]
    try have := x.2
    try have := List.sizeOf_lt_of_mem ‹_ ∈ _›
    omega

/-! Reading constants with sharing. `Term.const?` follows the tree, so a term whose shared parts nest costs time
exponential in the nesting, as `Term.denote` does. `TTerm.constC` reads each shared term of a typed term once, kept by
the stored hash and confirmed by `TTerm.same`, as `TTerm.evalC` does; `constC_ok` proves it is `Term.const?` of the
erasure, and `const?_eq_constFast` makes compiled code use it. -/

namespace TTerm

/-- `Term.field` read off the typed term (`field_raw`). -/
def field (d k j : Nat) {s : SmtSort} : (a : TTerm s) → Option {x : Σ s', TTerm s' // sizeOf x.2 < sizeOf a}
  | .ctor d' k' args =>
    if d' = d ∧ k' = k then
      match hx : args[j]? with
      | some x => some ⟨x, by
          have h1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hx)
          have h2 : sizeOf x.2 < sizeOf x := by obtain ⟨_, _⟩ := x; simp only [Sigma.mk.sizeOf_spec]; omega
          simp only [TTerm.ctor.sizeOf_spec]; omega⟩
      | none => none
    else none
  | .shared _ b => (field d k j b).map fun x => ⟨x.1, by have := x.2; simp only [TTerm.shared.sizeOf_spec]; omega⟩
  | .sel d2 k2 j2 b => match field d2 k2 j2 b with
    | some y => (field d k j y.1.2).map fun x => ⟨x.1, by
        have := x.2; have := y.2; simp only [TTerm.sel.sizeOf_spec]; omega⟩
    | none => none
  | _ => none
termination_by a => sizeOf a
decreasing_by all_goals first | (simp only [TTerm.shared.sizeOf_spec]; omega) | (have := y.2; simp only [TTerm.sel.sizeOf_spec]; omega) | (simp only [TTerm.sel.sizeOf_spec]; omega)

theorem field_raw (d k j : Nat) {s : SmtSort} : (a : TTerm s) →
    (a.field d k j).map (·.1.2.raw) = (a.raw.field d k j).map (·.1)
  | .ctor d' k' args => by
    have e : (TTerm.raws args)[j]? = args[j]?.map (·.2.raw) := by rw [TTerm.raws_eq, List.getElem?_map]
    simp only [field, TTerm.raw, Term.field]
    split
    · split <;> split
      next x1 h1 x2 h2 => rw [e, h1] at h2; cases h2; rfl
      next x1 h1 h2 => rw [e, h1] at h2; cases h2
      next h1 x2 h2 => rw [e, h1] at h2; cases h2
      next => rfl
    · rfl
  | .shared _ b => by
    simp only [field, TTerm.raw, Term.field, Option.map_map]
    exact field_raw d k j b
  | .sel d2 k2 j2 b => by
    have ih := field_raw d2 k2 j2 b
    simp only [field, TTerm.raw, Term.field]
    cases hb : field d2 k2 j2 b with
    | none =>
      cases hr : b.raw.field d2 k2 j2 with
      | none => rfl
      | some z => rw [hb, hr] at ih; cases ih
    | some y =>
      cases hr : b.raw.field d2 k2 j2 with
      | none => rw [hb, hr] at ih; cases ih
      | some z =>
        rw [hb, hr] at ih
        obtain ⟨z1, hz1⟩ := z
        simp only [Option.map_some, Option.some.injEq] at ih
        subst ih
        simpa only [Option.map_map, Function.comp_def] using field_raw d k j y.1.2
  | .var _ | .int _ | .str _ | .bool _ | .not _ | .and _ _ | .or _ _ | .ite _ _ _ | .eq _ _ | .lt _ _ | .le _ _
  | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .mod _ _ | .len _ | .cat _ _ | .slt _ _ | .is _ _ _ | .app _ _ => by
    simp [field, Term.field]
termination_by a => sizeOf a
decreasing_by
  all_goals
    try simp only [TTerm.shared.sizeOf_spec, TTerm.sel.sizeOf_spec]
    try have := y.2
    omega

/-- The value of the term's erasure in every model (`Term.const?`). -/
@[reducible] noncomputable def const? {s : SmtSort} (t : TTerm s) : Option Val := t.raw.const?

end TTerm

/-- `Term.const?` of shared terms already read. -/
abbrev ConstCache := SharedMap (Option Val)

/-- Every entry of the cache is its term's `Term.const?`. -/
abbrev ConstCache.Ok (c : ConstCache) : Prop := SharedMap.Ok (fun t v => v = t.const?) c

namespace TTerm

mutual
/-- `Term.const?` of the erasure, with each shared term read once. -/
def constC {s : SmtSort} : TTerm s → ConstCache → Option Val × ConstCache
  | .shared h a, c => match c.find? h a with
    | some v => (v, c)
    | none => let r := a.constC c; (r.1, r.2.add h a r.1)
  | .int n, c => (some (.int n), c)
  | .str s, c => (some (.str s), c)
  | .bool b, c => (some (.bool b), c)
  | .not a, c => let r := a.constC c; (r.1.map fun w => .bool !w.toBool, r.2)
  | .and a b, c => let r := a.constC c; let s := b.constC r.2
    (match r.1, s.1 with
      | some x, some y => some (.bool (x.toBool && y.toBool))
      | some x, none => if x.toBool then none else some (.bool false)
      | none, some y => if y.toBool then none else some (.bool false)
      | none, none => none, s.2)
  | .or a b, c => let r := a.constC c; let s := b.constC r.2
    (match r.1, s.1 with
      | some x, some y => some (.bool (x.toBool || y.toBool))
      | some x, none => if x.toBool then some (.bool true) else none
      | none, some y => if y.toBool then some (.bool true) else none
      | none, none => none, s.2)
  | .ite b x y, c => let r := b.constC c
    match r.1 with
    | some w => if w.toBool then x.constC r.2 else y.constC r.2
    | none => (none, r.2)
  | .ctor d k args, c => let r := constsC args c; (r.1.map (.ctor d k), r.2)
  | .sel d k j a, c => match a.field d k j with
    | some x => x.1.2.constC c
    | none => (none, c)
  | .var _, c | .eq _ _, c | .lt _ _, c | .le _ _, c | .add _ _, c | .sub _ _, c | .mul _ _, c | .div _ _, c
  | .mod _ _, c | .len _, c | .cat _ _, c | .slt _ _, c | .is _ _ _, c | .app _ _, c => (none, c)
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [TTerm.not.sizeOf_spec, TTerm.and.sizeOf_spec, TTerm.or.sizeOf_spec, TTerm.ite.sizeOf_spec, TTerm.ctor.sizeOf_spec, TTerm.sel.sizeOf_spec, TTerm.shared.sizeOf_spec]
    try have := x.2
    omega
/-- `List.mapM Term.const?` of the erasures, with each shared term read once. -/
def constsC : List (Σ s, TTerm s) → ConstCache → Option (List Val) × ConstCache
  | [], c => (some [], c)
  | ⟨_, t⟩ :: ts, c => let r := t.constC c
    match r.1 with
    | some w => let s := constsC ts r.2; (s.1.map (w :: ·), s.2)
    | none => (none, r.2)
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
end

mutual
theorem constC_ok {s : SmtSort} : (t : TTerm s) → (c : ConstCache) → c.Ok →
    (t.constC c).1 = t.raw.const? ∧ (t.constC c).2.Ok
  | .shared h a, c, hc => by
    have ih := constC_ok a c hc
    unfold TTerm.constC
    split
    · rename_i v hf
      exact ⟨(SharedMap.find?_ok hc hf).trans (by simp [TTerm.raw, Term.const?]), hc⟩
    · refine ⟨by simp [TTerm.raw, Term.const?, ih.1], ?_⟩
      exact SharedMap.add_ok ih.2 h ih.1
  | .int _, c, hc | .str _, c, hc | .bool _, c, hc => by simp [TTerm.constC, TTerm.raw, Term.const?, hc]
  | .not a, c, hc => by
    have ih := constC_ok a c hc
    simp only [TTerm.constC, TTerm.raw, Term.const?, ih.1]
    exact ⟨trivial, ih.2⟩
  | .and a b, c, hc | .or a b, c, hc => by
    have ha := constC_ok a c hc
    have hb := constC_ok b _ ha.2
    simp only [TTerm.constC, TTerm.raw, Term.const?, ha.1, hb.1]
    exact ⟨trivial, hb.2⟩
  | .ite b x y, c, hc => by
    have hb := constC_ok b c hc
    simp only [TTerm.constC, TTerm.raw, Term.const?, hb.1]
    cases b.raw.const? with
    | none => exact ⟨rfl, hb.2⟩
    | some w =>
      simp only [Option.bind_some]
      split
      · exact constC_ok x _ hb.2
      · exact constC_ok y _ hb.2
  | .ctor d k args, c, hc => by
    have h := constsC_ok args c hc
    simp only [TTerm.constC, TTerm.raw, Term.const?, h.1]
    exact ⟨trivial, h.2⟩
  | .sel d k j a, c, hc => by
    have hf := field_raw d k j a
    simp only [TTerm.constC, TTerm.raw, Term.const?]
    cases hx : a.field d k j with
    | none =>
      cases hy : a.raw.field d k j with
      | none => exact ⟨rfl, hc⟩
      | some y => rw [hx, hy] at hf; cases hf
    | some x =>
      cases hy : a.raw.field d k j with
      | none => rw [hx, hy] at hf; cases hf
      | some y =>
        rw [hx, hy] at hf
        simp only [Option.map_some, Option.some.injEq] at hf
        show (x.1.2.constC c).1 = y.1.const? ∧ (x.1.2.constC c).2.Ok
        rw [← hf]
        exact constC_ok x.1.2 c hc
  | .var _, c, hc | .eq _ _, c, hc | .lt _ _, c, hc | .le _ _, c, hc | .add _ _, c, hc | .sub _ _, c, hc
  | .mul _ _, c, hc | .div _ _, c, hc | .mod _ _, c, hc | .len _, c, hc | .cat _ _, c, hc | .slt _ _, c, hc
  | .is _ _ _, c, hc | .app _ _, c, hc => by simp [TTerm.constC, TTerm.raw, Term.const?, hc]
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [TTerm.not.sizeOf_spec, TTerm.and.sizeOf_spec, TTerm.or.sizeOf_spec, TTerm.ite.sizeOf_spec, TTerm.ctor.sizeOf_spec, TTerm.sel.sizeOf_spec, TTerm.shared.sizeOf_spec]
    try have := x.2
    omega
theorem constsC_ok : (ts : List (Σ s, TTerm s)) → (c : ConstCache) → c.Ok →
    (constsC ts c).1 = (TTerm.raws ts).mapM Term.const? ∧ (constsC ts c).2.Ok
  | [], c, hc => by simp [constsC, TTerm.raws, hc]
  | ⟨_, t⟩ :: ts, c, hc => by
    have ht := constC_ok t c hc
    simp only [constsC, TTerm.raws, List.mapM_cons, ht.1]
    cases t.raw.const? with
    | none => exact ⟨rfl, ht.2⟩
    | some w =>
      have hs := constsC_ok ts _ ht.2
      simp only [hs.1]
      refine ⟨?_, hs.2⟩
      cases (TTerm.raws ts).mapM Term.const? <;> rfl
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
end

/-- `Term.const?` of the erasure, each shared term in it read once. -/
def constFast {s : SmtSort} (t : TTerm s) : Option Val := (t.constC {}).1

/-- Compiled code reads constants with sharing (`csimp`, as `TTerm.denote_eq_denoteFast`). The theorems are about
`TTerm.const?`, which this makes the code compute. -/
@[csimp] theorem const?_eq_constFast : @TTerm.const? = @TTerm.constFast := by
  funext s t
  exact (constC_ok t {} SharedMap.ok_empty).1.symm

end TTerm

/-- A collection type the layout lists with its items: its datatype index, slot count and slots' datatype, with the
lookup that found them. -/
structure FoundColl (L : Layout) (t : Ty) (items : List Ty) where
  d : Nat
  n : Nat
  dt : Nat
  h : collD L t items = .ok (d, n, dt)

/-- The collection type's lookup in the layout. -/
def FoundColl.of (L : Layout) (t : Ty) (items : List Ty) : Except EncodeGap (FoundColl L t items) :=
  match h : collD L t items with
  | .ok (d, n, dt) => .ok ⟨d, n, dt, h⟩
  | .error r => .error r

/-- The value a type's free slots hold in the layout, with the lookup that found it. -/
structure FoundDefault (L : Layout) (t : Ty) where
  term : TTerm (L.sort t)
  h : defaultS L t = some term

/-- The type's default in the layout, a gap when the layout lacks it. -/
def FoundDefault.of (L : Layout) (t : Ty) : Except EncodeGap (FoundDefault L t) :=
  match h : defaultS L t with
  | some x => .ok ⟨x, h⟩
  | none => .error (lacks t)

/-- The lookup of a type the layout lists. -/
def Found.ofSome {L : Layout} {t : Ty} (h : (L.find? t).isSome = true) : Found L t :=
  match e : L.find? t, h with
  | some (d, n), _ => ⟨d, n, e⟩
  | none, h => absurd h (by simp)

/-- The lookup of each item's type, a gap at the first item whose type the layout lacks. -/
def Found.all (L : Layout) {α : Type} (t : α → Ty) (xs : List α) : Except EncodeGap (∀ x ∈ xs, Found L (t x)) :=
  match h : xs.find? fun x => (L.find? (t x)).isNone with
  | some x => .error (lacks (t x))
  | none => .ok fun x hx => Found.ofSome (Option.isSome_iff_ne_none.2 (by simpa using List.find?_eq_none.1 h x hx))

theorem Found.all_of {L : Layout} {α : Type} {t : α → Ty} {xs : List α}
    (h : ∀ x ∈ xs, (L.find? (t x)).isSome = true) : ∃ f, Found.all L t xs = .ok f := by
  unfold Found.all
  split
  · rename_i x hx
    have hs := h x (List.mem_of_find?_eq_some hx)
    have := List.find?_some hx
    simp_all
  · exact ⟨_, rfl⟩

theorem FoundColl.of_eq {L : Layout} {t : Ty} {items : List Ty} {d n dt : Nat} (h : collD L t items = .ok (d, n, dt)) :
    FoundColl.of L t items = .ok ⟨d, n, dt, h⟩ := by
  unfold FoundColl.of
  split
  · rename_i h'
    cases h.symm.trans h'
    rfl
  · simp_all

theorem FoundDefault.of_eq {L : Layout} {t : Ty} {x : TTerm (L.sort t)} (h : defaultT L t = some x) :
    FoundDefault.of L t = .ok ⟨x, by simp [defaultS, h]⟩ := by
  unfold FoundDefault.of
  split
  · rename_i h'
    simp only [defaultS, h, Option.some.injEq] at h'
    subst h'
    rfl
  · simp_all [defaultS]

section
variable (L : Layout)

/-- The constants of the callers a definition lists. -/
def callerTerms {c : Ty} (hc : c.isData = true) (callers : List c.den0) : Option (List (TTerm (L.sort c))) :=
  callers.mapM fun x => embedT L c (Ty.up c hc x)

/-- Where the layout holds the rules' list and its `(name, holds)` items. -/
structure RulesD where
  list : FoundColl L Ty.rules [.tuple [.str, Ty.bool]]
  item : Found L (.tuple [.str, Ty.bool])

/-- The rules' list in the layout. -/
def RulesD.of : Except EncodeGap (RulesD L) := do
  pure ⟨← FoundColl.of L Ty.rules [.tuple [.str, Ty.bool]], ← Found.of L (.tuple [.str, Ty.bool])⟩

/-- The terms of the rules' names and of whether each holds, one per slot of the rules' list: a free slot's rule
holds, so it is never broken. -/
def slotRules (R : RulesD L) (rs : TTerm (L.sort Ty.rules)) : List (TTerm .str × TTerm .bool) :=
  (slotsOf (L.dtOf Ty.rules) R.list.dt R.list.n [.dt R.item.d] rs).map fun sl =>
    (.sel R.item.d 0 0 sl.2.1, .or (.not sl.1) (TTerm.sel (s := .bool) R.item.d 0 1 sl.2.1))

/-- The rules' literal names with their holds terms: a rule whose holds term is true in every model is never broken,
so it is left out; any other rule's name term has a string in every model, the literal check lets a rule be named by,
and a name term without one is a gap, as a handle's name is (`dynamicName`). -/
def litRules : List (TTerm .str × TTerm .bool) → Except EncodeGap (List (String × TTerm .bool))
  | [] => .ok []
  | (n, b) :: rs => do
    let rest ← litRules rs
    if b.const?.map Val.toBool = some true then pure rest
    else match n.const? with
      | some (.str s) => pure ((s, b) :: rest)
      | _ => throw (.unencodable .dynamicName)

/-- Each rule's literal name and whether it holds, one per rule of the list that may be broken. -/
def ruleTerms (R : RulesD L) (rs : TTerm (L.sort Ty.rules)) : Except EncodeGap (List (String × TTerm .bool)) :=
  litRules (slotRules L R rs)

/-- The terms of a request's admission, which commands and queries share: whether the origin is listed and the
`accepts` rules. -/
structure AdmitOut where
  callerOk : TTerm .bool
  rules : List (String × TTerm .bool)

/-- Whether the request is admitted: its origin is listed and every `accepts` rule holds. -/
abbrev AdmitOut.admitted (a : AdmitOut) : TTerm .bool := andT a.callerOk (allT (a.rules.map (·.2)))

/-- A step's condition behind its admission: the admission's own condition `c` where the origin is listed, and `rest`
only where the rules hold too. -/
abbrev AdmitOut.gate (a : AdmitOut) (c rest : TTerm .bool) : TTerm .bool :=
  .ite a.callerOk (andT c (.ite (allT (a.rules.map (·.2))) rest tt)) tt

/-- A request's admission terms and `accepts`' condition, from its code, the constants of the listed callers, and the
terms of the caller and the input. -/
def encodeAdmit {i c : Ty} (R : RulesD L) (hi : i.termCoded = true) (hc : c.termCoded = true)
    (accepts : Code L (Ty.fn [i] Ty.rules)) (callers : List (TTerm (L.sort c))) (caller : TTerm (L.sort c)) (input : TTerm (L.sort i)) :
    Except EncodeGap (AdmitOut × TTerm .bool) := do
  let cc := Code.ofSorted c caller hc
  let eqs ← callers.mapM fun k => eqCode L c cc (Code.ofSorted c k hc)
  let ic := Code.ofSorted i input hi
  let (rs, c1) ← accepts (ic, ())
  let rules ← ruleTerms L R rs
  pure (⟨anyT eqs, rules⟩, c1)

/-- The term of the origin `Outside(caller)`, from the caller's term. -/
def outsideT {c : Ty} (O : Found L (Ty.origin c)) (caller : TTerm (L.sort c)) : TTerm (L.sort (Ty.origin c)) :=
  O.term (.ctor O.d 0 [⟨_, caller⟩])

/-- The term of the origin `Own`. -/
def ownOriginT {c : Ty} (O : Found L (Ty.origin c)) : TTerm (L.sort (Ty.origin c)) := O.term (.ctor O.d 1 [])

/-- The context a command's functions read, from the terms of the records, the input, the caller, the time and the
fresh counter. -/
def encodeContext {r i c : Ty} (C : Found L (Ty.commandContext r c i)) (records : TTerm (L.sort r)) (now : TTerm .int) (fresh : TTerm .int) (caller : TTerm (L.sort (Ty.origin c))) (input : TTerm (L.sort i)) :
    Code L (Ty.commandContext r c i) :=
  Code.ofSorted (Ty.commandContext r c i) (C.term (TTerm.share (.ctor C.d 0 [⟨_, records⟩, ⟨_, caller⟩, ⟨_, input⟩, ⟨_, now⟩, ⟨_, fresh⟩])))

/-- The context a query's `resolve` reads: a command's without the fresh counter, since a query makes no ids. -/
def encodeQueryContext {r i c : Ty} (C : Found L (Ty.queryContext r c i)) (records : TTerm (L.sort r)) (now : TTerm .int) (caller : TTerm (L.sort (Ty.origin c))) (input : TTerm (L.sort i)) :
    Code L (Ty.queryContext r c i) :=
  Code.ofSorted (Ty.queryContext r c i) (C.term (TTerm.share (.ctor C.d 0 [⟨_, records⟩, ⟨_, caller⟩, ⟨_, input⟩, ⟨_, now⟩])))

end

/-- The names of the rules that do not hold in the model, as their name terms give them. -/
def termsBroken (M : Model) (rules : List (TTerm .str × TTerm .bool)) : List String :=
  rules.filterMap fun (n, b) => if (b.denote M).toBool then none else some (n.denote M).toStr

/-- The names of the rules that do not hold in the model. -/
def brokenIn (M : Model) (rules : List (String × TTerm .bool)) : List String :=
  rules.filterMap fun (n, b) => if (b.denote M).toBool then none else some n

/-- What the admission terms say in the model: Invalid with the reasons, or none where the request is admitted. -/
def AdmitOut.invalid (M : Model) (o : AdmitOut) : Option Inadmissible :=
  if (o.callerOk.denote M).toBool then
    match brokenIn M o.rules with
    | [] => none
    | n :: ns => some (.rules (n :: ns))
  else some .callers

/-- Leaving out the rules that always hold and reading the names' literals keeps the broken names. -/
theorem litRules_broken (M : Model) : (raw : List (TTerm .str × TTerm .bool)) → {rules : List (String × TTerm .bool)} →
    litRules raw = .ok rules → brokenIn M rules = termsBroken M raw
  | [], _, h => by cases h; rfl
  | (n, b) :: rs, rules, h => by
    obtain ⟨rest, hr, h⟩ := bind_ok.1 h
    have ih := litRules_broken M rs hr
    split at h
    · rename_i ht
      cases pure_ok.1 h
      obtain ⟨w, hw, hwt⟩ := Option.map_eq_some_iff.1 ht
      simp only [termsBroken, TTerm.denote, List.filterMap_cons, Term.const?_denote M _ hw, hwt, ite_true] at ih ⊢
      exact ih
    · split at h
      · rename_i s hs
        cases pure_ok.1 h
        simp only [brokenIn, termsBroken, TTerm.denote, List.filterMap_cons, Term.const?_denote M _ hs, Val.toStr] at ih ⊢
        rw [ih]
      · cases h

section
variable {M : Model} {L : Layout}

theorem brokenIn_nil (rules : List (String × TTerm .bool)) :
    brokenIn M rules = [] ↔ (rules.map (·.2)).all (fun t => (t.raw.denote M).toBool) = true := by
  induction rules with
  | nil => simp [brokenIn, TTerm.denote]
  | cons p rules ih =>
    obtain ⟨n, b⟩ := p
    simp only [brokenIn, TTerm.denote, List.filterMap_cons, List.map_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    split <;> simp_all

/-- The rules' conjunction holds exactly when none is broken. -/
theorem allT_rules (rules : List (String × TTerm .bool)) :
    (allT (rules.map (·.2))).raw.denote M = .bool (brokenIn M rules).isEmpty := by
  rw [allT_denote]
  congr 1
  cases h : brokenIn M rules with
  | nil => exact (brokenIn_nil rules).1 h
  | cons n ns =>
    have : ¬ (rules.map (·.2)).all (fun t => (t.raw.denote M).toBool) = true := fun h' => by
      rw [(brokenIn_nil rules).2 h'] at h; cases h
    simpa using this

theorem toBool_allT_rules (rules : List (String × TTerm .bool)) :
    ((allT (rules.map (·.2))).raw.denote M).toBool = decide (brokenIn M rules = []) := by
  rw [allT_rules]; cases brokenIn M rules <;> rfl

/-- The callers' test: an equality term per listed origin, any of which holds when the origin is listed. -/
theorem callers_any {c : Ty} (hc : c.isData = true) (ht : c.termCoded = true) {caller : c.den0} {cc : Code L c}
    (hcc : Smt.Rel M L c (Ty.up c hc caller) cc) : (callers : List c.den0) → (ks : List (TTerm (L.sort c))) →
    callerTerms L hc callers = some ks → (eqs : List (TTerm .bool)) →
    ks.mapM (fun k => eqCode L c cc (Code.ofSorted c k ht)) = .ok eqs →
    (anyT eqs).raw.denote M = .bool (callers.any ((Ty.semWith Dsl.base c).2 caller))
  | [], ks, hk, eqs, he => by
    simp only [callerTerms, List.mapM_nil, Option.pure_def, Option.some.injEq] at hk; subst hk
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at he; subst he; rfl
  | x :: xs, ks, hk, eqs, he => by
    simp only [callerTerms, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
    obtain ⟨k, hk1, ks', hks, rfl⟩ := hk
    obtain ⟨w, hw, hkw⟩ := embedT_denote hk1 M
    rw [List.mapM_cons] at he
    obtain ⟨e, he1, he⟩ := bind_ok.1 he
    obtain ⟨es, he2, he⟩ := bind_ok.1 he
    cases pure_ok.1 he
    have hxk : Smt.Rel M L c (Ty.up c hc x) (Code.ofSorted c k ht) :=
      (rel_ofSorted _).2 (by rw [hkw]; exact embed_rel _ _ _ hw)
    have heq := eqCode_rel hcc hxk he1
    rw [show Ty.deq c (Ty.up c hc caller) (Ty.up c hc x) = _ from Ty.deq_up c hc caller x] at heq
    have ih := callers_any hc ht hcc xs ks' hks es he2
    simp only [anyT, TTerm.raw, Term.denote, heq, ih, Val.toBool, List.any_cons]

theorem rules_broken_map {d m : Nat} (hdm : L.find? (.tuple [.str, Ty.bool]) = some (d, m)) :
    (S : List (Slot [.dt d])) → (sv : List (Bool × List Val)) → SlotsDen M S sv →
    (xs : Ty.rules.den0) → Holds2 (EBag L (.tuple [.str, Ty.bool])) (xs.map (Ty.up (.tuple [.str, Ty.bool]) rfl)) sv →
    termsBroken M (S.map fun sl => (TTerm.sel (s := .str) d 0 0 sl.2.1, .or (.not sl.1) (TTerm.sel (s := .bool) d 0 1 sl.2.1))) =
      Step.broken xs
  | [], [], _, xs, hx => by
    cases xs with
    | nil => rfl
    | cons _ _ => exact hx.elim
  | (f, ys) :: S, (b, vs) :: sv, ⟨hf, hys, hS⟩, xs, hx => by
    obtain ⟨y0, ⟨⟩⟩ := ys
    cases b with
    | false =>
      have ih := rules_broken_map hdm S sv hS xs (by simpa [Holds2, occupied] using hx)
      simp only [termsBroken, TTerm.denote, List.map_cons, List.filterMap_cons] at ih ⊢
      rw [← ih]
      simp [TTerm.raw, Term.denote, hf, Val.toBool]
    | true =>
      match xs, hx with
      | (n, bb, ()) :: xs, ⟨⟨z, hz, hxt⟩, hxs⟩ =>
        subst hz
        have hy0 : y0.raw.denote M = z := by simpa [Term.denotes] using hys
        have ih := rules_broken_map hdm S sv hS xs hxs
        obtain ⟨d', m', vals, hf', hv, hrel⟩ := hxt
        rw [hdm] at hf'; cases hf'
        obtain ⟨vn, vs, rfl, hn, vb, vs', rfl, hb, rfl⟩ := hrel
        simp only [RelWith] at hn hb
        simp only [termsBroken, TTerm.denote, Step.broken] at ih
        simp only [termsBroken, TTerm.denote, Step.broken, List.map_cons, List.filterMap_cons]
        rw [ih]
        simp only [TTerm.raw, Term.denote, hf, hy0, hv, hn, hb, and_self, ite_true, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.toBool, Val.toStr, Bool.not_true]
        cases bb <;> rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- The rules' terms: each name and holds term denotes the rule's name and whether it holds. -/
theorem rules_broken {R : RulesD L} {rs : TTerm (L.sort Ty.rules)} {rules : List (String × TTerm .bool)} (hr : ruleTerms L R rs = .ok rules)
    (xs : Ty.rules.den0) (hx : Smt.Rel M L Ty.rules (Ty.up Ty.rules rfl xs) rs) :
    brokenIn M rules = Step.broken xs := by
  rw [litRules_broken M _ hr]
  obtain ⟨sv, hS, -, -, hh⟩ := list_view hx R.list.h (.dt R.item.d)
  erw [Ty.up_list _ _ rfl] at hh
  exact rules_broken_map R.item.h _ sv hS xs hh

/-- The context a step builds for a command, read at the level codes relate to. -/
theorem up_ctx {v : ServiceV} {r i c : Ty} (hr : r.isData = true) (hi : i.isData = true)
    (hc : (Ty.origin c).isData = true) (h : (Ty.commandContext r c i).isData = true) (s : State v) (records : r.den0)
    (caller : (Ty.origin c).den0) (input : i.den0) :
    Ty.up _ h (Step.ctx s records caller input) =
      Alts.inj (vs := [[r, Ty.origin c, i, .point .ms, .dsl .fresh []]]) ⟨0, by simp⟩
        (Ty.up r hr records, Ty.up _ hc caller, Ty.up i hi input, s.now, s.fresh, ()) := by
  unfold Step.ctx
  refine (Ty.up_inl 5 [r, c, i] [r, Ty.origin c, i, .point .ms, .dsl .fresh []] [] h
    (by simp [Ty.isData, Ty.isDatas, hr, hi, hc]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ hr (by simp [Ty.isData, Ty.isDatas, hi, hc]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hc (by simp [Ty.isData, Ty.isDatas, hi]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hi (by simp [Ty.isData, Ty.isDatas]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ rfl (by simp [Ty.isData, Ty.isDatas]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ (by simp [Ty.isData]) rfl _)

/-- The context a step builds for a query, read at the level codes relate to. -/
theorem up_queryContext {v : ServiceV} {r i c : Ty} (hr : r.isData = true) (hi : i.isData = true)
    (hc : (Ty.origin c).isData = true) (h : (Ty.queryContext r c i).isData = true) (s : State v) (records : r.den0)
    (caller : (Ty.origin c).den0) (input : i.den0) :
    Ty.up _ h (Step.queryContext s records caller input) =
      Alts.inj (vs := [[r, Ty.origin c, i, .point .ms]]) ⟨0, by simp⟩
        (Ty.up r hr records, Ty.up _ hc caller, Ty.up i hi input, s.now, ()) := by
  unfold Step.queryContext
  refine (Ty.up_inl 10 [r, c, i] [r, Ty.origin c, i, .point .ms] [] h
    (by simp [Ty.isData, Ty.isDatas, hr, hi, hc]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  refine (Ty.up_tuple _ _ _ hr (by simp [Ty.isData, Ty.isDatas, hi, hc]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hc (by simp [Ty.isData, Ty.isDatas, hi]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hi (by simp [Ty.isData, Ty.isDatas]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

theorem up_outside {c : Ty} (hc : c.isData = true) (h : (Ty.origin c).isData = true) (x : c.den0) :
    Ty.up _ h (Step.outside x) = Alts.inj (vs := [[c], []]) ⟨0, by simp⟩ (Ty.up c hc x, ()) := by
  unfold Step.outside
  refine (Ty.up_inl 12 [c] [c] [[]] h (by simp [Ty.isData, Ty.isDatas, hc]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  exact Ty.up_tuple _ _ _ hc rfl _

/-- A constructor of a custom type is the one at its found datatype. -/
theorem Found.ctorOf {i : Nat} {args : List Ty} {vs : List (List Ty)} (O : Found L (.adt i args vs)) (k : Nat)
    (fs : List (Σ s, TTerm s)) : Smt.ctorOf L (.adt i args vs) k fs = .ok (O.term (.ctor O.d k fs)) := by
  simp only [Smt.ctorOf, adtCtor]
  split
  · rename_i d n h; rw [O.h] at h; cases h; rfl
  · rename_i h; rw [O.h] at h; cases h

/-- The origin term of a request line denotes `Outside` of the caller its term denotes. -/
theorem outsideT_rel {c : Ty} (hc : c.isData = true) (h : (Ty.origin c).isData = true) (O : Found L (Ty.origin c))
    {x : c.den0} {sc : TTerm (L.sort c)} (hsc : RelV L c (Ty.up _ hc x) (sc.raw.denote M)) :
    RelV L (Ty.origin c) (Ty.up _ h (Step.outside x)) ((outsideT L O sc).raw.denote M) := by
  have hr := ctorOf_rel (L := L) (M := M) (vs := [[c], []]) ⟨0, by simp⟩ _ _ (O.ctorOf 0 [⟨_, sc⟩]) (Ty.up c hc x, ())
    ⟨_, _, rfl, hsc, rfl⟩
  rw [up_outside hc h]; exact hr

theorem up_own {c : Ty} (h : (Ty.origin c).isData = true) :
    Ty.up _ h (Step.own (c := c)) = Alts.inj (vs := [[c], []]) ⟨1, by simp⟩ () := by
  unfold Step.own
  refine (Ty.up_inr 12 [c] [c] [[]] h (by simp [Ty.isData, Ty.isDatas, Ty.isDatass]) _).trans ?_
  show Sum.inr _ = Sum.inr _
  congr 1

/-- The origin term of an own effect denotes `Own`. -/
theorem ownOriginT_rel {c : Ty} (h : (Ty.origin c).isData = true) (O : Found L (Ty.origin c)) :
    RelV L (Ty.origin c) (Ty.up _ h (Step.own (c := c))) ((ownOriginT L O).raw.denote M) := by
  have hr := ctorOf_rel (L := L) (M := M) (vs := [[c], []]) ⟨1, by simp⟩ _ _ (O.ctorOf 1 []) () rfl
  rw [up_own h]; exact hr

theorem rels1 {a : Ty} (ha : a.isData = true) (h : (Ty.tuple [a]).isData = true) {x : a.den0} {cx : Code L a}
    (hx : Smt.Rel M L a (Ty.up a ha x) cx) : Smt.Rels M L [a] (Ty.up (.tuple [a]) h (x, ())) (cx, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [a]) h (x, ())).1 cx ∧ True
  erw [Ty.up_tuple _ _ _ ha rfl]; exact ⟨hx, trivial⟩

/-- What a request's admission terms say: whether the origin is listed, and the rules `accepts` breaks wherever its
condition holds. -/
theorem admit_rel {v : ServiceV} {i : Ty} (hi : i.isData = true) {hit : i.termCoded = true}
    (hc : (Ty.origin v.caller).isData = true)
    (accepts : Fun (Ty.fn [i] Ty.rules)) (hA : (Ty.fn [i] Ty.rules).isData = true) {ac : Code L (Ty.fn [i] Ty.rules)}
    (hac : Smt.Rel M L _ (Ty.up _ hA accepts.fn) ac) (callers : List (Ty.origin v.caller).den0) {ks : List (TTerm (L.sort (Ty.origin v.caller)))}
    (hks : callerTerms L hc callers = some ks) (caller : (Ty.origin v.caller).den0) (input : i.den0)
    {sc : TTerm (L.sort (Ty.origin v.caller))} {si : TTerm (L.sort i)}
    (hsc : RelV L (Ty.origin v.caller) (Ty.up _ hc caller) (sc.raw.denote M)) (hsi : RelV L i (Ty.up _ hi input) (si.raw.denote M))
    {a : AdmitOut} {c1 : TTerm .bool} {R : RulesD L}
    (henc : encodeAdmit (c := (Ty.origin v.caller)) L R hit rfl ac ks sc si = .ok (a, c1)) :
    a.callerOk.raw.denote M = .bool (callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller)) ∧
      (Holds M c1 → brokenIn M a.rules = Step.broken (accepts.fn (input, ()))) := by
  obtain ⟨eqs, h2, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨rs, c1'⟩, h4, henc⟩ := bind_ok.1 henc
  obtain ⟨rules, h5, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hcc0 : Smt.Rel M L (Ty.origin v.caller) (Ty.up _ hc caller) (Code.ofSorted _ sc) := (rel_ofSorted _).2 hsc
  refine ⟨callers_any hc rfl hcc0 callers ks hks eqs h2, fun hc1 => ?_⟩
  have hic : Smt.Rel M L _ (Ty.up _ hi input) (Code.ofSorted i si hit) := (rel_ofSorted _).2 hsi
  have hargs : (Ty.tuple [i]).isData = true := by simp [Ty.isData, Ty.isDatas, hi]
  have hacc := hac _ (Code.ofSorted i si hit, ()) (rels1 hi hargs hic) rs c1 h4 hc1
  erw [Ty.up_fn _ Ty.rules _ hargs rfl] at hacc
  exact rules_broken h5 _ hacc

/-- A command's context code denotes the context at the state the terms denote. -/
theorem commandContext_rel {v : ServiceV} {i : Ty} (hr : v.records.isData = true) (hi : i.isData = true)
    (hc : (Ty.origin v.caller).isData = true) (hctx : (Ty.commandContext v.records v.caller i).isData = true) (s : State v)
    (caller : (Ty.origin v.caller).den0) (input : i.den0) {records : TTerm (L.sort v.records)} {now : TTerm .int} {fresh : TTerm .int} {sc : TTerm (L.sort (Ty.origin v.caller))} {si : TTerm (L.sort i)}
    (hrec : RelV L v.records (Ty.up _ hr s.records) (records.raw.denote M))
    (hnow : now.raw.denote M = .int s.now) (hfresh : fresh.raw.denote M = .int (Int.ofNat s.fresh))
    (hsc : RelV L (Ty.origin v.caller) (Ty.up _ hc caller) (sc.raw.denote M)) (hsi : RelV L i (Ty.up _ hi input) (si.raw.denote M))
    (C : Found L (Ty.commandContext v.records v.caller i)) :
    Smt.Rel M L _ (Ty.up _ hctx (Step.ctx s s.records caller input)) (encodeContext L C records now fresh sc si) := by
  have hctxT := ctorOf_rel (L := L) (M := M) (vs := [[v.records, Ty.origin v.caller, i, .point .ms, .dsl .fresh []]])
    ⟨0, by simp⟩ _ _ (C.ctorOf 0 [⟨_, records⟩, ⟨_, sc⟩, ⟨_, si⟩, ⟨_, now⟩, ⟨_, fresh⟩])
    (Ty.up _ hr s.records, Ty.up _ hc caller, Ty.up _ hi input, s.now, s.fresh, ())
    ⟨_, _, rfl, hrec, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl, hnow, _, _, rfl,
      hfresh, rfl⟩
  rw [← up_ctx hr hi hc hctx] at hctxT
  erw [Found.raw_term] at hctxT
  refine (rel_ofSorted _).2 ?_
  erw [Found.raw_term, TTerm.raw_share, Term.denote_share]
  exact hctxT

/-- A query's context code denotes the query context at the state the terms denote. -/
theorem queryContext_rel {v : ServiceV} {i : Ty} (hr : v.records.isData = true) (hi : i.isData = true)
    (hc : (Ty.origin v.caller).isData = true) (hctx : (Ty.queryContext v.records v.caller i).isData = true) (s : State v)
    (caller : (Ty.origin v.caller).den0) (input : i.den0) {records : TTerm (L.sort v.records)} {now : TTerm .int} {sc : TTerm (L.sort (Ty.origin v.caller))} {si : TTerm (L.sort i)}
    (hrec : RelV L v.records (Ty.up _ hr s.records) (records.raw.denote M)) (hnow : now.raw.denote M = .int s.now)
    (hsc : RelV L (Ty.origin v.caller) (Ty.up _ hc caller) (sc.raw.denote M)) (hsi : RelV L i (Ty.up _ hi input) (si.raw.denote M))
    (C : Found L (Ty.queryContext v.records v.caller i)) :
    Smt.Rel M L _ (Ty.up _ hctx (Step.queryContext s s.records caller input)) (encodeQueryContext L C records now sc si) := by
  have hctxT := ctorOf_rel (L := L) (M := M) (vs := [[v.records, Ty.origin v.caller, i, .point .ms]])
    ⟨0, by simp⟩ _ _ (C.ctorOf 0 [⟨_, records⟩, ⟨_, sc⟩, ⟨_, si⟩, ⟨_, now⟩])
    (Ty.up _ hr s.records, Ty.up _ hc caller, Ty.up _ hi input, s.now, ())
    ⟨_, _, rfl, hrec, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl, hnow, rfl⟩
  rw [← up_queryContext hr hi hc hctx] at hctxT
  erw [Found.raw_term] at hctxT
  refine (rel_ofSorted _).2 ?_
  erw [Found.raw_term, TTerm.raw_share, Term.denote_share]
  exact hctxT

end

section
variable {M : Model} {L : Layout}

theorem up_app2 {a e r : Ty} (ha : a.isData = true) (he : e.isData = true) (hr : r.isData = true)
    (h : (Ty.fn [a, e] r).isData = true) (g : (Ty.fn [a, e] r).den0) (x : a.den0) (ev : e.den0) :
    (Ty.up _ h g) (Ty.up a ha x, Ty.up e he ev, ()) = Ty.up r hr (g (x, ev, ())) := by
  have hargs : (Ty.tuple [a, e]).isData = true := by simp [Ty.isData, Ty.isDatas, ha, he]
  have := Ty.up_fn [a, e] r h hargs hr g (x, ev, ())
  erw [Ty.up_tuple _ _ _ ha (by simp [Ty.isData, Ty.isDatas, he]), Ty.up_tuple _ _ _ he rfl] at this
  exact this

theorem rels2 {a b : Ty} (ha : a.isData = true) (hb : b.isData = true) (h : (Ty.tuple [a, b]).isData = true)
    {x : a.den0} {y : b.den0} {cx : Code L a} {cy : Code L b} (hx : Smt.Rel M L a (Ty.up a ha x) cx)
    (hy : Smt.Rel M L b (Ty.up b hb y) cy) : Smt.Rels M L [a, b] (Ty.up (.tuple [a, b]) h (x, y, ())) (cx, cy, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [a, b]) h (x, y, ())).1 cx ∧
    Smt.Rels M L [b] (Ty.up (.tuple [a, b]) h (x, y, ())).2 (cy, ())
  erw [Ty.up_tuple _ _ _ ha (by simp [Ty.isData, Ty.isDatas, hb])]
  refine ⟨hx, ?_⟩
  show Smt.Rel M L _ (Ty.up (.tuple [b]) (by simp [Ty.isData, Ty.isDatas, hb]) (y, ())).1 cy ∧ True
  erw [Ty.up_tuple _ _ _ hb rfl]; exact ⟨hy, trivial⟩

/-- `accepts`' condition in a request's admission is exact. -/
theorem admit_exact {i c : Ty} (hi : i.isData = true) {hit : i.termCoded = true} {hct : c.termCoded = true}
    (accepts : Fun (Ty.fn [i] Ty.rules))
    {ac : Code L (Ty.fn [i] Ty.rules)} {ca : TTerm .bool} (hcode : accepts.code L = .ok (ac, ca)) (hca : Holds M ca)
    {ks : List (TTerm (L.sort c))} (input : i.den0) {sc : TTerm (L.sort c)} {si : TTerm (L.sort i)} (hsi : RelV L i (Ty.up _ hi input) (si.raw.denote M))
    {a : AdmitOut} {c1 : TTerm .bool} {R : RulesD L} (henc : encodeAdmit (c := c) L R hit hct ac ks sc si = .ok (a, c1)) :
    Holds M c1 ↔ accepts.appFits L.count (input, ()) := by
  obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨rs, c1'⟩, h4, henc⟩ := bind_ok.1 henc
  obtain ⟨_, -, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have h3 : Code.ofSorted? (L := L) i si = some (Code.ofSorted i si hit) := Code.ofSorted?_some
  have hic : Smt.Rel M L _ (Ty.up _ hi input) (Code.ofSorted i si hit) := (rel_ofSorted _).2 hsi
  exact accepts.app_exact hcode hca (by simp only [List.mem_singleton, forall_eq]; exact ofSorted_notFn h3)
    _ _ (rels1 hi accepts.args_data hic) h4

end

end Tazuna.Smt
