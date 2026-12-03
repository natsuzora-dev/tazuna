import Tazuna.Semantics.Eval

/-! The rejections a command's `decide` may return, read off its source, as `Fun.ruleNames` reads rule names off
`accepts`. A `decide` is written as a block of `use <- tazuna.require(holds, or: R)` and
`use v <- table.lookup(table, key, or: R)` lines, `let`s and `case`s ending in `Ok(..)` or `Error(R)`, or calls of
helper functions written the same way, so extracting part of a `decide` into a helper keeps what it may return. Where
every rejection it can return is written in place as a constructor, the constructors it names are all it may return
(`ExprAt.rejects_sound`); anywhere else (a rejection held in a variable or passed to a helper) the reading gives up, and
every constructor of the rejection type stays possible. -/

namespace Tazuna.Ir

section
variable {G : List Ty}

/-- The constructor an expression is written as, counted from 0. -/
def ExprAt.ctorIndex? {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Nat
  | .ctor v _ => some v.val
  | _ => none

/-- Whether the function is the built-in `p`. -/
def ExprAt.isPrim {Γ : List Ty} {t : Ty} (p : Prim) : Expr G Γ t → Bool
  | .prim q _ _ => q == p
  | _ => false

/-- What a call of the function may return in `Error`, by the table `tbl` of what each global's calls may (innermost
first): a global's entry; none for any other function. -/
def ExprAt.callRejects (tbl : List (Option (List Nat))) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (List Nat)
  | .global v => (tbl[v.idx]?).join
  | _ => none

variable (tbl : List (Option (List Nat)))

mutual
/-- The constructors of the rejection an expression of a `Result` type may hold in `Error`, counted from 0, by the
table `tbl` of what each global's calls may; none where the source does not say. -/
def ExprAt.rejects {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (List Nat)
  | .ctor v es => if v.val = 0 then some [] else ExprsAt.errorRejects es
  | .let_ _ body => ExprAt.rejects body
  | .case _ cs _ => ClausesAt.rejects cs
  | .call f args =>
    if f.isPrim .require then ExprsAt.thenRejects 1 args
    else if f.isPrim .tableLookup then ExprsAt.thenRejects 2 args
    else f.callRejects tbl
  | _ => none
/-- `Error(R)`'s field: `R`'s constructor. -/
def ExprsAt.errorRejects {Γ ts : List Ty} : Exprs G Γ ts → Option (List Nat)
  | .cons e .nil => e.ctorIndex?.map ([·])
  | _ => none
/-- The arguments `.., R, fn(..) { rest }` of `require` or `lookup`, after `k` others: `R`'s constructor and what
`rest` may reject with. -/
def ExprsAt.thenRejects {Γ ts : List Ty} : Nat → Exprs G Γ ts → Option (List Nat)
  | 0, .cons r rest => r.ctorIndex?.bind fun k => (ExprsAt.callbackRejects rest).map (k :: ·)
  | k + 1, .cons _ rest => ExprsAt.thenRejects k rest
  | _, .nil => none
/-- The last argument, a callback. -/
def ExprsAt.callbackRejects {Γ ts : List Ty} : Exprs G Γ ts → Option (List Nat)
  | .cons k .nil => ExprAt.thenRejects k
  | .nil | .cons _ (.cons _ _) => none
/-- A callback `fn(..) { rest }` written in place: what `rest` may reject with; or a global named, such as
`decide: decide_add`: what its calls may. -/
def ExprAt.thenRejects {Γ : List Ty} {t : Ty} : Expr G Γ t → Option (List Nat)
  | .lam body => ExprAt.rejects body
  | .global v => (tbl[v.idx]?).join
  | _ => none
/-- What the clauses' bodies may reject with. -/
def ClausesAt.rejects {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → Option (List Nat)
  | .nil => some []
  | .cons _ body rest | .guarded _ _ body rest => match ExprAt.rejects body, ClausesAt.rejects rest with
    | some ks, some ks' => some (ks ++ ks')
    | _, _ => none
end

end

/-- What each global's calls may return in `Error`, innermost first: a helper function written as a `decide` is
(`ExprAt.thenRejects`), reading the helpers it calls by the entries before it. -/
def Defs.rejectTable : {G : List Ty} → Defs G → List (Option (List Nat))
  | [], .nil => []
  | _ :: _, .snoc defs _ body => body.thenRejects defs.rejectTable :: defs.rejectTable

/-- Which constructor built a value of a custom type, counted from 0; none for any other type. -/
def ctorIdxOf : (t : Ty) → t.den → Option Nat
  | .adt _ _ _, x => some (Alts.view x).1.val
  | _, _ => none

/-- The constructor of the rejection a `Result` holds in `Error`; none for `Ok` and any other value. -/
def errIndex : (t : Ty) → t.den → Option Nat
  | .adt _ _ [[_], [e]], .inr (.inl (x, ())) => ctorIdxOf e x
  | _, _ => none

section
variable {G : List Ty} (D : Defs G) (g : Ty.dens G)

/-- The table says what calls of each global may return in `Error`, the globals' values being `g`. -/
def RejectsOk (tbl : List (Option (List Nat))) : Prop :=
  ∀ {t : Ty} {ps : List Ty} {r : Ty} (v : Var G t) (ht : t = .fn ps r) {ks : List Nat}, (tbl[v.idx]?).join = some ks →
    ∀ xs n, errIndex r ((ht ▸ v.get g : (Ty.fn ps r).den) xs) = some n → n ∈ ks

theorem ExprAt.callRejects_sound {tbl : List (Option (List Nat))} (htbl : RejectsOk g tbl) {Γ : List Ty} {t : Ty}
    (f : Expr G Γ t) {ks : List Nat} (h : f.callRejects tbl = some ks) {ps : List Ty} {r : Ty} (ht : t = .fn ps r) (ρ : Ty.dens Γ)
    (xs : Ty.dens ps) (n : Nat) (hn : errIndex r ((ht ▸ f.eval D g ρ : (Ty.fn ps r).den) xs) = some n) : n ∈ ks := by
  cases f <;> simp only [ExprAt.callRejects, reduceCtorEq] at h
  exact htbl _ ht h xs n hn

theorem ExprAt.isPrim_eval {Γ : List Ty} {T : Ty} (f : Expr G Γ T) (p : Prim) (hf : f.isPrim p = true) :
    ∃ targs hp, ∃ _ : p.ty.inst targs = T, ∀ ρ, HEq (f.eval D g ρ) (p.den targs hp) := by
  cases f <;> simp [ExprAt.isPrim] at hf
  subst hf
  exact ⟨_, _, rfl, fun _ => HEq.rfl⟩

theorem ExprAt.ctorIndex?_eval {Γ : List Ty} {t : Ty} (e : Expr G Γ t) {k : Nat} (h : e.ctorIndex? = some k)
    (ρ : Ty.dens Γ) : ctorIdxOf t (e.eval D g ρ) = some k := by
  cases e <;> simp [ExprAt.ctorIndex?] at h
  subst h
  simp [ExprAt.eval, ctorIdxOf, Alts.view_inj]

theorem errIndex_some {t : Ty} {x : t.den} {n : Nat} (h : errIndex t x = some n) :
    ∃ i as a e, ∃ _ : t = .adt i as [[a], [e]], ∃ y : e.den,
      HEq x (Sum.inr (Sum.inl (y, ())) : Ty.alts [[a], [e]]) ∧ ctorIdxOf e y = some n := by
  unfold errIndex at h
  split at h
  · exact ⟨_, _, _, _, rfl, _, HEq.rfl, h⟩
  · cases h

theorem require_errIndex {a e : Ty} (hp : Prim.require.ok [a, e] = true) (b : Ty.bool.den) (rej : e.den)
    (next : (Ty.fn [] (.result a e)).den) {n : Nat}
    (h : errIndex (.result a e) (Prim.require.den [a, e] hp (b, rej, next, ())) = some n) :
    errIndex (.result a e) (next ()) = some n ∨ ctorIdxOf e rej = some n := by
  simp only [Prim.den] at h
  by_cases hb : Ty.toBool b = true
  · simp only [hb, ↓reduceIte] at h
    exact .inl h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    exact .inr h

theorem lookup_errIndex {kt vt a e : Ty} (hp : Prim.tableLookup.ok [kt, vt, a, e] = true) (t : (Ty.table kt vt).den)
    (key : kt.den) (rej : e.den) (next : (Ty.fn [vt] (.result a e)).den) {n : Nat}
    (h : errIndex (.result a e) (Prim.tableLookup.den [kt, vt, a, e] hp (t, key, rej, next, ())) = some n) :
    ctorIdxOf e rej = some n ∨ ∃ x, errIndex (.result a e) (next (x, ())) = some n := by
  simp only [Prim.den] at h
  split at h
  · exact .inr ⟨_, h⟩
  · exact .inl h

variable {tbl : List (Option (List Nat))}

mutual
theorem ExprAt.rejects_sound (htbl : RejectsOk g tbl) {Γ : List Ty} : {t : Ty} → (e : Expr G Γ t) → {ks : List Nat} →
    e.rejects tbl = some ks → ∀ ρ n, errIndex t (e.eval D g ρ) = some n → n ∈ ks
  | _, .ctor v es, ks, h, ρ, n, hn => by
    obtain ⟨i, as, a, e, ht, y, hx, hy⟩ := errIndex_some hn
    cases ht
    obtain ⟨vv, hv⟩ := v
    simp only [ExprAt.eval] at hx
    match vv, hv, es, h, hx with
    | 0, _, _, _, hx => exact nomatch (eq_of_heq hx)
    | 1, _, .cons r .nil, h, hx =>
      simp only [Alts.inj, ExprsAt.eval] at hx
      injection hx with hx
      injection hx with hx
      injection hx with hx
      subst hx
      simp only [ExprAt.rejects, Nat.one_ne_zero, ↓reduceIte, ExprsAt.errorRejects] at h
      cases hr : r.ctorIndex? with
      | none => simp [hr] at h
      | some k =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        rw [ExprAt.ctorIndex?_eval D g r hr ρ] at hy
        cases hy
        exact List.mem_singleton.2 rfl
  | _, .let_ _ body, _, h, ρ, n, hn => ExprAt.rejects_sound htbl body h _ n hn
  | _, .case e cs hc, _, h, ρ, n, hn => ClausesAt.rejects_sound htbl cs h ρ (e.eval D g ρ) (hc.sound _) n hn
  | _, .call f .nil, ks, h, ρ, n, hn | _, .call f (.cons _ .nil), ks, h, ρ, n, hn
  | _, .call f (.cons _ (.cons _ .nil)), ks, h, ρ, n, hn => by
    have h' : f.callRejects tbl = some ks := by
      simp only [ExprAt.rejects] at h
      split at h
      · first | (simp [ExprsAt.thenRejects] at h; done) | simp [ExprsAt.thenRejects, ExprsAt.callbackRejects] at h
      · split at h
        · simp [ExprsAt.thenRejects] at h
        · exact h
    exact ExprAt.callRejects_sound D g htbl f h' rfl ρ _ n hn
  | _, .call f (.cons a0 (.cons r (.cons k .nil))), ks, h, ρ, n, hn => by
    have ihk := @ExprAt.thenRejects_sound htbl _ _ k
    simp only [ExprAt.rejects] at h
    split at h
    · rename_i hf
      obtain ⟨targs, hp, hT, hev⟩ := f.isPrim_eval D g .require hf
      have hl : targs.length = 2 := by simpa [Prim.ok, Prim.sig] using hp
      match targs, hl, hp, hT, hev with
      | [a, e], _, hp, hT, hev =>
        have hT' : Ty.fn [.bool, e, .fn [] (.result a e)] (.result a e) = _ := hT
        cases hT'
        simp only [ExprsAt.thenRejects] at h
        cases hr : r.ctorIndex? <;> cases hk : k.thenRejects tbl <;>
          simp only [hr, hk, ExprsAt.callbackRejects, Option.bind, Option.map, reduceCtorEq, Option.some.injEq] at h
        subst h
        have hn2 : errIndex (.result a _)
            (Prim.require.den [a, _] hp (a0.eval D g ρ, r.eval D g ρ, k.eval D g ρ, ())) = some n := by
          rw [← eq_of_heq (hev ρ)]; exact hn
        rcases require_errIndex hp _ _ _ hn2 with hn | hn
        · exact List.mem_cons_of_mem _ (ihk hk rfl ρ () n hn)
        · rw [ExprAt.ctorIndex?_eval D g r hr ρ] at hn
          cases hn
          exact List.mem_cons_self
    · split at h
      · simp [ExprsAt.thenRejects, ExprsAt.callbackRejects] at h
      · exact ExprAt.callRejects_sound D g htbl f h rfl ρ _ n hn
  | _, .call f (.cons a0 (.cons a1 (.cons r (.cons k .nil)))), ks, h, ρ, n, hn => by
    have ihk := @ExprAt.thenRejects_sound htbl _ _ k
    simp only [ExprAt.rejects] at h
    split at h
    · simp [ExprsAt.thenRejects, ExprsAt.callbackRejects] at h
    · split at h
      · rename_i hf
        obtain ⟨targs, hp, hT, hev⟩ := f.isPrim_eval D g .tableLookup hf
        have hl : targs.length = 4 := by simp [Prim.ok, Prim.sig] at hp; exact hp.1
        match targs, hl, hp, hT, hev with
        | [kt, vt, a, e], _, hp, hT, hev =>
          have hT' : Ty.fn [.table kt vt, kt, e, .fn [vt] (.result a e)] (.result a e) = _ := hT
          cases hT'
          simp only [ExprsAt.thenRejects] at h
          cases hr : r.ctorIndex? <;> cases hk : k.thenRejects tbl <;>
            simp only [hr, hk, ExprsAt.callbackRejects, Option.bind, Option.map, reduceCtorEq, Option.some.injEq] at h
          subst h
          have hn2 : errIndex (.result a _) (Prim.tableLookup.den [_, _, a, _] hp
              (a0.eval D g ρ, a1.eval D g ρ, r.eval D g ρ, k.eval D g ρ, ())) = some n := by
            rw [← eq_of_heq (hev ρ)]; exact hn
          rcases lookup_errIndex hp _ _ _ _ hn2 with hn | ⟨x, hn⟩
          · rw [ExprAt.ctorIndex?_eval D g r hr ρ] at hn
            cases hn
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihk hk rfl ρ _ n hn)
      · exact ExprAt.callRejects_sound D g htbl f h rfl ρ _ n hn
  | _, .call f (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))), ks, h, ρ, n, hn => by
    have h' : f.callRejects tbl = some ks := by
      simp only [ExprAt.rejects] at h
      split at h
      · simp [ExprsAt.thenRejects, ExprsAt.callbackRejects] at h
      · split at h
        · simp [ExprsAt.thenRejects, ExprsAt.callbackRejects] at h
        · exact h
    exact ExprAt.callRejects_sound D g htbl f h' rfl ρ _ n hn
  | _, .int _, _, h, _, _, _ | _, .str _, _, h, _, _, _ | _, .var _, _, h, _, _, _ | _, .global _, _, h, _, _, _
  | _, .field .., _, h, _, _, _ | _, .index .., _, h, _, _, _ | _, .update .., _, h, _, _, _
  | _, .lam _, _, h, _, _, _ | _, .list _, _, h, _, _, _ | _, .tuple _, _, h, _, _, _ | _, .bin .., _, h, _, _, _
  | _, .not _, _, h, _, _, _ | _, .neg _, _, h, _, _, _ | _, .prim .., _, h, _, _, _ | _, .close .., _, h, _, _, _
  | _, .closeEffect .., _, h, _, _, _ => by simp [ExprAt.rejects] at h
termination_by structural _ e => e
theorem ExprAt.thenRejects_sound (htbl : RejectsOk g tbl) {Γ : List Ty} : {t : Ty} → (k : Expr G Γ t) → {ks : List Nat} →
    k.thenRejects tbl = some ks → {ps : List Ty} → {r : Ty} → (ht : t = .fn ps r) → ∀ ρ xs n,
    errIndex r ((ht ▸ k.eval D g ρ : (Ty.fn ps r).den) xs) = some n → n ∈ ks
  | _, .lam body, _, h, _, _, ht, ρ, xs, n, hn => by
    cases ht
    exact ExprAt.rejects_sound htbl body h _ n hn
  | _, .global v, _, h, _, _, ht, _, xs, n, hn =>
    htbl v ht (by simpa only [ExprAt.thenRejects] using h) xs n hn
  | _, .int _, _, h, _, _, _, _, _, _, _ | _, .str _, _, h, _, _, _, _, _, _, _
  | _, .var _, _, h, _, _, _, _, _, _, _
  | _, .ctor .., _, h, _, _, _, _, _, _, _ | _, .field .., _, h, _, _, _, _, _, _, _
  | _, .index .., _, h, _, _, _, _, _, _, _ | _, .update .., _, h, _, _, _, _, _, _, _
  | _, .call .., _, h, _, _, _, _, _, _, _ | _, .let_ .., _, h, _, _, _, _, _, _, _
  | _, .case .., _, h, _, _, _, _, _, _, _ | _, .list _, _, h, _, _, _, _, _, _, _
  | _, .tuple _, _, h, _, _, _, _, _, _, _ | _, .bin .., _, h, _, _, _, _, _, _, _
  | _, .not _, _, h, _, _, _, _, _, _, _ | _, .neg _, _, h, _, _, _, _, _, _, _
  | _, .prim .., _, h, _, _, _, _, _, _, _ | _, .close .., _, h, _, _, _, _, _, _, _
  | _, .closeEffect .., _, h, _, _, _, _, _, _, _ => by simp [ExprAt.thenRejects] at h
termination_by structural _ k => k
theorem ClausesAt.rejects_sound (htbl : RejectsOk g tbl) {Γ : List Ty} {t r : Ty} : {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    {ks : List Nat} → cs.rejects tbl = some ks →
    ∀ ρ x hx n, errIndex r (ClausesAt.eval D g cs ρ x hx) = some n → n ∈ ks
  | _, _, .nil, _, _, _, _, hx, _, _ => by simp at hx
  | _, _, .cons p body rest, ks, h, ρ, x, hx, n, hn => by
    simp only [ClausesAt.rejects] at h
    cases hb : body.rejects tbl <;> cases hr : rest.rejects tbl <;> simp only [hb, hr, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [ClausesAt.eval] at hn
    split at hn
    · exact List.mem_append_left _ (ExprAt.rejects_sound htbl body hb _ n hn)
    · exact List.mem_append_right _ (ClausesAt.rejects_sound htbl rest hr ρ x _ n hn)
  | _, _, .guarded p guard body rest, ks, h, ρ, x, hx, n, hn => by
    simp only [ClausesAt.rejects] at h
    cases hb : body.rejects tbl <;> cases hr : rest.rejects tbl <;> simp only [hb, hr, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [ClausesAt.eval] at hn
    split at hn
    · split at hn
      · exact List.mem_append_left _ (ExprAt.rejects_sound htbl body hb _ n hn)
      · exact List.mem_append_right _ (ClausesAt.rejects_sound htbl rest hr ρ x _ n hn)
    · exact List.mem_append_right _ (ClausesAt.rejects_sound htbl rest hr ρ x _ n hn)
termination_by structural _ _ cs => cs
end

end

/-- The table of what each global's calls may return says it of the globals' values. -/
theorem Defs.rejectTable_ok : {G : List Ty} → (D : Defs G) → RejectsOk D.eval D.rejectTable
  | [], .nil, _, _, _, v, _, _, _, _, _, _ => nomatch v
  | _ :: _, .snoc defs _ body, _, _, _, .here, ht, _, h, xs, n, hn =>
    ExprAt.thenRejects_sound defs defs.eval (Defs.rejectTable_ok defs) body h ht () xs n hn
  | _ :: _, .snoc defs _ _, _, _, _, .there v, ht, _, h, xs, n, hn => Defs.rejectTable_ok defs v ht h xs n hn

end Tazuna.Ir
