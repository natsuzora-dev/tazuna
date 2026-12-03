import Tazuna.Smt.EncodeRel
import Tazuna.Semantics.Equivariance

/-! The data cases `encode_agrees` reads: constructors and patterns (`encodePat_agrees`), `==` (`relV_beq`, `eqFn_ok`), Gleam's
division (`tdivT_agrees`), bags, tables and lists as slots (`bag_view`, `putFrom_rel`, `listOf_rel`, `lookup_rel`),
and the binary operators (`encodeBin_agrees`). -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {M : Model} {L : Layout}

theorem relAlts_inj (d : Nat) : (k : Nat) → {vs : List (List Ty)} → (v : Fin vs.length) → (y : Ty.dens (vs.get v)) →
    (vals : List Val) → RelVs L (vs.get v) y vals → RelAlts L d k vs (Alts.inj v y) (.ctor d (k + v.val) vals)
  | k, _ :: _, ⟨0, _⟩, _, _, h => ⟨_, rfl, h⟩
  | k, _ :: _, ⟨j + 1, hj⟩, y, vals, h => by
    have := relAlts_inj d (k + 1) (vs := _) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ y vals h
    simp only [Alts.inj, RelAlts, RelWithAlts]
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact this

theorem relAlts_view (d : Nat) : (k : Nat) → (vs : List (List Ty)) → (x : Ty.alts vs) → (w : Val) →
    RelAlts L d k vs x w →
    ∃ vals, w = .ctor d (k + (Alts.view x).1.val) vals ∧ RelVs L (vs.get (Alts.view x).1) (Alts.view x).2 vals
  | k, _ :: _, .inl _, _, ⟨vals, e, h⟩ => ⟨vals, by simpa [Alts.view] using e, h⟩
  | k, _ :: vs, .inr y, w, h => by
    obtain ⟨vals, e, hv⟩ := relAlts_view d (k + 1) vs y w h
    refine ⟨vals, ?_, ?_⟩
    · rcases hvy : Alts.view y with ⟨⟨j, hj⟩, z⟩
      rw [hvy] at e
      simp only [Alts.view, hvy]; rw [e]; congr 1; simp only at *; omega
    · simp only [Alts.view]; exact hv

theorem relAlts_proj (d : Nat) : (k : Nat) → (vs : List (List Ty)) → (x : Ty.alts vs) → (w : Val) →
    RelAlts L d k vs x w → (v : Fin vs.length) →
    ∃ j vals, w = .ctor d j vals ∧ (j = k + v.val ↔ (Alts.proj x v).isSome) ∧
      ∀ y, Alts.proj x v = some y → RelVs L (vs.get v) y vals
  | k, _ :: _, .inl _, _, ⟨vals, e, h⟩, ⟨0, _⟩ =>
    ⟨k, vals, e, iff_of_true (by simp) rfl, fun y hy => by cases hy; exact h⟩
  | k, _ :: _, .inl _, _, ⟨vals, e, _⟩, ⟨j + 1, _⟩ =>
    ⟨k, vals, e, iff_of_false (by simp) (fun hh => nomatch hh), fun y hy => nomatch hy⟩
  | k, _ :: vs, .inr y, w, h, ⟨0, _⟩ => by
    obtain ⟨vals, e, _⟩ := relAlts_view d (k + 1) vs y w h
    exact ⟨_, vals, e, iff_of_false (by simp; omega) (fun hh => nomatch hh), fun y hy => nomatch hy⟩
  | k, _ :: vs, .inr y, w, h, ⟨j + 1, hj⟩ => by
    obtain ⟨i, vals, e, hi, hv⟩ := relAlts_proj d (k + 1) vs y w h ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨i, vals, e, ?_, fun z hz => hv z hz⟩
    rw [show k + (j + 1) = k + 1 + j by omega]
    exact hi

theorem relVs_length : {ts : List Ty} → (y : Ty.dens ts) → (vals : List Val) → RelVs L ts y vals →
    vals.length = ts.length
  | [], _, _, h => by simp only [RelVs, RelWiths] at h; simp [h]
  | _ :: _, (_, _), _, ⟨_, _, e, _, h⟩ => by subst e; simp [relVs_length _ _ h]

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
theorem relVs_field : {ts : List Ty} → {t : Ty} → (y : Ty.dens ts) → (vals : List Val) → RelVs L ts y vals →
    (k : Nat) → (h : ts[k]? = some t) → RelV L t (Dens.field y k h) (vals[k]?.getD default)
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, _, (_, _), _, ⟨v, _, e, h1, _⟩, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h e; exact h1
  | _ :: _, _, (_, _), _, ⟨_, _, e, _, h2⟩, k + 1, h => by
    subst e; exact relVs_field _ _ h2 k (by simpa using h)

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
theorem relVs_get : {ts : List Ty} → (y : Ty.dens ts) → (vals : List Val) → RelVs L ts y vals →
    (k : Fin ts.length) → RelV L (ts.get k) (Dens.get y k) (vals[k.val]?.getD default)
  | _ :: _, (_, _), _, ⟨_, _, e, h1, _⟩, ⟨0, _⟩ => by subst e; exact h1
  | _ :: _, (_, _), _, ⟨_, _, e, _, h2⟩, ⟨k + 1, hk⟩ => by
    subst e; exact relVs_get _ _ h2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem denotes_sels (M : Model) (d k : Nat) (x : Term) (vals : List Val) (hx : x.denote M = .ctor d k vals) :
    Term.denotes M ((List.range vals.length).map fun j => .sel d k j x) = vals := by
  have : ∀ (ts : List Term), Term.denotes M ts = ts.map (Term.denote M) := by
    intro ts; induction ts with
    | nil => rfl
    | cons t ts ih => simp [Term.denotes, ih]
  rw [this, List.map_map]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [Term.denote, hx, h2]

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
theorem fieldT_denote {s : SmtSort} (d j : Nat) (x : TTerm (.dt d)) (i : Nat) (vals : List Val)
    (hx : x.raw.denote M = .ctor d i vals) :
    (k n : Nat) → k ≤ i → i ≤ k + n → (fieldT (s := s) d j x k n).raw.denote M = vals[j]?.getD default
  | k, 0, h1, h2 => by
    have : i = k := by omega
    subst this; simp [fieldT, Term.denote, hx]
  | k, n + 1, h1, h2 => by
    simp only [fieldT, TTerm.ite, TTerm.is, TTerm.sel, Term.denote, hx, Val.toBool]
    by_cases hk : i = k
    · subst hk; simp
    · have : (i == k) = false := by simpa using hk
      simp only [BEq.rfl, Bool.true_and, this, Bool.false_eq_true, ite_false]
      exact fieldT_denote d j x i vals hx (k + 1) n (by omega) (by omega)

/-- A constructor's code denotes the value it builds. -/
theorem adtCtor_rel {i : Nat} {args : List Ty} {vs : List (List Ty)} (v : Fin vs.length) (fs : List Term)
    (t : Code L (.adt i args vs)) (h : adtCtor L i args vs v.val fs = .ok t) (y : Ty.dens (vs.get v))
    (hy : RelVs L (vs.get v) y (Term.denotes M fs)) : RelV L (.adt i args vs) (Alts.inj v y) (t.raw.denote M) := by
  simp only [adtCtor] at h
  split at h
  · rename_i d n hf
    cases h
    refine ⟨d, n, hf, ?_⟩
    simp only [TTerm.ofFound, TTerm.cast, TTerm.ctor, Term.denote]
    simpa [RelAlts] using relAlts_inj (L := L) d 0 v y _ hy
  · cases h

theorem ctorOf_rel {i : Nat} {args : List Ty} {vs : List (List Ty)} (v : Fin vs.length) (fs : List Term)
    (t : Code L (.adt i args vs)) (h : ctorOf L (.adt i args vs) v.val fs = .ok t) (y : Ty.dens (vs.get v))
    (hy : RelVs L (vs.get v) y (Term.denotes M fs)) : RelV L (.adt i args vs) (Alts.inj v y) (t.raw.denote M) :=
  adtCtor_rel v fs t h y hy

/-- A constructor test and its fields' terms denote whether the value is that variant, and its fields. -/
theorem adtView_rel {i : Nat} {args : List Ty} {vs : List (List Ty)} (v : Fin vs.length) (F : Found L (.adt i args vs))
    (s : TTerm (L.sort (.adt i args vs))) (x : Ty.alts vs) (hx : RelV L (.adt i args vs) x (s.raw.denote M)) :
    (TTerm.is F.d v (F.view s)).raw.denote M = .bool (Alts.proj x v).isSome ∧
      ∀ y, Alts.proj x v = some y →
        RelVs L (vs.get v) y (Term.denotes M ((List.range (vs.get v).length).map fun j => .sel F.d v j s.raw)) := by
  obtain ⟨d, n, hf, hr⟩ := hx
  obtain ⟨d', n', hF⟩ := F
  obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by simpa using hf.symm.trans hF
  simp only [TTerm.is, Found.view, TTerm.cast]
  obtain ⟨j, vals, e, hiff, hv⟩ := relAlts_proj d 0 vs x _ hr v
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [Term.denote, e]
    congr 1
    rw [Nat.zero_add] at hiff
    cases hp : (Alts.proj x v).isSome
    · have : j ≠ v.val := fun hj => by rw [hiff.1 hj] at hp; cases hp
      simpa using this
    · simpa using hiff.2 hp
  · have hj : j = v.val := by
      have := hiff.2 (by simp [hy]); omega
    subst hj
    have hl := relVs_length _ _ (hv y hy)
    have : (vs.get v).length = vals.length := hl.symm
    rw [this, denotes_sels M d v.val (TTerm.raw s) vals e]
    exact hv y hy

theorem denote_andT_false (a b : Term) (ha : a.denote M = .bool false) : (andT a b).denote M = .bool false := by
  unfold andT
  split
  · simp [Term.denote] at ha
  · exact ha
  · simp [Term.denote, ha, Val.toBool]

mutual
/-- A pattern's condition denotes whether it matches, and its bindings' codes the values it binds. -/
theorem encodePat_agrees {t : Ty} {Δ : List Ty} : (p : Pat t Δ) → (x : t.den) → (s : Code L t) → Rel M L t x s →
    (m : TTerm .bool) → (δs : Codes L Δ) → encodePat L p s = .ok (m, δs) →
    m.raw.denote M = .bool (p.match x).isSome ∧ ∀ δ, p.match x = some δ → Rels M L Δ δ δs
  | .wild, _, _, _, m, δs, h => by
    cases h; exact ⟨rfl, fun _ _ => trivial⟩
  | .bind, x, s, hx, m, δs, h => by
    cases h; exact ⟨rfl, fun δ hδ => by cases hδ; exact ⟨hx, trivial⟩⟩
  | .int n, x, s, hx, m, δs, h => by
    cases h
    simp only [Rel, RelV, RelWith] at hx
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [TTerm.eq, TTerm.int, Term.denote, hx, Pat.match]
    show Val.bool (Val.beq (.int x) (.int n)) = _
    cases hb : (@BEq.beq Int _ x n)
    · simp [Val.beq, hb]
    · simp [Val.beq, hb]; rfl
  | .str lit, x, s, hx, m, δs, h => by
    simp only [encodePat] at h
    cases h
    obtain ⟨x, hxd⟩ := x
    obtain ⟨lit, hl⟩ := lit
    simp only [Rel, RelV, RelWith] at hx
    refine ⟨?_, fun _ _ => trivial⟩
    simp only [TTerm.eq, TTerm.str, Term.denote, hx, Pat.match]
    show Val.bool (Val.beq (.str ⟨x, hxd⟩) (.str ⟨lit, hl⟩)) = _
    by_cases hb : x = lit
    · subst hb; simp [Val.beq]; rfl
    · have : (@BEq.beq Str _ ⟨x, hxd⟩ ⟨lit, hl⟩) = false := by simp [hb]
      simp [Val.beq, hb, this]
  | .bool b, x, s, hx, m, δs, h => by
    simp only [encodePat] at h
    cases h
    simp only [Rel, RelV, RelWith] at hx
    refine ⟨?_, fun _ _ => trivial⟩
    cases b <;> cases x <;> simp [Term.denote, hx, Pat.match, Ty.toBool, Val.toBool, Option.isSome]
  | @Pat.tuple ts _ ps, x, s, hx, m, δs, h => by
    obtain ⟨d, n, vals, hf, e, hv⟩ := hx
    simp only [encodePat, Found.of_eq hf, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i fs hfs
      have hof := need_ok.1 hfs
      simp only [Codes.sels?_eq, Found.view, TTerm.cast, Nat.zero_add] at hof
      have hl := relVs_length _ _ hv
      rw [← hl] at hof
      refine encodePats_agrees ps x fs (rels_ofTerms hof x ?_) m δs h
      rw [denotes_sels M d 0 (TTerm.raw s) vals e]; exact hv
  | @Pat.ctor i args vs _ v ps, x, s, hx, m, δs, h => by
    simp only [encodePat, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i F _
      obtain ⟨hm0, hfields⟩ := adtView_rel v F s x hx
      split at h
      · cases h
      · rename_i fs hfs
        have hof := need_ok.1 hfs
        simp only [Codes.sels?_eq, Found.view, TTerm.cast, Nat.zero_add] at hof
        split at h
        · cases h
        · rename_i r hr
          obtain ⟨m', δ'⟩ := r
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Pat.match]
          cases hp : Alts.proj x v with
          | none =>
            rw [hp] at hm0
            exact ⟨by rw [TTerm.andT_raw]; exact denote_andT_false _ _ hm0, fun _ hδ => by simp at hδ⟩
          | some y =>
            rw [hp] at hm0
            have hy := rels_ofTerms hof y (hfields y hp)
            obtain ⟨h1, h2⟩ := encodePats_agrees ps y _ hy m' δ' hr
            refine ⟨?_, fun δ hδ => h2 δ (by simpa using hδ)⟩
            rw [TTerm.andT_raw, denote_andT _ _ _ _ hm0 h1]
            simp
  | .as p, x, s, hx, m, δs, h => by
    simp only [encodePat, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hr
      obtain ⟨m', δ'⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := encodePat_agrees p x s hx _ δ' hr
      refine ⟨by simpa [Pat.match] using h1, fun δ hδ => ?_⟩
      simp only [Pat.match, Option.map_eq_some_iff] at hδ
      obtain ⟨a, ha, rfl⟩ := hδ
      exact rels_append _ _ _ _ (h2 a ha) ⟨hx, trivial⟩
theorem encodePats_agrees {ts : List Ty} {Δ : List Ty} : (ps : Pats ts Δ) → (xs : Ty.dens ts) → (ss : Codes L ts) →
    Rels M L ts xs ss → (m : TTerm .bool) → (δs : Codes L Δ) → encodePats L ps ss = .ok (m, δs) →
    m.raw.denote M = .bool (ps.match xs).isSome ∧ ∀ δ, ps.match xs = some δ → Rels M L Δ δ δs
  | .nil, (), (), _, m, δs, h => by
    cases h; exact ⟨rfl, fun _ _ => trivial⟩
  | .cons p ps, (x, xs), (s, ss), ⟨hx, hxs⟩, m, δs, h => by
    simp only [encodePats, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r1 hr1
      obtain ⟨m1, δ1⟩ := r1
      split at h
      · cases h
      · rename_i r2 hr2
        obtain ⟨m2, δ2⟩ := r2
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, b1⟩ := encodePat_agrees p x s hx m1 δ1 hr1
        obtain ⟨a2, b2⟩ := encodePats_agrees ps xs ss hxs m2 δ2 hr2
        refine ⟨?_, fun δ hδ => ?_⟩
        · rw [TTerm.andT_raw, denote_andT _ _ _ _ a1 a2]
          simp only [Pats.match]
          cases p.match x <;> cases ps.match xs <;> rfl
        · simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hδ
          obtain ⟨a, ha, b, hb, rfl⟩ := hδ
          exact rels_append _ _ _ _ (b1 a ha) (b2 b hb)
end

theorem find_det {t : Ty} {d n d' n' : Nat} (h : L.find? t = some (d, n)) (h' : L.find? t = some (d', n')) :
    d = d' := by rw [h] at h'; cases h'; rfl

theorem relAlts_index (d : Nat) (k : Nat) (vs : List (List Ty)) (x : Ty.alts vs) (w : Val)
    (h : RelAlts L d k vs x w) : ∃ j vals, w = .ctor d j vals ∧ k ≤ j := by
  obtain ⟨vals, e, _⟩ := relAlts_view d k vs x w h
  exact ⟨_, vals, e, by omega⟩

theorem ofNat_beq (x y : Nat) : (Int.ofNat x == Int.ofNat y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨Int.ofNat.inj, congrArg _⟩

mutual
/-- SMT-LIB's `=` on the codes of values of an `eqable` type is Gleam's `==`. -/
theorem relV_beq : (t : Ty) → t.eqable = true → (x y : t.den) → (vx vy : Val) → RelV L t x vx → RelV L t y vy →
    Val.beq vx vy = t.deq x y
  | .int, _, x, y, _, _, hx, hy | .span, _, x, y, _, _, hx, hy | .bool, _, x, y, _, _, hx, hy => by
    simp only [RelV, RelWith] at hx hy; subst hx hy; rfl
  | .str, _, x, y, _, _, hx, hy => by
    simp only [RelV, RelWith] at hx hy; subst hx hy; rfl
  | .point _, _, x, y, _, _, hx, hy => by
    simp only [RelV, RelWith] at hx hy; subst hx hy; rfl
  | .dsl .fresh a, _, x, y, _, _, hx, hy => by
    change _ = Val.int (Int.ofNat x) at hx
    change _ = Val.int (Int.ofNat y) at hy
    subst hx hy
    change (Int.ofNat x == Int.ofNat y) = (Dsl.base .fresh a).2 x y
    exact ofNat_beq x y
  | .id, _, x, y, _, _, ⟨d, n, hf, ex⟩, ⟨d', n', hf', ey⟩ => by
    obtain rfl := find_det hf hf'
    subst ex ey
    cases x <;> cases y <;> simp [idVal, Val.beq, Val.beqs, Ty.deq, Ty.sem, Ty.semWith]
    · rename_i a i b j
      by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij, Int.natCast_inj]
      exact fun h => hij (Subtype.ext h)
    · rename_i a b
      by_cases hab : a = b <;> simp [hab]
      exact fun h => hab (Subtype.ext h)
  | .adt i _ vs, he, x, y, _, _, ⟨d, n, hf, hx⟩, ⟨d', n', hf', hy⟩ => by
    obtain rfl := find_det hf hf'
    exact relAlts_beq d 0 vs (by simpa [Ty.eqable] using he) x y _ _ hx hy
  | .tuple ts, he, x, y, _, _, ⟨d, n, vals, hf, ex, hx⟩, ⟨d', n', vals', hf', ey, hy⟩ => by
    obtain rfl := find_det hf hf'
    subst ex ey
    simp only [Val.beq, BEq.rfl, Bool.true_and]
    exact relVs_beq ts (by simpa [Ty.eqable] using he) x y _ _ hx hy
theorem relVs_beq : (ts : List Ty) → Ty.eqables ts = true → (x y : Ty.dens ts) → (vx vy : List Val) →
    RelVs L ts x vx → RelVs L ts y vy → Val.beqs vx vy = (Ty.semsWith Dsl.val ts).2 x y
  | [], _, _, _, _, _, hx, hy => by
    simp only [RelVs, RelWiths] at hx hy; subst hx hy; rfl
  | t :: ts, he, (x, xs), (y, ys), _, _, ⟨v, vs, ex, hx, hxs⟩, ⟨w, ws, ey, hy, hys⟩ => by
    subst ex ey
    simp only [Ty.eqables, Bool.and_eq_true] at he
    simp only [Val.beqs, Ty.semsWith, Carrier.pair]
    rw [relV_beq t he.1 x y v w hx hy, relVs_beq ts he.2 xs ys vs ws hxs hys]
theorem relAlts_beq (d : Nat) : (k : Nat) → (vs : List (List Ty)) → Ty.eqabless vs = true → (x y : Ty.alts vs) →
    (vx vy : Val) → RelAlts L d k vs x vx → RelAlts L d k vs y vy → Val.beq vx vy = (Ty.semAltsWith Dsl.val vs).2 x y
  | k, fs :: _, he, .inl x, .inl y, _, _, ⟨a, ex, hx⟩, ⟨b, ey, hy⟩ => by
    subst ex ey
    simp only [Ty.eqabless, Bool.and_eq_true] at he
    simp only [Val.beq, BEq.rfl, Bool.true_and, Ty.semAltsWith, Carrier.sum]
    exact relVs_beq fs he.1 x y a b hx hy
  | k, _ :: vs, he, .inr x, .inr y, vx, vy, hx, hy => by
    simp only [Ty.eqabless, Bool.and_eq_true] at he
    simp only [Ty.semAltsWith, Carrier.sum]
    exact relAlts_beq d (k + 1) vs he.2 x y vx vy hx hy
  | k, _ :: vs, _, .inl _, .inr y, _, vy, ⟨a, ex, _⟩, hy => by
    obtain ⟨j, b, ey, hj⟩ := relAlts_index d (k + 1) vs y vy hy
    subst ex ey
    have : (k == j) = false := by simp; omega
    simp [Val.beq, this, Ty.semAltsWith, Carrier.sum]
  | k, _ :: vs, _, .inr x, .inl _, vx, _, hx, ⟨b, ey, _⟩ => by
    obtain ⟨j, a, ex, hj⟩ := relAlts_index d (k + 1) vs x vx hx
    subst ex ey
    have : (j == k) = false := by simp; omega
    simp [Val.beq, this, Ty.semAltsWith, Carrier.sum]
end

theorem rel_bool (x : Ty.bool.den) (s : Code L Ty.bool) : Rel M L Ty.bool x s ↔ Term.denote M s.raw = .bool (Ty.toBool x) :=
  Iff.rfl

theorem toBool_ofBool (b : Bool) : Ty.toBool (Ty.ofBool b) = b := by cases b <;> rfl

theorem absT_denote (t : TTerm .int) (n : Nat) (h : t.raw.denote M = .int n ∨ t.raw.denote M = .int (-(n : Int))) :
    (absT t).raw.denote M = .int n := by
  rcases h with h | h <;> simp only [absT, TTerm.ite, TTerm.lt, TTerm.sub, TTerm.int, Term.denote, h, Val.toInt, Val.toBool] <;> split <;> simp_all; omega

theorem tdivT_agrees (tx ty : TTerm .int) (x y : Int) (hx : tx.raw.denote M = .int x)
    (hy : ty.raw.denote M = .int y) : (tdivT tx ty).raw.denote M = .int (Gleam.div x y) := by
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg x
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg y
  have ax := absT_denote (M := M) tx m (by rcases hm with rfl | rfl <;> simp [hx])
  have ay := absT_denote (M := M) ty n (by rcases hn with rfl | rfl <;> simp [hy])
  simp only [tdivT, TTerm.ite, TTerm.eq, TTerm.lt, TTerm.sub, TTerm.div, TTerm.int, Term.denote, hx, hy, ax, ay, Val.toInt, Val.toBool, Gleam.div]
  by_cases hy0 : y = 0
  · subst hy0; simp [BEq.beq, Val.beq]
  · have hn0 : (n : Int) ≠ 0 := by rcases hn with rfl | rfl <;> omega
    simp only [BEq.beq, Val.beq, hy0, decide_false, Bool.false_eq_true, ite_false, hn0]
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [Int.neg_tdiv, Int.tdiv_neg] <;>
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp_all <;> omega

theorem tmodT_agrees (tx ty : TTerm .int) (x y : Int) (hx : tx.raw.denote M = .int x)
    (hy : ty.raw.denote M = .int y) : (tmodT tx ty).raw.denote M = .int (Gleam.mod x y) := by
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg x
  obtain ⟨n, hn⟩ := Int.eq_nat_or_neg y
  have ax := absT_denote (M := M) tx m (by rcases hm with rfl | rfl <;> simp [hx])
  have ay := absT_denote (M := M) ty n (by rcases hn with rfl | rfl <;> simp [hy])
  simp only [tmodT, TTerm.ite, TTerm.eq, TTerm.lt, TTerm.sub, TTerm.mod, TTerm.int, Term.denote, hx, hy, ax, ay, Val.toInt, Val.toBool, Gleam.mod]
  by_cases hy0 : y = 0
  · subst hy0; simp [BEq.beq, Val.beq]
  · have hn0 : (n : Int) ≠ 0 := by rcases hn with rfl | rfl <;> omega
    simp only [BEq.beq, Val.beq, hy0, decide_false, Bool.false_eq_true, ite_false, hn0]
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;>
      simp [Int.neg_tmod, Int.tmod_neg, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)] <;>
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> simp_all <;> omega


theorem tupleD_ok {ts : List Ty} {d : Nat} (h : tupleD L ts = .ok d) : ∃ n, L.find? (.tuple ts) = some (d, n) := by
  unfold tupleD at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · cases h

end

section
variable {M : Model} {L : Layout}

/-- A bag's item and its slot's item values. -/
def EBag (L : Layout) (t : Ty) : t.den → List Val → Prop := fun y vs => ∃ z, vs = [z] ∧ RelV L t y z
/-- A table's entry and its slot's key and value. -/
def ETab (L : Layout) (k w : Ty) : k.den × w.den → List Val → Prop :=
  fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelV L k e.1 zk ∧ RelV L w e.2 zv

theorem collD_coll {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L c item = .ok (d, n, dt)) :
    L.coll? c item = some (d, n, dt) := need_ok.1 h

theorem collD_ok {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L c item = .ok (d, n, dt)) :
    L.find? c = some (d, n) ∧ ∃ m, L.find? (.tuple (Ty.bool :: item)) = some (dt, m) :=
  Layout.coll?_eq.1 (collD_coll h)

theorem collD_dtOf {c : Ty} {item : List Ty} {d n dt : Nat} (h : collD L c item = .ok (d, n, dt)) : L.dtOf c = d :=
  Layout.dtOf_eq (collD_ok h).1

theorem bag_view {t : Ty} {xs : (Ty.bag t).den} {b : TTerm (L.sort (.bag t))} (hb : Rel M L (.bag t) xs b) {d n dt : Nat}
    (hc : collD L (.bag t) [t] = .ok (d, n, dt)) :
    ∃ sv ys, SlotsDen M (slotsOf (L.dtOf (.bag t)) dt n [L.sort t] b) sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧ ys.Perm xs ∧
      Holds2 (EBag L t) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := hb
  rw [collD_coll hc] at hc'; cases hc'
  refine ⟨sv, ys, ?_, hl, hw, hp, hh⟩
  rw [← hl]; obtain rfl := collD_dtOf hc; exact slotsOf_den _ dt _ b sv hv hw

theorem bag_mk {t : Ty} {xs : (Ty.bag t).den} {d n dt : Nat} (hc : collD L (.bag t) [t] = .ok (d, n, dt))
    {S : List (Slot [L.sort t])} {sv : List (Bool × List Val)} (hS : SlotsDen M S sv) (hl : sv.length = n)
    (hw : ∀ p ∈ sv, p.2.length = 1) {ys : List t.den} (hp : ys.Perm xs) (hh : Holds2 (EBag L t) ys sv) :
    Rel M L (.bag t) xs (slotsTerm (L.dtOf (.bag t)) dt S) := by
  exact ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ slotsTerm_den _ dt hS, hw, ys, hp, hh⟩

theorem table_view {k w : Ty} {x : (Ty.table k w).den} {b : TTerm (L.sort (.table k w))} (hb : Rel M L (.table k w) x b) {d n dt : Nat}
    (hc : collD L (.table k w) [k, w] = .ok (d, n, dt)) :
    ∃ sv ys, SlotsDen M (slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] b) sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 2) ∧ ys.Perm x.1 ∧
      Holds2 (ETab L k w) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := hb
  rw [collD_coll hc] at hc'; cases hc'
  refine ⟨sv, ys, ?_, hl, hw, hp, hh⟩
  rw [← hl]; obtain rfl := collD_dtOf hc; exact slotsOf_den _ dt _ b sv hv hw

theorem table_viewRaw {k w : Ty} {x : (Ty.table k w).den} {b : Term} (hb : Rel M L (.table k w) x ⟨b⟩) {d n dt : Nat}
    (hc : collD L (.table k w) [k, w] = .ok (d, n, dt)) :
    ∃ sv ys, SlotsDen M (slotsOfRaw d dt n [L.sort k, L.sort w] b) sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 2) ∧ ys.Perm x.1 ∧
      Holds2 (ETab L k w) ys sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, ys, hp, hh⟩ := hb
  rw [collD_coll hc] at hc'; cases hc'
  refine ⟨sv, ys, ?_, hl, hw, hp, hh⟩
  rw [← hl]; exact slotsOfRaw_den d dt _ b sv hv hw

theorem table_mk {k w : Ty} {x : (Ty.table k w).den} {d n dt : Nat} (hc : collD L (.table k w) [k, w] = .ok (d, n, dt))
    {S : List (Slot [L.sort k, L.sort w])} {sv : List (Bool × List Val)} (hS : SlotsDen M S sv) (hl : sv.length = n)
    (hw : ∀ p ∈ sv, p.2.length = 2) {ys : List (k.den × w.den)} (hp : ys.Perm x.1) (hh : Holds2 (ETab L k w) ys sv) :
    Rel M L (.table k w) x (slotsTerm (L.dtOf (.table k w)) dt S) := by
  exact ⟨d, n, dt, sv, collD_coll hc, hl, collD_dtOf hc ▸ slotsTerm_den _ dt hS, hw, ys, hp, hh⟩

theorem foldl_add (acc : Int) (l : List Int) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.sum_cons]; omega

theorem sum_perm {l l' : List Int} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A function's code applied slot by slot denotes the function at each occupied slot's item. -/
theorem slotTerms_aligned {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den} {sf : Code L (.fn ps r)}
    (hf : Rel M L (.fn ps r) f sf) {α : Type} {E : α → List Val → Prop} (toD : α → Ty.dens ps)
    (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs) {ss : List SmtSort} {S : List (Slot ss)} {hss : ps.map L.sort = ss} {sv : List (Bool × List Val)} {ys : List α}
    {R : List (TTerm (L.sort r) × Term)} (hS : SlotsDen M S sv) (hy : Holds2 E ys sv) (hR : slotTerms sf S hss = .ok R)
    (hg : Holds M (guardsT S (R.map (·.2)))) :
    AlignedV M E (fun y v => RelV L r (f (toD y)) v) S (R.map (·.1)) sv ys := by
  refine aligned_of _ ?_ hS hy (mapM_ok _ S R hR) hg
  intro sl r' y hr _ he hc
  obtain ⟨⟨v, c⟩, h1, hr⟩ := bind_ok.1 hr
  obtain ⟨t, h2, hr⟩ := bind_ok.1 hr
  cases pure_ok.1 hr
  simp only [slotApply] at h1
  obtain ⟨cs, h3, h1⟩ := bind_ok.1 h1
  rw [Codes.ofItems?_eq, SlotItems.raws_cast] at h3
  have hcs := rels_ofTerms (need_ok.1 h3) (toD y) (hE y _ he)
  exact (rel_term (Code.sorted?_raw (need_ok.1 h2)) _).1 (hf (toD y) cs hcs v c h1 hc)

theorem relV_bool (x : Ty.bool.den) (v : Val) : RelV L Ty.bool x v ↔ v = .bool (Ty.toBool x) := Iff.rfl

/-- A predicate's code applied slot by slot denotes the predicate on each occupied slot's item. -/
theorem slotPreds_aligned {ps : List Ty} {f : (Ty.fn ps Ty.bool).den} {sf : Code L (.fn ps Ty.bool)}
    (hf : Rel M L (.fn ps Ty.bool) f sf) {α : Type} {E : α → List Val → Prop} (toD : α → Ty.dens ps)
    (hE : ∀ y vs, E y vs → RelVs L ps (toD y) vs) {ss : List SmtSort} {S : List (Slot ss)} {hss : ps.map L.sort = ss} {sv : List (Bool × List Val)} {ys : List α}
    {R : List (TTerm (L.sort .bool) × Term)} (hS : SlotsDen M S sv) (hy : Holds2 E ys sv) (hR : slotTerms sf S hss = .ok R)
    (hg : Holds M (guardsT S (R.map (·.2)))) :
    Aligned M E (fun y => Ty.toBool (f (toD y))) S (R.map (·.1)) sv ys :=
  alignedV_mono (fun _ v h => (relV_bool _ v).1 h) (slotTerms_aligned hf toD hE hS hy hR hg)

/-- Inserting an item related by `E` into the first free slot, pending by `p`, which holds, when one was free. -/
theorem insert_rel {α : Type} {E : α → List Val → Prop} {ss : List SmtSort} {S : List (Slot ss)} {sv : List (Bool × List Val)}
    {ys : List α} (hS : SlotsDen M S sv) (hw : ∀ p ∈ sv, p.2.length = ss.length) (hy : Holds2 E ys sv) (x : SlotItems ss)
    (y : α) (hey : E y (Term.denotes M x.raws)) {p : TTerm .bool} (hp : p.raw.denote M = .bool true)
    (hc : Holds M (.not (insertSlots x p S).2.raw)) :
    ∃ sv' ys', SlotsDen M (insertSlots x p S).1 sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = ss.length) ∧
      ys'.Perm (y :: ys) ∧ Holds2 E ys' sv' := by
  have hxl : (Term.denotes M x.raws).length = ss.length := by rw [denotes_eq_map, List.length_map, SlotItems.length_raws]
  obtain ⟨h1, h2⟩ := insertSlots_den x (Term.denotes M x.raws) rfl p true hp hS
  obtain ⟨hocc, -⟩ := insertVals_occupied (Term.denotes M x.raws) true sv
  obtain ⟨hl, hw'⟩ := insertVals_length (Term.denotes M x.raws) ss.length hxl true sv hw
  have hp : (insertVals (Term.denotes M x.raws) true sv).2 = false := by
    simp only [Holds, Term.denote, h2, Val.toBool] at hc; simpa using hc
  rw [hp] at hocc
  simp only [and_self, ite_true, List.singleton_append] at hocc
  obtain ⟨ys', hperm, hh⟩ := forall2_perm hocc.symm (as := y :: ys) ⟨hey, hy⟩
  exact ⟨_, ys', h1, hl, hw', hperm, hh⟩

/-- Moving the occupied slots of `S` into the slots `T` one by one, when each found a free slot. -/
theorem moveAll_rel {α : Type} {E : α → List Val → Prop} (d dt : Nat) {ss : List SmtSort} :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} → {ys : List α} → SlotsDen M S sv →
    (∀ p ∈ sv, p.2.length = ss.length) → Holds2 E ys sv → {T : List (Slot ss)} → {tv : List (Bool × List Val)} →
    {zs : List α} → SlotsDen M T tv → (∀ p ∈ tv, p.2.length = ss.length) → Holds2 E zs tv →
    Holds M (moveAll d dt T S).2.raw →
    ∃ tv' zs', SlotsDen M (moveAll d dt T S).1 tv' ∧ tv'.length = tv.length ∧ (∀ p ∈ tv', p.2.length = ss.length) ∧
      zs'.Perm (ys ++ zs) ∧ Holds2 E zs' tv'
  | [], [], ys, _, _, hy, T, tv, zs, hT, htw, hz, _ => by
    have : ys = [] := by cases ys <;> simp_all [Holds2, occupied, Forall2]
    subst this; exact ⟨tv, zs, hT, rfl, htw, List.Perm.refl _, hz⟩
  | (f, xs) :: S, (b, vs) :: sv, ys, ⟨hf, hx, hS⟩, hw, hy, T, tv, zs, hT, htw, hz, hc => by
    simp only [moveAll, TTerm.and, TTerm.not] at hc ⊢
    obtain ⟨hc1, hc2⟩ := (holds_and _ _).1 hc
    have hvs : vs.length = ss.length := hw (b, vs) (by simp)
    have hw' : ∀ p ∈ sv, p.2.length = ss.length := fun q hq => hw q (by simp [hq])
    obtain ⟨h1, h2⟩ := insertSlots_den xs vs hx f b hf hT
    obtain ⟨hl1, hw1⟩ := insertVals_length vs ss.length hvs b tv htw
    have hT1 := slotsOf_den d dt _ _ _ (slotsTerm_den d dt h1) hw1
    rw [← slotsDen_length h1] at hT1
    have hp : (insertVals vs b tv).2 = false := by
      simp only [Holds, Term.denote, h2, Val.toBool] at hc1; simpa using hc1
    cases b with
    | false =>
      simp only [insertVals_false] at hT1 hw1 hl1
      obtain ⟨tv2, zs2, h3, h4, h5, h6, h7⟩ :=
        moveAll_rel d dt hS hw' (by simpa [Holds2, occupied] using hy) hT1 hw1 hz hc2
      exact ⟨tv2, zs2, h3, h4, h5, h6, h7⟩
    | true =>
      obtain ⟨y, ys', hey, hy'⟩ : ∃ y ys', ys = y :: ys' ∧ E y vs ∧ Holds2 E ys' sv := by
        cases ys with
        | nil => simp [Holds2, occupied, Forall2] at hy
        | cons y ys' => simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hy; exact ⟨y, ys', rfl, hy⟩
      obtain ⟨rfl, hey, hy'⟩ := hey
      obtain ⟨hocc, -⟩ := insertVals_occupied vs true tv
      rw [hp] at hocc
      simp only [and_self, ite_true, List.singleton_append] at hocc
      obtain ⟨zs1, hp1, hh1⟩ := forall2_perm hocc.symm (as := y :: zs) ⟨hy'.1, hz⟩
      obtain ⟨tv2, zs2, h3, h4, h5, h6, h7⟩ := moveAll_rel d dt hS hw' hy'.2 hT1 hw1 hh1 hc2
      refine ⟨tv2, zs2, h3, h4.trans hl1, h5, h6.trans ?_, h7⟩
      exact (List.Perm.append_left ys' hp1).trans List.perm_middle

/-- Carrying slots into a collection of another slot count, when they fit. -/
theorem resize_rel {α : Type} {E : α → List Val → Prop} (d dt n : Nat) {ss : List SmtSort} (dflt : SlotItems ss)
    {S : List (Slot ss)} {sv : List (Bool × List Val)} {ys : List α} (hS : SlotsDen M S sv)
    (hw : ∀ p ∈ sv, p.2.length = ss.length) (hy : Holds2 E ys sv) (hc : Holds M (resizeSlots d dt dflt n S).2.raw) :
    ∃ sv' ys', SlotsDen M (resizeSlots d dt dflt n S).1 sv' ∧ sv'.length = n ∧
      (∀ p ∈ sv', p.2.length = ss.length) ∧ ys'.Perm ys ∧ Holds2 E ys' sv' := by
  have hfree : ∀ m, ∀ p ∈ List.replicate m (false, Term.denotes M dflt.raws), p.2.length = ss.length := by
    intro m p hp
    simp only [List.mem_replicate] at hp
    rw [hp.2, denotes_eq_map, List.length_map, SlotItems.length_raws]
  by_cases hle : S.length ≤ n
  · simp only [resizeSlots, hle, ↓reduceIte]
    refine ⟨sv ++ List.replicate (n - S.length) (false, Term.denotes M dflt.raws), ys,
      slotsDen_append hS (empty_den dflt _), ?_, ?_, List.Perm.refl _, ?_⟩
    · rw [List.length_append, List.length_replicate, ← slotsDen_length hS]; omega
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hw p hp
      · exact hfree _ p hp
    · simpa [Holds2, occupied_append, occupied_empty] using hy
  · simp only [resizeSlots, hle, ↓reduceIte] at hc ⊢
    obtain ⟨tv, zs, h1, h2, h3, h4, h5⟩ := moveAll_rel d dt hS hw hy (empty_den dflt n) (hfree n)
      (zs := []) (by simp [Holds2, occupied_empty, Forall2]) hc
    exact ⟨tv, zs, h1, by simpa using h2, h3, by simpa using h4, h5⟩

/-- A collection built from slots holding its items. -/
theorem collOf_rel {α : Type} {E : α → List Val → Prop} {c : Ty} {item : List Ty} {S : List (Slot (item.map L.sort))}
    {sv : List (Bool × List Val)} {ys : List α} {r : TTerm (L.sort c)} {cond : Term} {hs : L.sort c = .dt (L.dtOf c)} (h : collOf L c item S hs = .ok (r, cond))
    (hS : SlotsDen M S sv) (hw : ∀ p ∈ sv, p.2.length = item.length) (hy : Holds2 E ys sv) (hc : Holds M cond) :
    ∃ d n dt, ∃ S' : List (Slot (item.map L.sort)), ∃ sv' ys', collD L c item = .ok (d, n, dt) ∧ r = (slotsTerm (L.dtOf c) dt S').cast hs.symm ∧ SlotsDen M S' sv' ∧
      sv'.length = n ∧ (∀ p ∈ sv', p.2.length = item.length) ∧ ys'.Perm ys ∧ Holds2 E ys' sv' := by
  simp only [collOf] at h
  obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨dflt, -, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  obtain ⟨sv', ys', h3, h4, h5, h6, h7⟩ := resize_rel d dt n dflt hS (by simpa using hw) hy hc
  exact ⟨d, n, dt, _, sv', ys', h1, rfl, h3, h4, by simpa using h5, h6, h7⟩

/-- A builder of `==` terms that is Gleam's `==` on any two terms denoting values of `t`. -/
def EqOk (M : Model) (L : Layout) (t : Ty) (eq : EqT (L.sort t)) : Prop :=
  ∀ (x y : t.den) (a b : TTerm (L.sort t)), RelV L t x (a.raw.denote M) → RelV L t y (b.raw.denote M) →
    (eq a b).raw.denote M = .bool (Ty.deq t x y)

theorem eqOk_eq {t : Ty} (he : t.eqable = true) : EqOk M L t .eq := fun x y _ _ hx hy => by
  simp only [TTerm.eq, Term.denote]; exact congrArg Val.bool (relV_beq t he x y _ _ hx hy)

/-- The keys that `table.delete` keeps: the slot terms denote `!sameKey`. -/
theorem keep_aligned {k w : Ty} {eq : EqT (L.sort k)} (heq : EqOk M L k eq) (key : k.den) (kt : TTerm (L.sort k))
    (hkt : RelV L k key (kt.raw.denote M))
    {S : List (Slot [L.sort k, L.sort w])} {sv : List (Bool × List Val)} {ys : List (k.den × w.den)} (hS : SlotsDen M S sv)
    (hy : Holds2 (ETab L k w) ys sv) :
    Aligned M (ETab L k w) (fun e => !(k.deq key e.1 || k.deq e.1 key)) S (keepQs eq kt S) sv ys := by
  refine aligned_map (fun (xs : SlotItems [L.sort k, L.sort w]) => TTerm.not (.or (eq kt xs.1) (eq xs.1 kt))) ?_ hS hy
  intro e xs he
  obtain ⟨zk, zv, hxs, hzk, _⟩ := he
  obtain ⟨tk, tv, ⟨⟩⟩ := xs
  change Term.denotes M [tk.raw, tv.raw] = _ at hxs
  simp only [Term.denotes, List.cons.injEq] at hxs
  have hzk' : RelV L k e.1 (tk.raw.denote M) := hxs.1 ▸ hzk
  simp only [TTerm.not, TTerm.or, Term.denote, heq key e.1 kt tk hkt hzk', heq e.1 key tk kt hzk' hkt, Val.toBool]

/-- `table.insert` on slots: the key's slot freed, then the entry in the first free slot. -/
theorem put_den {k w : Ty} {eq : EqT (L.sort k)} (hk : EqOk M L k eq) {t0 : (Ty.table k w).den}
    {S : List (Slot [L.sort k, L.sort w])} {sv : List (Bool × List Val)} {ys : List (k.den × w.den)} (hS : SlotsDen M S sv)
    (hw : ∀ p ∈ sv, p.2.length = 2) (hperm : ys.Perm t0.1) (hh : Holds2 (ETab L k w) ys sv) (key : k.den) (val : w.den)
    (kt : TTerm (L.sort k)) (vt : TTerm (L.sort w)) (hkt : RelV L k key (kt.raw.denote M))
    (hvt : RelV L w val (vt.raw.denote M)) (hc : Holds M (putSlots eq S kt vt).2) :
    ∃ sv' ys', SlotsDen M (putSlots eq S kt vt).1 sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
      ys'.Perm (Builtin.tableInsert key val t0).1 ∧ Holds2 (ETab L k w) ys' sv' := by
  have ha := keep_aligned hk key kt hkt hS hh
  obtain ⟨sv', hS', hh', hsnd⟩ := filterSlots_den ha
  have hl' : sv'.length = sv.length := by simpa using congrArg List.length hsnd
  have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
    have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
    obtain ⟨q, hq, e⟩ := List.mem_map.1 this
    rw [← e]; exact hw q hq
  obtain ⟨sv'', ys'', hS'', hl'', hw'', hperm'', hh''⟩ :=
    insert_rel hS' hw' hh' (kt, vt, ()) (key, val) ⟨_, _, rfl, hkt, hvt⟩ rfl hc
  refine ⟨sv'', ys'', hS'', hl''.trans hl', hw'', hperm''.trans ?_, hh''⟩
  exact ((hperm.filter _).cons _).trans (List.perm_append_singleton _ _).symm

theorem iteSlots_den {f : TTerm .bool} {b : Bool} (hf : f.raw.denote M = .bool b) {ss : List SmtSort} : {T S : List (Slot ss)} →
    {tv sv : List (Bool × List Val)} → SlotsDen M T tv → SlotsDen M S sv → tv.length = sv.length →
    SlotsDen M (iteSlots f T S) (if b then tv else sv)
  | [], [], [], [], _, _, _ => by cases b <;> trivial
  | (g, xs) :: T, (g', xs') :: S, (c, vs) :: tv, (c', vs') :: sv, ⟨hg, hx, hT⟩, ⟨hg', hx', hS⟩, hl => by
    have ih := iteSlots_den hf hT hS (by simpa using hl)
    have hz := items_ite f b hf xs xs'
    simp only [iteSlots, List.zipWith_cons_cons] at ih ⊢
    cases b with
    | true =>
      simp only [ite_true] at ih hz ⊢
      exact ⟨by simp [Term.denote, hf, hg, Val.toBool], by rw [hz, hx], ih⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ih hz ⊢
      exact ⟨by simp [Term.denote, hf, hg', Val.toBool], by rw [hz, hx'], ih⟩
  | [], [], _ :: _, _, hT, _, _ | [], [], [], _ :: _, _, hS, _ | [], _ :: _, [], [], _, hS, _
  | [], _ :: _, _ :: _, _, hT, _, _ | _ :: _, [], [], _, hT, _, _
  | _ :: _, [], _ :: _, _ :: _, _, hS, _ | _ :: _, _ :: _, [], _, hT, _, _
  | _ :: _, _ :: _, _ :: _, [], _, hS, _ => by first | exact hT.elim | exact hS.elim
  | [], _ :: _, [], _ :: _, _, _, hl | _ :: _, [], _ :: _, [], _, _, hl => by simp at hl

theorem filterSlots_any {ss : List SmtSort} : {S : List (Slot ss)} → {sv : List (Bool × List Val)} → (qs : List (TTerm .bool)) →
    SlotsDen M S sv →
    qs.length = S.length → ∃ sv', SlotsDen M (filterSlots S qs) sv' ∧ sv'.map (·.2) = sv.map (·.2)
  | [], [], [], _, _ => ⟨[], trivial, rfl⟩
  | (f, xs) :: S, (b, vs) :: sv, q :: qs, ⟨hf, hx, h⟩, hl => by
    obtain ⟨sv', h1, h2⟩ := filterSlots_any qs h (by simpa using hl)
    exact ⟨(b && (q.raw.denote M).toBool, vs) :: sv', ⟨by simp [Term.denote, hf, Val.toBool], hx, h1⟩, by simp [h2]⟩
  | [], [], _ :: _, _, hl | _ :: _, _ :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

/-- The slots after `table.insert` denote some slots of the same shape, whatever the key and value. -/
theorem putSlots_any {s1 s2 : SmtSort} (eq : EqT s1) {S : List (Slot [s1, s2])} {sv : List (Bool × List Val)}
    (hS : SlotsDen M S sv) (hw : ∀ p ∈ sv, p.2.length = 2) (k : TTerm s1) (v : TTerm s2) :
    ∃ sv', SlotsDen M (putSlots eq S k v).1 sv' ∧ sv'.length = sv.length ∧ ∀ p ∈ sv', p.2.length = 2 := by
  obtain ⟨sv1, h1, h2⟩ := filterSlots_any (keepQs eq k S) hS (by simp [keepQs])
  have hl1 : sv1.length = sv.length := by simpa using congrArg List.length h2
  have hw1 : ∀ p ∈ sv1, p.2.length = 2 := fun p hp => by
    have : p.2 ∈ sv.map (·.2) := h2 ▸ List.mem_map_of_mem hp
    obtain ⟨q, hq, e⟩ := List.mem_map.1 this
    rw [← e]; exact hw q hq
  obtain ⟨hS', -⟩ := insertSlots_den (k, v, ()) _ rfl (.bool true) true rfl h1
  obtain ⟨hl', hw'⟩ := insertVals_length (Term.denotes M [k.raw, v.raw]) 2 rfl true sv1 hw1
  exact ⟨_, hS', hl'.trans hl1, hw'⟩

/-- `table.from_list` on a list's slots: each occupied slot's pair inserted in turn. -/
theorem putFrom_rel {k w : Ty} {eq : EqT (L.sort k)} (hk : EqOk M L k eq) (d dt dp : Nat) (hdp : ∃ m, L.find? (.tuple [k, w]) = some (dp, m)) :
    {P : List (Slot [.dt dp])} → {lv : List (Bool × List Val)} → SlotsDen M P lv →
    {pairs : List (Ty.tuple [k, w]).den} → Holds2 (EBag L (.tuple [k, w])) pairs lv →
    {t0 : (Ty.table k w).den} → {S : List (Slot [L.sort k, L.sort w])} → {sv : List (Bool × List Val)} → {ys : List (k.den × w.den)} →
    SlotsDen M S sv → (∀ p ∈ sv, p.2.length = 2) → ys.Perm t0.1 → Holds2 (ETab L k w) ys sv →
    Holds M (putFrom eq d dt dp S P).2 →
    ∃ sv' ys', SlotsDen M (putFrom eq d dt dp S P).1 sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
      ys'.Perm (pairs.foldl (fun t (k, v, ()) => Builtin.tableInsert k v t) t0).1 ∧ Holds2 (ETab L k w) ys' sv'
  | [], [], _, pairs, hpr, t0, S, sv, ys, hS, hw, hp, hh, _ => by
    have : pairs = [] := by cases pairs <;> simp_all [Holds2, occupied, Forall2]
    subst this
    exact ⟨sv, ys, hS, rfl, hw, hp, hh⟩
  | (f, xs) :: P, (b, vs) :: lv, ⟨hf, hxs, hP⟩, pairs, hpr, t0, S, sv, ys, hS, hw, hp, hh, hc => by
    obtain ⟨x0, ⟨⟩⟩ := xs
    simp only [putFrom] at hc ⊢
    obtain ⟨hc1, hc2⟩ := (holds_andT _ _).1 hc
    have hT : ∀ {sv1 : List (Bool × List Val)} {ys1 : List (k.den × w.den)} {t1 : (Ty.table k w).den},
        SlotsDen M (iteSlots f (putSlots eq S (.sel dp 0 0 x0) (.sel dp 0 1 x0)).1 S) sv1 →
        sv1.length = sv.length → (∀ p ∈ sv1, p.2.length = 2) → ys1.Perm t1.1 → Holds2 (ETab L k w) ys1 sv1 →
        {pairs' : List (Ty.tuple [k, w]).den} → Holds2 (EBag L (.tuple [k, w])) pairs' lv →
        ∃ sv' ys', SlotsDen M (putFrom eq d dt dp (slotsOf d dt (iteSlots f (putSlots eq S (.sel dp 0 0 x0)
            (.sel dp 0 1 x0)).1 S).length [L.sort k, L.sort w] (slotsTerm d dt (iteSlots f (putSlots eq S (.sel dp 0 0 x0)
            (.sel dp 0 1 x0)).1 S))) P).1 sv' ∧ sv'.length = sv.length ∧ (∀ p ∈ sv', p.2.length = 2) ∧
          ys'.Perm (pairs'.foldl (fun t (k, v, ()) => Builtin.tableInsert k v t) t1).1 ∧ Holds2 (ETab L k w) ys' sv' := by
      intro sv1 ys1 t1 hS1 hl1 hw1 hp1 hh1 pairs' hpr'
      have hlen := slotsDen_length hS1
      have hS1' := slotsOf_den d dt [L.sort k, L.sort w] _ sv1 (slotsTerm_den d dt hS1) hw1
      rw [← hlen] at hS1'
      obtain ⟨sv2, ys2, hS2, hl2, hw2, hp2, hh2⟩ := putFrom_rel hk d dt dp hdp hP hpr' hS1' hw1 hp1 hh1 hc2
      exact ⟨sv2, ys2, hS2, hl2.trans hl1, hw2, hp2, hh2⟩
    cases b with
    | true =>
      have hc1' : Holds M (putSlots eq S (.sel dp 0 0 x0) (.sel dp 0 1 x0)).2 := by
        simpa [Holds, Term.denote, hf, Val.toBool] using hc1
      match pairs, hpr with
      | (key, val, ()) :: pairs', ⟨⟨z, hz, he⟩, hrest⟩ =>
        subst hz
        obtain ⟨m, hfd⟩ := hdp
        obtain ⟨d', n', vals, hf', ev, zk, rest, e1, hzk, zv, rest', e2, hzv, e3⟩ := he
        obtain rfl := find_det hfd hf'
        subst e1 e2
        simp only [RelWiths] at e3; subst e3
        have hx0 : x0.raw.denote M = z := by simpa [Term.denotes] using hxs
        have hk' : RelV L k key ((TTerm.sel dp 0 0 x0 : TTerm (L.sort k)).raw.denote M) := by
          simp only [TTerm.sel]; rw [sel_ctor 0 (hx0.trans ev)]; exact hzk
        have hv' : RelV L w val ((TTerm.sel dp 0 1 x0 : TTerm (L.sort w)).raw.denote M) := by
          simp only [TTerm.sel]; rw [sel_ctor 1 (hx0.trans ev)]; exact hzv
        obtain ⟨sv1, ys1, hS1, hl1, hw1, hp1, hh1⟩ := put_den hk hS hw hp hh key val _ _ hk' hv' hc1'
        have hI := iteSlots_den hf hS1 hS hl1
        simp only [ite_true] at hI
        exact hT hI hl1 hw1 hp1 hh1 hrest
    | false =>
      obtain ⟨svp, hSp, hlp, hwp⟩ := putSlots_any eq hS hw (TTerm.sel dp 0 0 x0 : TTerm (L.sort k))
        (TTerm.sel dp 0 1 x0 : TTerm (L.sort w))
      have hI := iteSlots_den hf hSp hS hlp
      simp only [Bool.false_eq_true, ite_false] at hI
      exact hT hI rfl hw hp hh (by simpa [Holds2, occupied] using hpr)
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _, _, _, _, _, _ => h.elim

theorem list_view {t : Ty} {xs : (Ty.list t).den} {b : TTerm (L.sort (.list t))} (hb : Rel M L (.list t) xs b) {d n dt : Nat}
    (hc : collD L (.list t) [t] = .ok (d, n, dt)) (s : SmtSort := L.sort t) :
    ∃ sv, SlotsDen M (slotsOf (L.dtOf (.list t)) dt n [s] b) sv ∧ sv.length = n ∧ (∀ p ∈ sv, p.2.length = 1) ∧ Holds2 (EBag L t) xs sv := by
  obtain ⟨d', n', dt', sv, hc', hl, hv, hw, hh⟩ := hb
  rw [collD_coll hc] at hc'; cases hc'
  refine ⟨sv, ?_, hl, hw, hh⟩
  rw [← hl]; obtain rfl := collD_dtOf hc; exact slotsOf_den _ dt _ b sv hv hw

theorem items_terms {t : Ty} {w : EncodeGap} : {xs : List t.den} → {items : List (Code L t)} →
    {ts : List (TTerm (L.sort t))} →
    Forall2 (Rel M L t) xs items → Forall2 (fun x y => need w (Code.sorted? t x) = .ok y) items ts →
    Forall2 (fun x tm => RelV L t x (tm.raw.denote M)) xs ts
  | [], [], [], _, _ => trivial
  | y :: _, _ :: _, _ :: _, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
    ⟨(rel_term (Code.sorted?_raw (need_ok.1 h3)) y).1 h1, items_terms h2 h4⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _, [], _ :: _, _, h | _, _ :: _, [], _, h => nomatch h

theorem items_den {s : SmtSort} : (ts : List (TTerm s)) →
    SlotsDen M (ts.map ((TTerm.bool true, ·, ()) : TTerm s → Slot [s])) (ts.map fun tm => (true, [tm.raw.denote M]))
  | [] => trivial
  | _ :: ts => ⟨rfl, rfl, items_den ts⟩

theorem items_ebag {t : Ty} : {xs : List t.den} → {ts : List (TTerm (L.sort t))} →
    Forall2 (fun x tm => RelV L t x (tm.raw.denote M)) xs ts → Forall2 (EBag L t) xs (ts.map fun tm => [tm.raw.denote M])
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨_, rfl, h⟩, items_ebag hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- A list literal's slots hold its items in order. -/
theorem listOf_rel {t : Ty} : {xs : List t.den} → {ts : List (TTerm (L.sort t))} →
    Forall2 (fun x tm => RelV L t x (tm.raw.denote M)) xs ts → {r : TTerm (L.sort (.list t))} → {c : Term} → listOf L t ts = .ok (r, c) →
    Holds M c → RelV L (.list t) xs (r.raw.denote M) := by
  intro xs ts hx r c h hc
  obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨dflt, h2, h⟩ := bind_ok.1 h
  split at h
  · rename_i hle
    cases pure_ok.1 h
    let sv := ts.map (fun tm => (true, [tm.raw.denote M])) ++ List.replicate (n - ts.length) (false, [dflt.raw.denote M])
    have hS : SlotsDen M (ts.map ((TTerm.bool true, ·, ()) : TTerm (L.sort t) → Slot [L.sort t]) ++
        List.replicate (n - ts.length) ((TTerm.bool false, dflt, ()) : Slot [L.sort t])) sv :=
      slotsDen_append (items_den ts) (empty_den (M := M) (ss := [L.sort t]) (dflt, ()) (n - ts.length))
    refine ⟨d, n, dt, sv, collD_coll h1, by simp [sv]; omega, collD_dtOf h1 ▸ slotsTerm_den _ dt hS, ?_, ?_⟩
    · intro p hp
      simp only [sv, List.mem_append, List.mem_map, List.mem_replicate] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · show Forall2 _ xs (occupied sv)
      rw [show occupied sv = ts.map fun tm => [tm.raw.denote M] by
        simp [sv, occupied, List.filterMap_append, List.filterMap_map, Function.comp_def]]
      exact items_ebag hx
  · cases pure_ok.1 h
    simp [Holds, Term.denote, Val.toBool] at hc

theorem eBag_rels {t : Ty} (y : t.den) (vs : List Val) (h : EBag L t y vs) : RelVs L [t] (y, ()) vs := by
  obtain ⟨z, rfl, hz⟩ := h; exact ⟨z, [], rfl, hz, rfl⟩

theorem eTab_rels {k w : Ty} (e : k.den × w.den) (vs : List Val) (h : ETab L k w e vs) :
    RelVs L [k, w] (e.1, e.2, ()) vs := by
  obtain ⟨zk, zv, rfl, hk, hv⟩ := h; exact ⟨zk, [zv], rfl, hk, zv, [], rfl, hv, rfl⟩

end

section
variable {M : Model} {L : Layout}

mutual
theorem Val.beq_refl : (a : Val) → Val.beq a a = true
  | .int _ | .bool _ | .str _ => by simp [Val.beq]
  | .ctor _ _ as => by simp [Val.beq, Val.beqs_refl as]
theorem Val.beqs_refl : (as : List Val) → Val.beqs as as = true
  | [] => rfl
  | a :: as => by simp [Val.beqs, Val.beq_refl a, Val.beqs_refl as]
end

mutual
theorem Val.eq_of_beq : (a b : Val) → Val.beq a b = true → a = b
  | .int _, .int _, h | .bool _, .bool _, h => by simp [Val.beq] at h; rw [h]
  | .str _, .str _, h => by simp [Val.beq] at h; rw [Subtype.ext h]
  | .ctor d k as, .ctor d' k' bs, h => by
    simp only [Val.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, Val.eq_of_beqs as bs h.2]
  | .int _, .bool _, h | .int _, .str _, h | .int _, .ctor .., h | .bool _, .int _, h | .bool _, .str _, h
  | .bool _, .ctor .., h | .str _, .int _, h | .str _, .bool _, h | .str _, .ctor .., h | .ctor .., .int _, h
  | .ctor .., .bool _, h | .ctor .., .str _, h => by simp [Val.beq] at h
theorem Val.eq_of_beqs : (as bs : List Val) → Val.beqs as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Val.beqs, Bool.and_eq_true] at h; rw [Val.eq_of_beq a b h.1, Val.eq_of_beqs as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqs] at h
end

theorem lookupBy_find {κ ν : Type} (f : κ → κ → Bool) (k : κ) : (xs : List (κ × ν)) →
    lookupBy f k xs = (xs.find? fun e => f k e.1).map (·.2)
  | [] => rfl
  | (k', v) :: rest => by
    cases h : f k k' <;> simp [lookupBy, h, lookupBy_find f k rest]

/-- When no two items both satisfy `P`, an item that does is the one `find?` returns. -/
theorem find_unique {α : Type} {P : α → Bool} : {xs : List α} → xs.Pairwise (fun a b => ¬(P a = true ∧ P b = true)) →
    {a : α} → a ∈ xs → P a = true → xs.find? P = some a
  | b :: rest, hu, a, ha, hp => by
    rw [List.pairwise_cons] at hu
    rw [List.find?_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp [hp]
    · by_cases hb : P b = true
      · exact absurd ⟨hb, hp⟩ (hu.1 a ha')
      · simp only [hb]; exact find_unique hu.2 ha' hp

theorem find_perm {α : Type} {P : α → Bool} {xs ys : List α} (hp : xs.Perm ys)
    (hu : xs.Pairwise (fun a b => ¬(P a = true ∧ P b = true))) : xs.find? P = ys.find? P := by
  have hu' := hp.pairwise hu (fun h e => h ⟨e.2, e.1⟩)
  by_cases h : ∃ a ∈ xs, P a = true
  · obtain ⟨a, ha, hpa⟩ := h
    rw [find_unique hu ha hpa, find_unique hu' (hp.mem_iff.1 ha) hpa]
  · have h1 : xs.find? P = none := List.find?_eq_none.2 fun a ha hpa => h ⟨a, ha, hpa⟩
    have h2 : ys.find? P = none := List.find?_eq_none.2 fun a ha hpa => h ⟨a, hp.mem_iff.2 ha, hpa⟩
    rw [h1, h2]

/-- The value term of the first occupied slot whose hit holds relates to the first item satisfying `P`. -/
theorem pick_aligned {α : Type} {E : α → List Val → Prop} {P : α → Bool} {ss : List SmtSort} {s : SmtSort}
    (R : SlotItems ss → TTerm s) (V : α → Val → Prop)
    (hR : ∀ y (xs : SlotItems ss), E y (Term.denotes M xs.raws) → V y ((R xs).raw.denote M))
    (dflt : TTerm s) : {S : List (Slot ss)} → {qs : List (TTerm .bool)} → {sv : List (Bool × List Val)} → {ys : List α} →
    Aligned M E P S qs sv ys → ∀ y, ys.find? P = some y →
      V y ((TTerm.pickT dflt (List.zipWith (fun sl q => (sl.1, q, R sl.2)) S qs)).raw.denote M)
  | [], [], [], [], _, y, hy => by simp at hy
  | (f, xs) :: S, q :: qs, (false, vs) :: sv, ys, ⟨hf, _, h⟩, y, hy => by
    simp only [List.zipWith_cons_cons, TTerm.pickT, TTerm.ite, TTerm.and, Term.denote, hf, Val.toBool, Bool.false_and]
    exact pick_aligned R V hR dflt h y hy
  | (f, xs) :: S, q :: qs, (true, vs) :: sv, y' :: ys, ⟨hf, hx, he, hq, h⟩, y, hy => by
    simp only [List.zipWith_cons_cons, TTerm.pickT, TTerm.ite, TTerm.and, Term.denote, hf, hq, Val.toBool, Bool.true_and]
    rw [List.find?_cons] at hy
    cases hp : P y' with
    | true => simp only [hp] at hy ⊢; cases hy; exact hR y' xs (hx ▸ he)
    | false => simp only [hp] at hy ⊢; exact pick_aligned R V hR dflt h y hy

/-- A lookup in a table's slots: whether the key is there, and its value when it is. -/
theorem lookupT_rel {k w : Ty} {x : (Ty.table k w).den} {t : TTerm (L.sort (.table k w))} (hb : Rel M L (.table k w) x t)
    {eq : EqT (L.sort k)} (heq : EqOk M L k eq) (hc : k.comparable = true) {d n dt : Nat}
    (h1 : collD L (.table k w) [k, w] = .ok (d, n, dt)) (key : k.den)
    (kt' : TTerm (L.sort k)) (hkt' : RelV L k key (kt'.raw.denote M)) (dv : TTerm (L.sort w)) :
    (lookupT eq kt' dv (slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] t)).1.raw.denote M =
        .bool (lookupBy (Ty.deq k) key x.1).isSome ∧
      ∀ val, lookupBy (Ty.deq k) key x.1 = some val →
        RelV L w val ((lookupT eq kt' dv (slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] t)).2.raw.denote M) := by
  obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
  let P : k.den × w.den → Bool := fun e => k.deq key e.1
  have ha : Aligned M (ETab L k w) P (slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] t)
      (hitQs eq kt' (slotsOf (L.dtOf (.table k w)) dt n [L.sort k, L.sort w] t)) sv ys := by
    refine aligned_map (fun (xs : SlotItems [L.sort k, L.sort w]) => eq kt' xs.1) ?_ hS hh
    intro e xs he
    obtain ⟨zk, zv, hxs, hzk, _⟩ := he
    obtain ⟨tk, tv, ⟨⟩⟩ := xs
    change Term.denotes M [tk.raw, tv.raw] = _ at hxs
    simp only [Term.denotes, List.cons.injEq] at hxs
    exact heq key e.1 kt' tk hkt' (hxs.1 ▸ hzk)
  have hu : ys.Pairwise (fun a b => ¬(P a = true ∧ P b = true)) := by
    refine (hperm.symm.pairwise x.2 fun h => ⟨h.2, h.1⟩).imp ?_
    intro a b hab hp
    have := Ty.deq_trans hc (Ty.deq_symm hc hp.1) hp.2
    simp [hab.1] at this
  have hfind : lookupBy (Ty.deq k) key x.1 = (ys.find? P).map (·.2) := by
    rw [lookupBy_find]; exact congrArg _ (find_perm hperm.symm (hperm.pairwise hu fun h e => h ⟨e.2, e.1⟩))
  refine ⟨?_, fun val hv => ?_⟩
  · simp only [lookupT, anySlotT_den ha, hfind, Option.isSome_map]
    congr 1
    cases hf : ys.find? P with
    | none =>
      simp only [Option.isSome_none, Bool.eq_false_iff]
      intro hany
      obtain ⟨a, ha, hpa⟩ := List.any_eq_true.1 hany
      exact List.find?_eq_none.1 hf a ha hpa
    | some y => simp only [Option.isSome_some, List.any_eq_true]; exact ⟨y, List.mem_of_find?_eq_some hf,
        List.find?_some hf⟩
  · rw [hfind] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv
    refine pick_aligned (fun (xs : SlotItems [L.sort k, L.sort w]) => xs.2.1) (fun y v => RelV L w y.2 v) ?_ dv ha y hy
    intro e xs he
    obtain ⟨zk, zv, hxs, -, hzv⟩ := he
    obtain ⟨tk, tv, ⟨⟩⟩ := xs
    change Term.denotes M [tk.raw, tv.raw] = _ at hxs
    simp only [Term.denotes, List.cons.injEq] at hxs
    simpa [hxs.2.1] using hzv

theorem natCast_beq (m n : Nat) : ((m : Int) == (n : Int)) = (m == n) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

/-- One `EqOk` builder per type, in order. -/
def EqsOk (M : Model) (L : Layout) : (ts : List Ty) → EqFns L ts → Prop
  | [], _ => True
  | t :: ts, (f, fs) => EqOk M L t f ∧ EqsOk M L ts fs

/-- One `EqsOk` list per variant, in order. -/
def EqssOk (M : Model) (L : Layout) : (vs : List (List Ty)) → EqFnss L vs → Prop
  | [], _ => True
  | ts :: vs, (fs, fss) => EqsOk M L ts fs ∧ EqssOk M L vs fss

/-- How often an item occurs among a bag's slots. -/
theorem countEqT_den {a : Ty} {eq : EqT (L.sort a)} (heq : EqOk M L a eq) {z : a.den} {x : TTerm (L.sort a)}
    (hz : RelV L a z (x.raw.denote M)) {S : List (Slot [L.sort a])} {sv : List (Bool × List Val)} {ys : List a.den}
    (hS : SlotsDen M S sv) (hh : Holds2 (EBag L a) ys sv) :
    (countEqT eq x S).raw.denote M = .int (ys.filter (Ty.deq a z)).length := by
  have ha : Aligned M (EBag L a) (fun y => Ty.deq a z y) S (hitQs eq x S) sv ys :=
    aligned_map (fun (xs : SlotItems [L.sort a]) => eq x xs.1) (fun y xs he => by
      obtain ⟨w, hw, hyw⟩ := he
      obtain ⟨t, ⟨⟩⟩ := xs
      change Term.denotes M [t.raw] = _ at hw
      simp only [Term.denotes, List.cons.injEq] at hw
      exact heq z y x t hz (hw.1 ▸ hyw)) hS hh
  exact countT_den ha

theorem fieldsEqT_den (d k : Nat) : (ts : List Ty) → {fs : EqFns L ts} → EqsOk M L ts fs →
    (j : Nat) → (x y : Ty.dens ts) → (a b : TTerm (.dt d)) → (pa pb va vb : List Val) →
    a.raw.denote M = .ctor d k (pa ++ va) → b.raw.denote M = .ctor d k (pb ++ vb) → pa.length = j → pb.length = j →
    RelVs L ts x va → RelVs L ts y vb → (fieldsEqT L d k j ts fs a b).raw.denote M = .bool ((Ty.semsWith Dsl.val ts).2 x y)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | t :: ts, (f, fs), ⟨hf, hfs⟩, j, (x, xs), (y, ys), a, b, pa, pb, _, _, ha, hb, hpa, hpb, hx, hy => by
    obtain ⟨v, va, rfl, hx, hxs⟩ := hx
    obtain ⟨w, vb, rfl, hy, hys⟩ := hy
    have sa : (TTerm.sel (s := L.sort t) d k j a).raw.denote M = v := by simp [Term.denote, ha, ← hpa]
    have sb : (TTerm.sel (s := L.sort t) d k j b).raw.denote M = w := by simp [Term.denote, hb, ← hpb]
    have e := fieldsEqT_den d k ts hfs (j + 1) xs ys a b (pa ++ [v]) (pb ++ [w]) va vb (by simpa using ha)
      (by simpa using hb) (by simp [hpa]) (by simp [hpb]) hxs hys
    have hfe := hf x y _ _ (sa ▸ hx) (sb ▸ hy)
    simp only [fieldsEqT, TTerm.and, Term.denote, e, hfe, Val.toBool, Ty.semsWith, Carrier.pair]

/-- No variant from `k` on matches a value built by an earlier constructor. -/
theorem altsEqT_early (d : Nat) : (k : Nat) → (vs : List (List Ty)) → (fss : EqFnss L vs) → (a b : TTerm (.dt d)) →
    ((∃ j vs, a.raw.denote M = .ctor d j vs ∧ j < k) ∨ (∃ j vs, b.raw.denote M = .ctor d j vs ∧ j < k)) →
    (altsEqT L d k vs fss a b).raw.denote M = .bool false
  | _, [], _, _, _, _ => rfl
  | k, _ :: vs, (_, fss), a, b, h => by
    have e := altsEqT_early d (k + 1) vs fss a b (by
      rcases h with ⟨j, vs, h, hj⟩ | ⟨j, vs, h, hj⟩
      · exact .inl ⟨j, vs, h, by omega⟩
      · exact .inr ⟨j, vs, h, by omega⟩)
    rcases h with ⟨j, vs, h, hj⟩ | ⟨j, vs, h, hj⟩ <;>
      simp [altsEqT, Term.denote, e, h, Val.toBool, Nat.ne_of_lt hj]

theorem altsEqT_den (d : Nat) : (k : Nat) → (vs : List (List Ty)) → {fss : EqFnss L vs} →
    EqssOk M L vs fss → (x y : Ty.alts vs) → (a b : TTerm (.dt d)) → RelAlts L d k vs x (a.raw.denote M) →
    RelAlts L d k vs y (b.raw.denote M) → (altsEqT L d k vs fss a b).raw.denote M = .bool ((Ty.semAltsWith Dsl.val vs).2 x y)
  | k, fs :: vs, (_, fss), ⟨hfs, _⟩, .inl x, .inl y, a, b, ⟨va, ea, hx⟩, ⟨vb, eb, hy⟩ => by
    have e1 := fieldsEqT_den d k fs hfs 0 x y a b [] [] va vb ea eb rfl rfl hx hy
    have e2 := altsEqT_early d (k + 1) vs fss a b (.inl ⟨k, va, ea, by omega⟩)
    simp [altsEqT, Term.denote, ea, eb, e1, e2, Val.toBool, Ty.semAltsWith, Carrier.sum]
  | k, _ :: vs, (_, fss), ⟨_, hfss⟩, .inr x, .inr y, a, b, hx, hy => by
    obtain ⟨j, va, ea, hj⟩ := relAlts_index d (k + 1) vs x _ hx
    have e := altsEqT_den d (k + 1) vs hfss x y a b hx hy
    simp [altsEqT, Term.denote, ea, e, Val.toBool, Ty.semAltsWith, Carrier.sum, show j ≠ k by omega]
  | k, _ :: vs, (_, fss), _, .inl _, .inr y, a, b, ⟨va, ea, _⟩, hy => by
    obtain ⟨j, vb, eb, hj⟩ := relAlts_index d (k + 1) vs y _ hy
    have e := altsEqT_early d (k + 1) vs fss a b (.inl ⟨k, va, ea, by omega⟩)
    simp [altsEqT, Term.denote, ea, eb, e, Val.toBool, Ty.semAltsWith, Carrier.sum, show j ≠ k by omega]
  | k, _ :: vs, (_, fss), _, .inr x, .inl _, a, b, hx, ⟨vb, eb, _⟩ => by
    obtain ⟨j, va, ea, hj⟩ := relAlts_index d (k + 1) vs x _ hx
    have e := altsEqT_early d (k + 1) vs fss a b (.inr ⟨k, vb, eb, by omega⟩)
    simp [altsEqT, Term.denote, ea, eb, e, Val.toBool, Ty.semAltsWith, Carrier.sum, show j ≠ k by omega]

theorem bagEqT_den {a : Ty} {eq : EqT (L.sort a)} (heq : EqOk M L a eq) {d n dt : Nat}
    (h1 : collD L (.bag a) [a] = .ok (d, n, dt)) : EqOk M L (.bag a) fun x y =>
      bagEqT eq (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] x) (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] y) := by
  intro x y sa sb hx hy
  obtain ⟨svA, ysA, hSA, -, -, hpA, hhA⟩ := bag_view (M := M) (b := sa) hx h1
  obtain ⟨svB, ysB, hSB, -, -, hpB, hhB⟩ := bag_view (M := M) (b := sb) hy h1
  show _ = Val.bool (bagBeq (Ty.deq a) x y)
  rw [← bagBeq_perm _ hpA hpB]
  have hq : Aligned M (EBag L a) (fun z => countBy (Ty.deq a) z ysA == countBy (Ty.deq a) z ysB) _ _ svA ysA :=
    aligned_map (fun (xs : SlotItems [L.sort a]) => .eq (countEqT eq xs.1 (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] sa))
      (countEqT eq xs.1 (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] sb))) (fun z xs he => by
      obtain ⟨w, hw, hzw⟩ := he
      obtain ⟨t, ⟨⟩⟩ := xs
      change Term.denotes M [t.raw] = _ at hw
      simp only [Term.denotes, List.cons.injEq] at hw
      have hz : RelV L a z (t.raw.denote M) := hw.1 ▸ hzw
      simp only [TTerm.eq, Term.denote, countEqT_den heq hz hSA hhA,
        countEqT_den heq hz hSB hhB]
      show Val.bool (Val.beq _ _) = _
      simp only [Val.beq, countBy, natCast_beq]) hSA hhA
  simp only [bagEqT, TTerm.and, Term.denote, allSlotT_den hq]
  simp only [TTerm.eq, Term.denote, sizeT_den hSA, sizeT_den hSB, ← holds2_length hhA,
    ← holds2_length hhB, bagBeq]
  show Val.bool (Val.beq _ _ && _) = _
  simp only [Val.beq, Val.toBool, natCast_beq]

theorem tableEqT_den {k v : Ty} {keq : EqT (L.sort k)} {eq : EqT (L.sort v)} (hkeq : EqOk M L k keq)
    (hc : k.comparable = true) (heq : EqOk M L v eq) {d n dt : Nat} (h1 : collD L (.table k v) [k, v] = .ok (d, n, dt))
    (dv : TTerm (L.sort v)) : EqOk M L (.table k v) fun x y =>
      tableEqT keq eq dv (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] x) (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] y) := by
  intro x y sa sb hx hy
  obtain ⟨svA, ysA, hSA, -, -, hpA, hhA⟩ := table_view (M := M) (b := sa) hx h1
  obtain ⟨svB, ysB, hSB, -, -, hpB, hhB⟩ := table_view (M := M) (b := sb) hy h1
  show _ = Val.bool (tableBeq (Ty.deq k) (Ty.deq v) x.1 y.1)
  have hq : Aligned M (ETab L k v) (fun (a, b) => match lookupBy (Ty.deq k) a y.1 with
      | some w => Ty.deq v b w
      | none => false) _ _ svA ysA :=
    aligned_map (fun (xs : SlotItems [L.sort k, L.sort v]) =>
      TTerm.and (lookupT keq xs.1 dv (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] sb)).1
        (eq xs.2.1 (lookupT keq xs.1 dv (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] sb)).2)) (fun e xs he => by
      obtain ⟨ek, ev⟩ := e
      obtain ⟨zk, zv, hxs, hzk, hzv⟩ := he
      obtain ⟨tk, tv, ⟨⟩⟩ := xs
      change Term.denotes M [tk.raw, tv.raw] = _ at hxs
      simp only [Term.denotes, List.cons.injEq] at hxs
      obtain ⟨hh1, hh2⟩ := lookupT_rel (M := M) (t := sb) hy hkeq hc h1 ek tk (hxs.1 ▸ hzk) dv
      simp only [TTerm.and, Term.denote, hh1]
      cases hl : lookupBy (Ty.deq k) ek y.1 with
      | none => simp [Val.toBool]
      | some w =>
        have := heq ev w tv _ (hxs.2.1 ▸ hzv) (hh2 w hl)
        simp only [Option.isSome_some, Val.toBool, Bool.true_and, this]) hSA hhA
  simp only [tableEqT]
  rw [TTerm.and]
  simp only [Term.denote, allSlotT_den hq]
  simp only [TTerm.eq, Term.denote, sizeT_den hSA, sizeT_den hSB, ← holds2_length hhA,
    ← holds2_length hhB, tableBeq, hpA.length_eq, hpB.length_eq, hpA.all_eq]
  show Val.bool (Val.beq _ _ && _) = _
  simp only [Val.beq, Val.toBool, natCast_beq]
  congr 2
  refine congrArg _ (funext fun e => ?_)
  split <;> split <;> simp_all

/-- The item of the `k`-th occupied slot, where `r` counts `c` occupied slots before them, is the list's item `k`. -/
theorem nthT_den {a : Ty} {s : SmtSort} (dv : TTerm s) (k : Nat) : {S : List (Slot [s])} → {sv : List (Bool × List Val)} →
    {ys : List a.den} → (r : TTerm .int) → (c : Nat) → SlotsDen M S sv → Holds2 (EBag L a) ys sv →
    r.raw.denote M = .int c → (hc : c ≤ k) → (hk : k < c + ys.length) →
    RelV L a (ys[k - c]'(by omega)) ((nthT dv k r S).raw.denote M)
  | [], [], [], _, _, _, _, _, hc, hk => by simp at hk; omega
  | [], [], _ :: _, _, _, _, hh, _, _, _ => by simp [Holds2, occupied, Forall2] at hh
  | (f, xs) :: S, (false, vs) :: sv, ys, r, c, ⟨hf, _, hS⟩, hh, hr, hc, hk => by
    have ih := nthT_den (a := a) dv k (.share (.add r (.ite f (.int 1) (.int 0)))) c hS
      (by simpa [Holds2, occupied] using hh) (by simp [Term.denote, hr, hf, Val.toBool, Val.toInt]) hc hk
    simpa [nthT, Term.denote, hf, Val.toBool] using ih
  | (f, xs) :: S, (true, vs) :: sv, y :: ys, r, c, ⟨hf, hx, hS⟩, hh, hr, hc, hk => by
    simp only [Holds2, occupied, ite_true, List.filterMap_cons, Forall2] at hh
    by_cases hck : c = k
    · subst hck
      obtain ⟨z, rfl, hz⟩ := hh.1
      obtain ⟨t, ⟨⟩⟩ := xs
      change Term.denotes M [t.raw] = _ at hx
      simp only [Term.denotes, List.cons.injEq] at hx
      have hself : (Val.int (c : Int) == Val.int (c : Int)) = true := by
        show Val.beq _ _ = true; simp [Val.beq]
      simpa [nthT, Term.denote, hf, hr, Val.toBool, hx.1, hself] using hz
    · have ih := nthT_den (a := a) dv k (.share (.add r (.ite f (.int 1) (.int 0)))) (c + 1) hS hh.2
        (by simp [Term.denote, hr, hf, Val.toBool, Val.toInt]) (by omega) (by simp at hk; omega)
      have hne : (Val.int (c : Int) == Val.int (k : Int)) = false := by
        show Val.beq _ _ = false; simp [Val.beq]; omega
      have hi : k - c = (k - (c + 1)) + 1 := by omega
      simp only [nthT, TTerm.ite, TTerm.and, TTerm.eq, TTerm.int, Term.denote, hf, hr, hne, Val.toBool, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte]
      simp only [hi, List.getElem_cons_succ]
      exact ih
  | (_, _) :: _, (true, _) :: _, [], _, _, _, hh, _, _, _ => by simp [Holds2, occupied, Forall2] at hh

theorem listBeq_iff {α : Type} {f : α → α → Bool} : {xs ys : List α} →
    listBeq f xs ys = true ↔ ∃ h : xs.length = ys.length, ∀ k (hk : k < xs.length), f xs[k] (ys[k]'(h ▸ hk)) = true
  | [], [] => by simp [listBeq]
  | [], _ :: _ | _ :: _, [] => by simp [listBeq]
  | x :: xs, y :: ys => by
    simp only [listBeq, Bool.and_eq_true, listBeq_iff, List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h1, h, h2⟩
      exact ⟨h, fun k hk => by cases k with
        | zero => exact h1
        | succ k => exact h2 k (by omega)⟩
    · rintro ⟨h, h2⟩
      exact ⟨h2 0 (by omega), h, fun k hk => h2 (k + 1) (by omega)⟩

theorem listEqT_den {a : Ty} {eq : EqT (L.sort a)} (heq : EqOk M L a eq) {d n dt : Nat}
    (h1 : collD L (.list a) [a] = .ok (d, n, dt)) (dv : TTerm (L.sort a)) : EqOk M L (.list a) fun x y =>
      listEqT eq dv (slotsOf (L.dtOf (.list a)) dt n [L.sort a] x) (slotsOf (L.dtOf (.list a)) dt n [L.sort a] y) := by
  intro (x : List a.den) (y : List a.den) sa sb hx hy
  obtain ⟨svA, hSA, hlA, -, hhA⟩ := list_view (M := M) (b := sa) hx h1
  obtain ⟨svB, hSB, -, -, hhB⟩ := list_view (M := M) (b := sb) hy h1
  show _ = Val.bool (listBeq (Ty.deq a) x y)
  have hxn : x.length ≤ (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sa).length := by
    rw [slotsDen_length hSA, holds2_length hhA]; exact occupied_length_le svA
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat → TTerm .bool, Q = fun k => eq (nthT dv k (.int 0) (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sa)).share
      (nthT dv k (.int 0) (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sb)).share := ⟨_, rfl⟩
  have hL : listEqT eq dv (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sa) (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sb) =
      .and (.eq (sizeT (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sa)).share (sizeT (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sb)))
        (TTerm.allT ((List.range (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sa).length).map fun k =>
          .or (.not (.lt (.int (k : Nat)) (sizeT (slotsOf (L.dtOf (.list a)) dt n [L.sort a] sa)).share)) (Q k))) := by
    subst hQ; rfl
  simp only []
  rw [hL]
  simp only [TTerm.and, TTerm.eq, TTerm.share, Term.denote, Term.denote_share, sizeT_den hSA, sizeT_den hSB,
    TTerm.allT_denote, ← holds2_length hhA, ← holds2_length hhB]
  congr 1
  by_cases hl : x.length = y.length
  · have hall : ∀ k (hk : k < x.length), (Q k).raw.denote M = .bool (Ty.deq a x[k] (y[k]'(hl ▸ hk))) := fun k hk => by
      subst hQ
      have ea := nthT_den (a := a) dv k (.int 0) 0 hSA hhA rfl (Nat.zero_le _) (by omega)
      have eb := nthT_den (a := a) dv k (.int 0) 0 hSB hhB rfl (Nat.zero_le _) (by omega)
      simp only [Nat.sub_zero] at ea eb
      exact heq _ _ _ _ (by simpa using ea) (by simpa using eb)
    have hb : (Val.int (x.length : Int) == Val.int (y.length : Int)) = true := by
      rw [hl]; show Val.beq _ _ = true; simp [Val.beq]
    rw [Bool.eq_iff_iff, listBeq_iff]
    simp only [hb, Val.toBool, Bool.true_and, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]
    constructor
    · intro h
      refine ⟨hl, fun k hk => ?_⟩
      have := h k (by omega)
      simp only [TTerm.or, TTerm.not, TTerm.lt, TTerm.int, Term.denote, Term.denote_share, sizeT_den hSA,
        ← holds2_length hhA, Val.toBool, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h' | h'
      · simp [Val.toInt] at h'; omega
      · rwa [hall k hk] at h'
    · rintro ⟨_, h⟩ k _
      simp only [TTerm.or, TTerm.not, TTerm.lt, TTerm.int, Term.denote, Term.denote_share, sizeT_den hSA,
        ← holds2_length hhA, Val.toBool, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hk : k < x.length
      · right; rw [hall k hk]; exact h k hk
      · left; simp [Val.toInt]; omega
  · have hb : listBeq (Ty.deq a) x y = false := by
      rw [Bool.eq_false_iff]; intro h; exact hl (listBeq_iff.1 h).1
    rw [hb]
    have : (Val.int (x.length : Int) == Val.int (y.length : Int)) = false := by
      show Val.beq _ _ = false; simp [Val.beq]; omega
    simp [this, Val.toBool]

mutual
theorem eqable_comparable : (t : Ty) → t.eqable = true → t.comparable = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => by cases k <;> first | rfl | exact absurd h (by simp [Ty.eqable])
  | .tuple ts, h => by simp only [Ty.eqable, Ty.comparable] at h ⊢; exact eqables_comparables ts h
  | .adt _ _ vs, h => by simp only [Ty.eqable, Ty.comparable] at h ⊢; exact eqabless_comparabless vs h
  | .list _, h | .fn .., h | .param _, h | .bag _, h | .table .., h => by simp [Ty.eqable] at h
theorem eqables_comparables : (ts : List Ty) → Ty.eqables ts = true → Ty.comparables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.eqables, Ty.comparables, Bool.and_eq_true] at h ⊢
    exact ⟨eqable_comparable t h.1, eqables_comparables ts h.2⟩
theorem eqabless_comparabless : (vs : List (List Ty)) → Ty.eqabless vs = true → Ty.comparabless vs = true
  | [], _ => rfl
  | ts :: vs, h => by
    simp only [Ty.eqabless, Ty.comparabless, Bool.and_eq_true] at h ⊢
    exact ⟨eqables_comparables ts h.1, eqabless_comparabless vs h.2⟩
end

mutual
/-- A type with an `==` term is comparable. -/
theorem eqFn_comparable : (t : Ty) → {f : EqT (L.sort t)} → eqFn L t = .ok f → t.comparable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .dsl k a, _, h => by
    simp only [eqFn] at h
    split at h
    · rename_i hk; simp only [beq_iff_eq] at hk; subst hk; rfl
    · cases h
  | .tuple ts, _, h => by
    simp only [eqFn] at h
    split at h
    · rename_i he; exact eqable_comparable (.tuple ts) he
    · obtain ⟨d, -, h⟩ := bind_ok.1 h
      obtain ⟨fs, h2, -⟩ := bind_ok.1 h
      exact eqFns_comparable ts h2
  | .adt i a vs, _, h => by
    simp only [eqFn] at h
    split at h
    · rename_i he; exact eqable_comparable (.adt i a vs) he
    · obtain ⟨_, -, h⟩ := bind_ok.1 h
      obtain ⟨fss, h2, -⟩ := bind_ok.1 h
      exact eqFnss_comparable vs h2
  | .bag a, _, h => by
    simp only [eqFn] at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨f, h2, -⟩ := bind_ok.1 h
    exact eqFn_comparable a h2
  | .table k v, _, h => by
    simp only [eqFn] at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨kf, hk, h⟩ := bind_ok.1 h
    obtain ⟨f, h2, -⟩ := bind_ok.1 h
    simp only [Ty.comparable, eqFn_comparable k hk, eqFn_comparable v h2, Bool.and_self]
  | .list a, _, h => by
    simp only [eqFn] at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨f, h2, -⟩ := bind_ok.1 h
    exact eqFn_comparable a h2
  | .fn .., _, h | .param _, _, h => by cases h
theorem eqFns_comparable : (ts : List Ty) → {fs : EqFns L ts} → eqFns L ts = .ok fs →
    Ty.comparables ts = true
  | [], _, _ => rfl
  | t :: ts, _, h => by
    simp only [eqFns] at h
    obtain ⟨f, h1, h⟩ := bind_ok.1 h
    obtain ⟨fs, h2, -⟩ := bind_ok.1 h
    simp only [Ty.comparables, eqFn_comparable t h1, eqFns_comparable ts h2, Bool.and_self]
theorem eqFnss_comparable : (vs : List (List Ty)) → {fss : EqFnss L vs} → eqFnss L vs = .ok fss →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ts :: vs, _, h => by
    simp only [eqFnss] at h
    obtain ⟨fs, h1, h⟩ := bind_ok.1 h
    obtain ⟨fss, h2, -⟩ := bind_ok.1 h
    simp only [Ty.comparabless, eqFns_comparable ts h1, eqFnss_comparable vs h2, Bool.and_self]
end

mutual
theorem eqFn_ok : (t : Ty) → {f : EqT (L.sort t)} → eqFn L t = .ok f → EqOk M L t f
  | .int, _, h | .str, _, h | .point _, _, h | .id, _, h | .span, _, h | .bool, _, h => by cases h; exact eqOk_eq rfl
  | .dsl k a, _, h => by
    simp only [eqFn] at h
    split at h
    · rename_i hk; simp only [beq_iff_eq] at hk; subst hk; cases h; exact eqOk_eq rfl
    · cases h
  | .tuple ts, _, h => by
    simp only [eqFn] at h
    split at h
    · rename_i he; cases h; exact eqOk_eq (by simpa [Ty.eqable] using he)
    · obtain ⟨⟨d, n, hf⟩, -, h⟩ := bind_ok.1 h
      obtain ⟨fs, h2, h⟩ := bind_ok.1 h
      cases pure_ok.1 h
      intro x y a b ⟨d1, n1, va, hf1, ea, hx⟩ ⟨d2, n2, vb, hf2, eb, hy⟩
      obtain rfl := find_det hf hf1
      obtain rfl := find_det hf hf2
      exact fieldsEqT_den d 0 ts (eqFns_ok ts h2) 0 x y _ _ [] [] va vb (by simpa using ea) (by simpa using eb)
        rfl rfl hx hy
  | .adt i a vs, _, h => by
    simp only [eqFn] at h
    split at h
    · rename_i he; cases h; exact eqOk_eq (by simpa [Ty.eqable] using he)
    · obtain ⟨⟨d, n, hf⟩, -, h⟩ := bind_ok.1 h
      obtain ⟨fss, h2, h⟩ := bind_ok.1 h
      cases pure_ok.1 h
      intro x y a b ⟨d1, n1, hf1, hx⟩ ⟨d2, n2, hf2, hy⟩
      obtain rfl := find_det hf hf1
      obtain rfl := find_det hf hf2
      exact altsEqT_den d 0 vs (eqFnss_ok vs h2) x y _ _ (by simpa [RelAlts] using hx) (by simpa [RelAlts] using hy)
  | .bag a, _, h => by
    simp only [eqFn] at h
    obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨f, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact bagEqT_den (eqFn_ok a h2) h1
  | .table k v, _, h => by
    simp only [eqFn] at h
    obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨dv, -, h⟩ := bind_ok.1 h
    obtain ⟨kf, hk, h⟩ := bind_ok.1 h
    obtain ⟨f, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact tableEqT_den (eqFn_ok k hk) (eqFn_comparable k hk) (eqFn_ok v h2) h1 dv
  | .list a, _, h => by
    simp only [eqFn] at h
    obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨dv, -, h⟩ := bind_ok.1 h
    obtain ⟨f, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact listEqT_den (eqFn_ok a h2) h1 dv
  | .fn .., _, h | .param _, _, h => by cases h
theorem eqFns_ok : (ts : List Ty) → {fs : EqFns L ts} → eqFns L ts = .ok fs → EqsOk M L ts fs
  | [], _, _ => trivial
  | t :: ts, _, h => by
    simp only [eqFns] at h
    obtain ⟨f, h1, h⟩ := bind_ok.1 h
    obtain ⟨fs, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact ⟨eqFn_ok t h1, eqFns_ok ts h2⟩
theorem eqFnss_ok : (vs : List (List Ty)) → {fss : EqFnss L vs} → eqFnss L vs = .ok fss →
    EqssOk M L vs fss
  | [], _, _ => trivial
  | ts :: vs, _, h => by
    simp only [eqFnss] at h
    obtain ⟨fs, h1, h⟩ := bind_ok.1 h
    obtain ⟨fss, h2, h⟩ := bind_ok.1 h
    cases pure_ok.1 h
    exact ⟨eqFns_ok ts h1, eqFnss_ok vs h2⟩
end

/-- `==` on codes is Gleam's `==`. -/
theorem eqCode_rel {t : Ty} {x y : t.den} {sx sy : Code L t} (hx : Rel M L t x sx) (hy : Rel M L t y sy) {r : TTerm .bool}
    (h : eqCode L t sx sy = .ok r) : r.raw.denote M = .bool (Ty.deq t x y) := by
  simp only [eqCode] at h
  obtain ⟨f, h1, h⟩ := bind_ok.1 h
  obtain ⟨tx, h2, h⟩ := bind_ok.1 h
  obtain ⟨ty, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact eqFn_ok t h1 x y tx ty ((rel_term (Code.sorted?_raw (need_ok.1 h2)) x).1 hx)
    ((rel_term (Code.sorted?_raw (need_ok.1 h3)) y).1 hy)

theorem lookup_rel {k w : Ty} {x : (Ty.table k w).den} {t : TTerm (L.sort (.table k w))} (hb : Rel M L (.table k w) x t) (key : k.den)
    (kt : TTerm (L.sort k)) (hkt : RelV L k key (kt.raw.denote M)) {hit : TTerm .bool} {found : TTerm (L.sort w)}
    (h : lookupCode L k w t kt = .ok (hit, found)) :
    hit.raw.denote M = .bool (lookupBy (Ty.deq k) key x.1).isSome ∧
      ∀ val, lookupBy (Ty.deq k) key x.1 = some val → RelV L w val (found.raw.denote M) := by
  simp only [lookupCode] at h
  obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨eq, h2, h⟩ := bind_ok.1 h
  obtain ⟨dv, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact lookupT_rel hb (eqFn_ok k h2) (eqFn_comparable k h2) h1 key kt hkt dv

theorem encodeBin_agrees {a b c : Ty} (op : BinOp a b c) (sx : Code L a) (sy : Code L b) (x : a.den) (y : b.den)
    (hx : Rel M L a x sx) (hy : Rel M L b y sy) (r : Code L c) (h : encodeBin L op sx sy = .ok r) :
    Rel M L c (op.eval x y) r := by
  cases op with
  | add => cases h; simp only [Rel, RelV, RelWith] at hx hy ⊢; simp [Term.denote, hx, hy, Val.toInt, BinOp.eval]
  | sub => cases h; simp only [Rel, RelV, RelWith] at hx hy ⊢; simp [Term.denote, hx, hy, Val.toInt, BinOp.eval]
  | mul => cases h; simp only [Rel, RelV, RelWith] at hx hy ⊢; simp [Term.denote, hx, hy, Val.toInt, BinOp.eval]
  | div => cases h; simp only [Rel, RelV, RelWith] at hx hy ⊢; exact tdivT_agrees sx sy x y hx hy
  | mod => cases h; simp only [Rel, RelV, RelWith] at hx hy ⊢; exact tmodT_agrees sx sy x y hx hy
  | lt =>
    cases h; simp only [Rel, RelV, RelWith] at hx hy; refine (rel_bool _ _).2 ?_
    simp only [TTerm.lt, Term.denote]; rw [hx, hy]; simp only [Val.toInt, BinOp.eval, intLt, toBool_ofBool]; congr 2
  | le =>
    cases h; simp only [Rel, RelV, RelWith] at hx hy; refine (rel_bool _ _).2 ?_
    simp only [TTerm.le, Term.denote]; rw [hx, hy]; simp only [Val.toInt, BinOp.eval, intLe, toBool_ofBool]; congr 2
  | gt =>
    cases h; simp only [Rel, RelV, RelWith] at hx hy; refine (rel_bool _ _).2 ?_
    simp only [TTerm.lt, Term.denote]; rw [hx, hy]; simp only [Val.toInt, BinOp.eval, intLt, toBool_ofBool]; congr 2
  | ge =>
    cases h; simp only [Rel, RelV, RelWith] at hx hy; refine (rel_bool _ _).2 ?_
    simp only [TTerm.le, Term.denote]; rw [hx, hy]; simp only [Val.toInt, BinOp.eval, intLe, toBool_ofBool]; congr 2
  | and =>
    cases h; replace hx := (rel_bool _ _).1 hx; replace hy := (rel_bool _ _).1 hy; refine (rel_bool _ _).2 ?_
    simp only [TTerm.and, Term.denote, hx, hy, Val.toBool, BinOp.eval, toBool_ofBool]
  | or =>
    cases h; replace hx := (rel_bool _ _).1 hx; replace hy := (rel_bool _ _).1 hy; refine (rel_bool _ _).2 ?_
    simp only [TTerm.or, Term.denote, hx, hy, Val.toBool, BinOp.eval, toBool_ofBool]
  | concat => cases h; simp only [Rel, RelV, RelWith] at hx hy ⊢; simp only [TTerm.cat, Term.denote, hx, hy, Val.toStr, BinOp.eval]; rfl
  | eq hc =>
    simp only [encodeBin] at h
    obtain ⟨e, h1, h⟩ := bind_ok.1 h
    cases h
    refine (rel_bool _ _).2 ?_
    simp only [BinOp.eval, toBool_ofBool]
    exact eqCode_rel hx hy h1
  | ne hc =>
    simp only [encodeBin] at h
    obtain ⟨e, h1, h⟩ := bind_ok.1 h
    cases h
    refine (rel_bool _ _).2 ?_
    simp only [TTerm.not, Term.denote, BinOp.eval, toBool_ofBool, eqCode_rel hx hy h1, Val.toBool]


end

end Tazuna.Smt
