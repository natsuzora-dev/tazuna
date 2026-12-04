import Tazuna.Smt.EncodeData

/-! Each built-in's code denotes what the built-in computes (`primCode_agrees`): `encode_agrees`'s case of a call. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {M : Model} {L : Layout}

/-! `bag.min_by` and `bag.max_by`. `pick` finds the winning key by a fold in list order; the encoding asks each slot
whether it beats all others. `pick_eq` shows the two agree, and that no order is involved. -/

theorem two_le_length {β : Type} {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [c] => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _ => simp

section Pick
variable {α : Type} (wins : Int → Int → Bool) (key : α → Int)

/-- Whether `y` beats every other item of `l`: it is the only item that does not lose to it. -/
def winsAll (l : List α) (y : α) : Bool := (l.filter fun z => !wins (key y) (key z)).length == 1

variable (hirr : ∀ a, wins a a = false) (htrans : ∀ a b c, wins a b = true → wins b c = true → wins a c = true)
include hirr htrans

omit htrans in
include htrans in
/-- The fold's key is one of the keys, and no key beats it. -/
theorem pick_best (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true) : (rest : List α) → (m : Int) →
    let r := rest.foldl (fun m y => if wins (key y) m then key y else m) m
    (r = m ∨ ∃ z ∈ rest, key z = r) ∧ wins m r = false ∧ ∀ z ∈ rest, wins (key z) r = false
  | [], m => ⟨.inl rfl, hirr m, by simp⟩
  | y :: rest, m => by
    obtain ⟨h1, h2, h3⟩ := pick_best htot rest (if wins (key y) m then key y else m)
    simp only [List.foldl_cons]
    generalize List.foldl _ _ rest = r at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h | ⟨z, hz, e⟩
      · by_cases hw : wins (key y) m = true
        · simp only [hw, ite_true] at h; exact .inr ⟨y, by simp, h.symm⟩
        · simp only [hw, Bool.false_eq_true, ite_false] at h; exact .inl h
      · exact .inr ⟨z, by simp [hz], e⟩
    · by_cases hw : wins (key y) m = true
      · simp only [hw, ite_true] at h2
        cases e : wins m r
        · rfl
        · exact absurd (htrans _ _ _ hw e) (by simp [h2])
      · simp only [hw, Bool.false_eq_true, ite_false] at h2; exact h2
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · by_cases hw : wins (key z) m = true
        · simp only [hw, ite_true] at h2; exact h2
        · simp only [hw, Bool.false_eq_true, ite_false] at h2
          cases e : wins (key z) r
          · rfl
          · exfalso
            by_cases hrm : r = m
            · rw [hrm] at e; exact hw e
            · rcases htot r m hrm with h | h
              · exact hw (htrans _ _ _ e h)
              · rw [h2] at h; cases h
      · exact h3 z hz

/-- `pick` is the first item that beats all others, an error saying whether the bag had items when none does. -/
theorem pick_eq (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true) (l : List α) :
    Builtin.pick wins key l = match l.find? (winsAll wins key l) with
      | some w => .ok w
      | none => .error (if l.isEmpty then .empty else .tie) := by
  match l with
  | [] => rfl
  | x :: rest =>
    obtain ⟨h1, h2, h3⟩ := pick_best wins key hirr htrans htot rest (key x)
    generalize hb : rest.foldl (fun m y => if wins (key y) m then key y else m) (key x) = best at h1 h2 h3
    have B1 : ∃ z ∈ x :: rest, key z = best := by
      rcases h1 with h | ⟨z, hz, e⟩
      · exact ⟨x, by simp, h.symm⟩
      · exact ⟨z, by simp [hz], e⟩
    have B2 : ∀ z ∈ x :: rest, wins (key z) best = false := by
      intro z hz; rcases List.mem_cons.1 hz with rfl | hz
      · exact h2
      · exact h3 z hz
    let F := (x :: rest).filter (key · == best)
    have hA : ∀ y ∈ x :: rest, winsAll wins key (x :: rest) y = true → key y = best := by
      intro y hy hw
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨z, hz, ez⟩ := B1
      have : 2 ≤ ((x :: rest).filter fun z => !wins (key y) (key z)).length :=
        two_le_length (List.mem_filter.2 ⟨hy, by simp [hirr]⟩) (List.mem_filter.2 ⟨hz, by simp [ez, B2 y hy]⟩)
          (fun e => hne (e ▸ ez))
      simp only [winsAll, beq_iff_eq] at hw; omega
    have hB : ∀ y, key y = best → ((x :: rest).filter fun z => !wins (key y) (key z)) = F := by
      intro y ey
      refine List.filter_congr fun z hz => ?_
      rw [ey]
      by_cases e : key z = best
      · simp [e, hirr]
      · have := B2 z hz
        rcases htot best (key z) (Ne.symm e) with h | h
        · simp [h, e]
        · rw [this] at h; cases h
    have hW : ∀ y ∈ x :: rest, winsAll wins key (x :: rest) y = true ↔ key y = best ∧ F.length = 1 := by
      intro y hy
      constructor
      · intro hw
        have ey := hA y hy hw
        refine ⟨ey, ?_⟩
        simp only [winsAll, beq_iff_eq, hB y ey] at hw; exact hw
      · intro ⟨ey, hl⟩
        simp only [winsAll, beq_iff_eq, hB y ey]; exact hl
    simp only [Builtin.pick]
    rw [hb]
    split
    · rename_i w hF
      have hw : w ∈ F := by show w ∈ List.filter _ _; rw [hF]; simp
      obtain ⟨hwl, ew⟩ := List.mem_filter.1 hw
      simp only [beq_iff_eq] at ew
      cases hf : (x :: rest).find? (winsAll wins key (x :: rest)) with
      | none =>
        exact absurd ((hW w hwl).2 ⟨ew, by simp [F, hF]⟩) (by simp [List.find?_eq_none.1 hf w hwl])
      | some y =>
        have hyl := List.mem_of_find?_eq_some hf
        have ey := ((hW y hyl).1 (List.find?_some hf)).1
        have : y ∈ List.filter (key · == best) (x :: rest) := List.mem_filter.2 ⟨hyl, by simp [ey]⟩
        rw [hF] at this
        simp at this; subst this; rfl
    · rename_i hF
      have hl : F.length ≠ 1 := by
        intro h1
        match hF' : F, h1 with
        | [w], _ => exact hF w hF'
      have hf : (x :: rest).find? (winsAll wins key (x :: rest)) = none :=
        List.find?_eq_none.2 fun y hy hw => hl ((hW y hy).1 hw).2
      rw [hf]; rfl

/-- No two items of a list both beat all others. -/
theorem winners_unique (l : List α) : l.Pairwise fun a b => ¬(winsAll wins key l a = true ∧ winsAll wins key l b = true) := by
  refine List.pairwise_iff_forall_sublist.2 fun {a b} hs ⟨ha, hb⟩ => ?_
  have beat : ∀ u v, [u, v].Sublist l → winsAll wins key l u = true → wins (key u) (key v) = true := by
    intro u v huv hu
    cases e : wins (key u) (key v)
    · have := (huv.filter fun z => !wins (key u) (key z)).length_le
      simp only [List.filter_cons, hirr, e, Bool.not_false, ite_true, List.filter_nil, List.length_cons, List.length_nil] at this
      simp only [winsAll, beq_iff_eq] at hu; omega
    · rfl
  have hab := beat a b hs ha
  have hba : wins (key b) (key a) = true := by
    cases e : wins (key b) (key a)
    · have := (hs.filter fun z => !wins (key b) (key z)).length_le
      simp only [List.filter_cons, hirr, e, Bool.not_false, ite_true, List.filter_nil, List.length_cons, List.length_nil] at this
      simp only [winsAll, beq_iff_eq] at hb; omega
    · rfl
  have := htrans _ _ _ hab hba
  rw [hirr] at this; cases this

end Pick

/-- `bag.min_by` and `bag.max_by` on slots: the winning slot's item, or `Tie` or `Empty`, as `pick` gives. -/
theorem pickCode_rel (lt : TTerm .int → TTerm .int → TTerm .bool) (wins : Int → Int → Bool)
    (hlt : ∀ (ta tb : TTerm .int) (a b : Int), ta.raw.denote M = .int a → tb.raw.denote M = .int b →
      (lt ta tb).raw.denote M = .bool (wins a b))
    (hirr : ∀ a, wins a a = false) (htrans : ∀ a b c, wins a b = true → wins b c = true → wins a c = true)
    (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true)
    {a : Ty} {xs : (Ty.bag a).den} {b : TTerm (L.sort (.bag a))} (hb : Rel M L (.bag a) xs b) {f : (Ty.fn [a] .int).den}
    {sf : Code L (.fn [a] .int)} (hf : Rel M L _ f sf) {r : TTerm (L.sort (Ty.result a Ty.pickError))} {c : TTerm .bool} (h : pickCode L lt a b sf = .ok (r, c))
    (hc : Holds M c) :
    RelV L (Ty.result a Ty.pickError) (Ty.ofPick (Builtin.pick wins (fun x => f (x, ())) xs)) (r.raw.denote M) := by
  simp only [pickCode] at h
  obtain ⟨⟨d, n, dt⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨R, h2, h⟩ := bind_ok.1 h
  obtain ⟨dv, h3, h⟩ := bind_ok.1 h
  obtain ⟨foundT, h4, h⟩ := bind_ok.1 h
  obtain ⟨tieI, h5, h⟩ := bind_ok.1 h
  obtain ⟨tieT, h6, h⟩ := bind_ok.1 h
  obtain ⟨emI, h7, h⟩ := bind_ok.1 h
  obtain ⟨emT, h8, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  dsimp only [TTerm.raw, TTerm.raws_eq] at h4 ⊢
  let key : a.den → Int := fun x => f (x, ())
  obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
  have hk : AlignedV M (EBag L a) (fun y v => v = .int (key y)) _ _ sv ys :=
    slotTerms_aligned (r := .int) hf (fun y => (y, ())) eBag_rels hS hh h2 hc
  have hks : AlignedV M (EBag L a) (fun y v => v = .int (key y)) (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] b)
      (R.map fun r => TTerm.share (s := .int) r.1) sv ys := by
    have := alignedV_mapq (V' := fun y v => v = .int (key y)) TTerm.share
      (fun y q hq => by rw [TTerm.raw_share, Term.denote_share]; exact hq) hk
    rwa [List.map_map] at this
  generalize slotsOf (L.dtOf (.bag a)) dt n [L.sort a] b = S at hS hks h4 ⊢
  generalize R.map (fun r => TTerm.share (s := .int) r.1) = ks at hks h4 ⊢
  have hws : Aligned M (EBag L a) (winsAll wins key ys) S
      (ks.map fun k => TTerm.share (.eq (countT S (ks.map fun k' => .not (lt k k'))) (.int 1))) sv ys := by
    refine alignedV_mapq _ (fun y k hy => ?_) hks
    have hin : Aligned M (EBag L a) (fun z => !wins (key y) (key z)) S (ks.map fun k' => .not (lt k k')) sv ys :=
      alignedV_mapq _ (fun z k' hz => by
        show Val.bool (!(Term.denote M (lt k k').raw).toBool) = _
        rw [hlt k k' _ _ hy hz]; rfl) hks
    simp only [TTerm.raw_share, TTerm.raw, Term.denote_share, Term.denote, countT_den hin]
    show Val.bool (Val.beq _ _) = _
    simp only [Val.beq, winsAll]
    congr 1
    cases e : (List.filter (fun z => !wins (key y) (key z)) ys).length == 1 <;> simp_all; omega
  have hany := anySlotT_den hws
  have hne : (anySlotT S (S.map fun _ => .bool true)).raw.denote M = .bool (ys.any fun _ => true) :=
    anySlotT_den (aligned_map (V := fun _ v => v = .bool true) (fun _ => .bool true) (fun _ _ _ => rfl) hS hh)
  have hW : winsAll wins key xs = winsAll wins key ys := funext fun y => by
    simp only [winsAll, (hperm.filter _).length_eq]
  have hfind : xs.find? (winsAll wins key ys) = ys.find? (winsAll wins key ys) := by
    refine find_perm hperm.symm ?_
    have := winners_unique wins key hirr htrans xs
    rwa [hW] at this
  show RelV L _ (Ty.ofPick (Builtin.pick wins key xs)) _
  rw [pick_eq wins key hirr htrans htot xs, hW, hfind]
  simp only [Term.denote, hany, Val.toBool]
  cases hy : ys.find? (winsAll wins key ys) with
  | some y =>
    have : ys.any (winsAll wins key ys) = true := List.any_eq_true.2 ⟨y, List.mem_of_find?_eq_some hy, List.find?_some hy⟩
    simp only [this, ite_true]
    have hitem := pick_aligned (fun (xs : SlotItems [L.sort a]) => xs.1) (fun y v => RelV L a y v) (fun y xs he => by
      obtain ⟨z, hz, hyz⟩ := he
      obtain ⟨t, ⟨⟩⟩ := xs
      change Term.denotes M [t.raw] = _ at hz
      simp only [Term.denotes, List.cons.injEq] at hz; simpa [hz.1] using hyz) dv hws y hy
    exact ctorOf_rel (vs := [[a], [Ty.pickError]]) ⟨0, by simp⟩ _ foundT h4 (y, ()) ⟨_, _, rfl, hitem, rfl⟩
  | none =>
    have : ys.any (winsAll wins key ys) = false := by
      cases e : ys.any (winsAll wins key ys)
      · rfl
      · obtain ⟨y, hy', hw⟩ := List.any_eq_true.1 e
        exact absurd hw (by simp [List.find?_eq_none.1 hy y hy'])
    simp only [this, Bool.false_eq_true, ite_false, hne]
    have hemp : xs.isEmpty = ys.isEmpty := by
      have := hperm.length_eq
      cases xs <;> cases ys <;> simp_all
    rw [hemp]
    cases ys with
    | nil =>
      simp only [List.any_nil, Bool.false_eq_true, ite_false, List.isEmpty_nil]
      exact ctorOf_rel (vs := [[a], [Ty.pickError]]) ⟨1, by simp⟩ _ emT h8 (Alts.inj ⟨0, by simp⟩ (), ())
        ⟨_, _, rfl, ctorOf_rel (vs := [[], []]) ⟨0, by simp⟩ [] emI h7 () rfl, rfl⟩
    | cons y ys =>
      simp only [List.any_cons, Bool.true_or, ite_true, List.isEmpty_cons]
      exact ctorOf_rel (vs := [[a], [Ty.pickError]]) ⟨1, by simp⟩ _ tieT h6 (Alts.inj ⟨1, by simp⟩ (), ())
        ⟨_, _, rfl, ctorOf_rel (vs := [[], []]) ⟨1, by simp⟩ [] tieI h5 () rfl, rfl⟩

/-- Each built-in's code relates to its meaning. -/
theorem Ty.eq_of_same {a b : Ty} (h : (Ty.same a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, _⟩ := Option.isSome_iff_exists.1 h; exact e

theorem Ty.eq_of_sames {a b : List Ty} (h : (Ty.sames a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, _⟩ := Option.isSome_iff_exists.1 h; exact e

theorem _root_.Tazuna.Ir.SiteKey.eq_of_same {a b : SiteKey} (h : a.same b = true) : a = b := by
  obtain ⟨s, Γ⟩ := a; obtain ⟨s', Γ'⟩ := b
  simp only [SiteKey.same, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, Ty.eq_of_sames h.2]

theorem optSame_eq {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    {a b : Option α} → optSame f a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by rw [hf _ _ h]
  | none, some _, h | some _, none, h => by simp [optSame] at h

theorem EffectKey.eq_of_same {a b : EffectKey} (h : a.same b = true) : a = b := by
  obtain ⟨e, n, i, o, j, en, an⟩ := a; obtain ⟨e', n', i', o', j', en', an'⟩ := b
  simp only [EffectKey.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨he, hn⟩, hi⟩, ho⟩, hj⟩, hen⟩, han⟩ := h
  obtain rfl := Ty.eq_of_same he; obtain rfl := Ty.eq_of_same hi; obtain rfl := Ty.eq_of_same ho
  obtain rfl := optSame_eq (fun _ _ => Ty.eq_of_same) hj; obtain rfl := SiteKey.eq_of_same han; subst hn
  have hen := optSame_eq (fun _ _ => SiteKey.eq_of_same) hen
  cases en <;> cases en' <;> cases hen <;> rfl

/-- An effect's code is its kind's variant, with the input and the captured values' tuples as its fields. -/
theorem effectT_ok {key : EffectKey} {it : TTerm (L.sort key.input)} {ens ans : List (Σ s, TTerm s)} {t : TTerm (L.sort (.dsl .effect [key.event]))}
    (h : effectT L key it ens ans = .ok t) :
    ∃ d n k de da, L.find? (.dsl .effect [key.event]) = some (d, n) ∧ (L.effectsOf key.event)[k]? = some key ∧
      (∃ m, L.find? (.tuple key.ensures.keyΓ) = some (de, m)) ∧
      (∃ m, L.find? (.tuple key.answer.Γ) = some (da, m)) ∧ ∃ h : L.find? (.dsl .effect [key.event]) = some (d, n),
      t = TTerm.ofFound h (.ctor d k [⟨_, it⟩, ⟨_, .ctor de 0 ens⟩, ⟨_, .ctor da 0 ans⟩]) := by
  simp only [effectT] at h
  obtain ⟨⟨d, n, h1⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨k, h2, h⟩ := bind_ok.1 h
  obtain ⟨de, h3, h⟩ := bind_ok.1 h
  obtain ⟨da, h4, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  obtain ⟨hk, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (need_ok.1 h2)
  refine ⟨d, n, k, de, da, h1, ?_, tupleD_ok h3, tupleD_ok h4, h1, rfl⟩
  rw [List.getElem?_eq_getElem hk, EffectKey.eq_of_same hsame]

theorem _root_.Tazuna.Ir.OwnKey.eq_of_same : {a b : OwnKey} → a.same b = true → a = b
  | .command .., .command .., h | .query .., .query .., h => by
    simp only [OwnKey.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨he, hn⟩, hc⟩, hi⟩, hj⟩, ha⟩ := h
    rw [Ty.eq_of_same he, hn, Ty.eq_of_same hc, Ty.eq_of_same hi, Ty.eq_of_same hj, SiteKey.eq_of_same ha]
  | .command .., .query .., h | .query .., .command .., h => by simp [OwnKey.same] at h

/-- An own effect's code is its kind's variant after the request kinds', with the input and the captured values'
tuple as its fields. -/
theorem ownT_ok {key : OwnKey} {it : TTerm (L.sort key.input)} {ans : List (Σ s, TTerm s)} {t : TTerm (L.sort (.dsl .effect [key.event]))}
    (h : ownT L key it ans = .ok t) :
    ∃ d n k da, L.find? (.dsl .effect [key.event]) = some (d, n) ∧ (L.ownsOf key.event)[k]? = some key ∧
      (∃ m, L.find? (.tuple key.answer.Γ) = some (da, m)) ∧
      ∃ h : L.find? (.dsl .effect [key.event]) = some (d, n),
      t = TTerm.ofFound h (.ctor d ((L.effectsOf key.event).length + k) [⟨_, it⟩, ⟨_, .ctor da 0 ans⟩]) := by
  simp only [ownT] at h
  obtain ⟨⟨d, n, h1⟩, -, h⟩ := bind_ok.1 h
  obtain ⟨k, h2, h⟩ := bind_ok.1 h
  obtain ⟨da, h3, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  obtain ⟨hk, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (need_ok.1 h2)
  refine ⟨d, n, k, da, h1, ?_, tupleD_ok h3, h1, rfl⟩
  rw [List.getElem?_eq_getElem hk, OwnKey.eq_of_same hsame]

theorem primCode_agrees (p : Prim) (args : List Ty) (hp : p.ok args = true) (s : Code L (p.ty.inst args))
    (h : primCode L p args hp = .ok s) : Rel M L (p.ty.inst args) (p.den args hp) s := by
  cases p
  case length =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨sx, ()⟩ ⟨hx, _⟩ r c hr _
    cases hr
    change Rel M L .str x sx at hx
    show Rel M L .int _ (TTerm.len sx)
    simp only [Rel, RelV, RelWith] at hx ⊢
    simp [Term.denote, hx, Val.toStr]; rfl
  case dateAddDays =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L (.point .day) x sx at hx
    change Rel M L .int y sy at hy
    show Rel M L (.point .day) _ (TTerm.add sx sy)
    simp only [Rel, RelV, RelWith] at hx hy ⊢
    simp [Term.denote, hx, hy, Val.toInt]; rfl
  case dateDaysBetween =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L (.point .day) x sx at hx
    change Rel M L (.point .day) y sy at hy
    show Rel M L .int _ (TTerm.sub sy sx)
    simp only [Rel, RelV, RelWith] at hx hy ⊢
    simp [Term.denote, hx, hy, Val.toInt]; rfl
  case dateFromEpochDay | durationMilliseconds | durationToMilliseconds =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨sx, ()⟩ ⟨hx, _⟩ r c hr _
    cases hr
    exact hx
  case durationSeconds =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨sx, ()⟩ ⟨hx, _⟩ r c hr _
    cases hr
    change Rel M L .int x sx at hx
    change Rel M L .int (@HMul.hMul Int Int Int _ x 1000) (TTerm.scale sx 1000)
    simp only [Rel, RelV, RelWith] at hx ⊢
    erw [TTerm.raw_scale]
    exact (Term.denote_scale M (TTerm.raw sx) _).trans (by rw [show Term.denote M (TTerm.raw sx) = _ from hx]; rfl)
  case durationMinutes =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨sx, ()⟩ ⟨hx, _⟩ r c hr _
    cases hr
    change Rel M L .int x sx at hx
    change Rel M L .int (@HMul.hMul Int Int Int _ x 60000) (TTerm.scale sx 60000)
    simp only [Rel, RelV, RelWith] at hx ⊢
    erw [TTerm.raw_scale]
    exact (Term.denote_scale M (TTerm.raw sx) _).trans (by rw [show Term.denote M (TTerm.raw sx) = _ from hx]; rfl)
  case durationHours =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨sx, ()⟩ ⟨hx, _⟩ r c hr _
    cases hr
    change Rel M L .int x sx at hx
    change Rel M L .int (@HMul.hMul Int Int Int _ x 3600000) (TTerm.scale sx 3600000)
    simp only [Rel, RelV, RelWith] at hx ⊢
    erw [TTerm.raw_scale]
    exact (Term.denote_scale M (TTerm.raw sx) _).trans (by rw [show Term.denote M (TTerm.raw sx) = _ from hx]; rfl)
  case durationAdd =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L .span x sx at hx
    change Rel M L .span y sy at hy
    show Rel M L .span _ (TTerm.add sx sy)
    simp only [Rel, RelV, RelWith] at hx hy ⊢
    simp [Term.denote, hx, hy, Val.toInt]; rfl
  case instantAdd =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L (.point .ms) x sx at hx
    change Rel M L .int y sy at hy
    show Rel M L (.point .ms) _ (TTerm.add sx sy)
    simp only [Rel, RelV, RelWith] at hx hy ⊢
    simp [Term.denote, hx, hy, Val.toInt]; rfl
  case instantDiff =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L (.point .ms) x sx at hx
    change Rel M L (.point .ms) y sy at hy
    show Rel M L .int _ (TTerm.sub sy sx)
    simp only [Rel, RelV, RelWith] at hx hy ⊢
    simp [Term.denote, hx, hy, Val.toInt]; rfl
  case instantIsBefore =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L (.point .ms) x sx at hx
    change Rel M L (.point .ms) y sy at hy
    simp only [Rel, RelV, RelWith] at hx hy
    refine (rel_bool _ _).2 ?_
    simp only [TTerm.raw, Term.denote]; rw [hx, hy]; simp only [Val.toInt, toBool_ofBool, Prim.den]; rfl
  case instantIsAfter =>
    simp only [primCode] at h; cases h
    intro ⟨x, y, ()⟩ ⟨sx, sy, ()⟩ ⟨hx, hy, _⟩ r c hr _
    cases hr
    change Rel M L (.point .ms) x sx at hx
    change Rel M L (.point .ms) y sy at hy
    simp only [Rel, RelV, RelWith] at hx hy
    refine (rel_bool _ _).2 ?_
    simp only [TTerm.raw, Term.denote]; rw [hx, hy]; simp only [Val.toInt, toBool_ofBool, Prim.den]; rfl
  case require =>
    simp only [primCode] at h; cases h
    intro ⟨b, rej, next, ()⟩ ⟨sb, srej, snext, ()⟩ ⟨hb, hrej, hnext, _⟩ r c hr hc
    obtain ⟨⟨v, c1⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨t, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨err, h3, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    have hb' := (rel_bool _ _).1 hb
    have hv := hnext () () trivial v c1 h1
    have he := ctorOf_rel (M := M) (vs := [[_], [_]]) ⟨1, by simp⟩ [⟨_, t⟩] err h3 (rej, ())
      ⟨_, _, rfl, (rel_term (Code.sorted?_raw (need_ok.1 h2)) _).1 hrej, rfl⟩
    show RelV L (.adt 2 [_, _] [[_], [_]]) (if Ty.toBool b then next () else Ty.error rej)
      (Term.denote M (Term.ite (TTerm.raw sb) (TTerm.raw v) (TTerm.raw err)))
    simp only [Holds, TTerm.raw, tt, Term.denote, hb', Val.toBool] at hc ⊢
    by_cases hbt : Ty.toBool b = true
    · simp only [hbt, ite_true] at hc ⊢
      exact hv hc
    · simp only [hbt, Bool.false_eq_true, ite_false] at hc ⊢
      exact he
  case tableGet =>
    simp only [primCode] at h; cases h
    intro ⟨tb, key, ()⟩ ⟨st, sk, ()⟩ ⟨ht, hk, _⟩ r c hr _
    obtain ⟨kt, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨hit, found⟩, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨tok, h3, hr⟩ := bind_ok.1 hr
    obtain ⟨tnil, h4, hr⟩ := bind_ok.1 hr
    obtain ⟨terr, h5, hr⟩ := map_ok.1 hr
    cases hr
    obtain ⟨hhit, hval⟩ := lookup_rel ht key kt ((rel_term (Code.sorted?_raw (need_ok.1 h1)) _).1 hk) h2
    change RelV L (.adt 2 [_, _] [[_], [_]]) (match lookupBy (Ty.deq _) key tb.1 with
      | some v => Ty.ok v
      | none => Ty.error (e := Ty.nil) (.inl ())) ((Term.ite hit.raw (TTerm.raw tok) (TTerm.raw terr)).denote M)
    cases hl : lookupBy (Ty.deq _) key tb.1 with
    | none =>
      simp only [hl, Option.isSome_none] at hhit
      simp only [Term.denote, hhit, Val.toBool, Bool.false_eq_true, ite_false]
      exact ctorOf_rel (M := M) (vs := [[_], [_]]) ⟨1, by simp⟩ [⟨_, tnil⟩] terr h5 (.inl (), ())
        ⟨_, _, rfl, ctorOf_rel (M := M) (vs := [[]]) ⟨0, by simp⟩ [] tnil h4 () rfl, rfl⟩
    | some val =>
      simp only [hl, Option.isSome_some] at hhit
      simp only [Term.denote, hhit, Val.toBool, ite_true]
      exact ctorOf_rel (M := M) (vs := [[_], [_]]) ⟨0, by simp⟩ [⟨_, found⟩] tok h3 (val, ())
        ⟨_, _, rfl, hval val hl, rfl⟩
  case tableLookup =>
    simp only [primCode] at h; cases h
    intro ⟨tb, key, rej, next, ()⟩ ⟨st, sk, srej, snext, ()⟩ ⟨ht, hk, hrej, hnext, _⟩ r c hr hc
    obtain ⟨kt, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨hit, found⟩, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨fc, h3, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨v, c1⟩, h4, hr⟩ := bind_ok.1 hr
    obtain ⟨rt, h5, hr⟩ := bind_ok.1 hr
    obtain ⟨err, h6, hr⟩ := map_ok.1 hr
    cases hr
    obtain ⟨hhit, hval⟩ := lookup_rel ht key kt ((rel_term (Code.sorted?_raw (need_ok.1 h1)) _).1 hk) h2
    change RelV L (.adt 2 [_, _] [[_], [_]]) (match lookupBy (Ty.deq _) key tb.1 with
      | some v => next (v, ())
      | none => Ty.error rej) ((Term.ite hit.raw (TTerm.raw v) (TTerm.raw err)).denote M)
    cases hl : lookupBy (Ty.deq _) key tb.1 with
    | none =>
      simp only [hl, Option.isSome_none] at hhit
      simp only [Term.denote, hhit, Val.toBool, Bool.false_eq_true, ite_false]
      exact ctorOf_rel (M := M) (vs := [[_], [_]]) ⟨1, by simp⟩ [⟨_, rt⟩] err h6 (rej, ())
        ⟨_, _, rfl, (rel_term (Code.sorted?_raw (need_ok.1 h5)) _).1 hrej, rfl⟩
    | some val =>
      simp only [hl, Option.isSome_some] at hhit
      simp only [Holds, TTerm.raw, tt, Term.denote, hhit, Val.toBool, ite_true] at hc ⊢
      exact hnext (val, ()) (fc, ()) ⟨(rel_ofSorted? ((need_ok.1 h3)) _).2 (hval val hl), trivial⟩ v c1 h4 hc
  case bagSize =>
    simp only [primCode] at h; cases h
    intro ⟨xs, ()⟩ ⟨b, ()⟩ ⟨hb, _⟩ r c hr _
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    show Rel M L .int (xs.length : Int) (sizeT (slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort _] b))
    simp only [Rel, RelV, RelWith, sizeT_den hS, ← holds2_length hh, hperm.length_eq]
  case bagFilter =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, hl, hw, hperm, hh⟩ := bag_view hb h1
    have ha := slotPreds_aligned hf (fun y => (y, ())) eBag_rels hS hh h2 hc
    obtain ⟨sv', hS', hh', hsnd⟩ := filterSlots_den ha
    have hl' : sv'.length = n := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 1 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    exact bag_mk h1 hS' hl' hw' (hperm.filter _) hh'
  case bagCount =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    have ha := slotPreds_aligned hf (fun y => (y, ())) eBag_rels hS hh h2 hc
    show RelV L .int _ _
    simp only [RelV, RelWith]
    refine (countT_den ha).trans ?_
    simp only [(hperm.filter _).length_eq]
    rfl
  case bagSum =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    have ha : AlignedV M (EBag L _) (fun y v => v = .int (f (y, ()))) _ _ sv ys :=
      slotTerms_aligned (r := .int) hf (fun y => (y, ())) eBag_rels hS hh h2 hc
    show RelV L .int _ _
    simp only [RelV, RelWith]
    refine (sumSlotT_den ha).trans ?_
    simp only [Prim.den, Builtin.sumBy, foldl_add, Int.zero_add]
    exact congrArg Val.int (sum_perm (hperm.map (fun y => f (y, ()))))
  case bagMap =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨r', c'⟩, h3, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨hg, hc'⟩ := (holds_andT _ _).1 hc
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    have ha := slotTerms_aligned hf (fun y => (y, ())) eBag_rels hS hh h2 hg
    obtain ⟨sv1, hS1, -, hw1, hh1⟩ := mapSlots_den (E' := EBag L _) (ss := [L.sort ((Ty.param 0).inst args)]) (ss' := [L.sort ((Ty.param 1).inst args)]) (fun y => f (y, ()))
      (fun _ q => (q, ()))
      (fun _ _ _ _ hq => ⟨_, rfl, hq⟩) ha
    obtain ⟨d', n', dt', S', sv', ys', h4, rfl, hS', hl', hw', hp', hh'⟩ := collOf_rel h3 hS1 hw1 hh1 hc'
    exact bag_mk h4 hS' hl' hw' (hp'.trans (hperm.map _)) hh'
  case tableMap =>
    simp only [primCode] at h; cases h
    intro ⟨x, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨r', c'⟩, h3, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨hg, hc'⟩ := (holds_andT _ _).1 hc
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    have ha := slotTerms_aligned hf (fun e => (e.1, e.2, ())) eTab_rels hS hh h2 hg
    obtain ⟨sv1, hS1, -, hw1, hh1⟩ := mapSlots_den (E' := ETab L _ _) (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 2).inst args)]) (fun e => (e.1, f (e.1, e.2, ())))
      (fun xs q => (xs.1, q, ())) (fun e xs q he hq => by
        obtain ⟨zk, zv, hxs, hzk, -⟩ := he
        obtain ⟨tk, tv, ⟨⟩⟩ := xs
        change Term.denotes M [tk.raw, tv.raw] = _ at hxs
        simp only [Term.denotes, List.cons.injEq] at hxs
        exact ⟨zk, _, by simp [Term.denotes, hxs.1], hzk, hq⟩) ha
    obtain ⟨d', n', dt', S', sv', ys', h4, rfl, hS', hl', hw', hp', hh'⟩ := collOf_rel h3 hS1 hw1 hh1 hc'
    exact table_mk h4 hS' hl' hw' (hp'.trans (hperm.map _)) hh'
  case tableKeys =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨b, ()⟩ ⟨hb, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    have ha : AlignedV M (ETab L _ _) (fun _ _ => True) _ _ sv ys :=
      aligned_map (fun _ => TTerm.bool true) (fun _ _ _ => trivial) hS hh
    obtain ⟨sv1, hS1, -, hw1, hh1⟩ := mapSlots_den (E' := EBag L _) (fun e => e.1)
      (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort ((Ty.param 0).inst args)]) (fun xs _ => (xs.1, ()))
      (fun e xs q he _ => by
        obtain ⟨zk, zv, hxs, hzk, -⟩ := he
        obtain ⟨tk, tv, ⟨⟩⟩ := xs
        change Term.denotes M [tk.raw, tv.raw] = _ at hxs
        simp only [Term.denotes, List.cons.injEq] at hxs
        exact ⟨zk, by simp [Term.denotes, hxs.1], hzk⟩) ha
    obtain ⟨d', n', dt', S', sv', ys', h4, rfl, hS', hl', hw', hp', hh'⟩ := collOf_rel hr hS1 hw1 hh1 hc
    exact bag_mk h4 hS' hl' hw' (hp'.trans (hperm.map _)) hh'
  case tableValues =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨b, ()⟩ ⟨hb, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    have ha : AlignedV M (ETab L _ _) (fun _ _ => True) _ _ sv ys :=
      aligned_map (fun _ => TTerm.bool true) (fun _ _ _ => trivial) hS hh
    obtain ⟨sv1, hS1, -, hw1, hh1⟩ := mapSlots_den (E' := EBag L _) (fun e => e.2)
      (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort ((Ty.param 1).inst args)]) (fun xs _ => (xs.2.1, ()))
      (fun e xs q he _ => by
        obtain ⟨zk, zv, hxs, -, hzv⟩ := he
        obtain ⟨tk, tv, ⟨⟩⟩ := xs
        change Term.denotes M [tk.raw, tv.raw] = _ at hxs
        simp only [Term.denotes, List.cons.injEq] at hxs
        exact ⟨zv, by simp [Term.denotes, hxs.2.1], hzv⟩) ha
    obtain ⟨d', n', dt', S', sv', ys', h4, rfl, hS', hl', hw', hp', hh'⟩ := collOf_rel hr hS1 hw1 hh1 hc
    exact bag_mk h4 hS' hl' hw' (hp'.trans (hperm.map _)) hh'
  case bagMinBy =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    exact pickCode_rel (fun k k' => .lt k k') (fun a b => decide (a < b))
      (fun ta tb a b ha hb => by simp [Term.denote, ha, hb, Val.toInt])
      (fun a => by simp) (fun a b c => by simp; omega) (fun a b h => by simp; omega) hb hf hr hc
  case bagMaxBy =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    exact pickCode_rel (fun k k' => .lt k' k) (fun a b => decide (a > b))
      (fun ta tb a b ha hb => by simp [Term.denote, ha, hb, Val.toInt])
      (fun a => by simp) (fun a b c => by simp; omega) (fun a b h => by simp; omega) hb hf hr hc
  case bagAny =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    have ha := slotPreds_aligned hf (fun y => (y, ())) eBag_rels hS hh h2 hc
    refine (rel_bool _ _).2 ?_
    refine (anySlotT_den ha).trans ?_
    rw [hperm.any_eq]
    simp only [Prim.den, toBool_ofBool]
  case bagAll =>
    simp only [primCode] at h; cases h
    intro ⟨xs, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    have ha := slotPreds_aligned hf (fun y => (y, ())) eBag_rels hS hh h2 hc
    refine (rel_bool _ _).2 ?_
    refine (allSlotT_den ha).trans ?_
    rw [hperm.all_eq]
    simp only [Prim.den, toBool_ofBool]
  case tableSize =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨b, ()⟩ ⟨hb, _⟩ r c hr _
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    show Rel M L .int (x.1.length : Int) (sizeT (slotsOf (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt n [L.sort _, L.sort _] b))
    simp only [Rel, RelV, RelWith, sizeT_den hS, ← holds2_length hh, hperm.length_eq]
  case tableFilter =>
    simp only [primCode] at h; cases h
    intro ⟨x, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, hl, hw, hperm, hh⟩ := table_view hb h1
    have ha := slotPreds_aligned hf (fun e => (e.1, e.2, ())) eTab_rels hS hh h2 hc
    obtain ⟨sv', hS', hh', hsnd⟩ := filterSlots_den ha
    have hl' : sv'.length = n := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    exact table_mk h1 hS' hl' hw' (hperm.filter _) hh'
  case tableCount =>
    simp only [primCode] at h; cases h
    intro ⟨x, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    have ha := slotPreds_aligned hf (fun e => (e.1, e.2, ())) eTab_rels hS hh h2 hc
    show RelV L .int _ _
    simp only [RelV, RelWith]
    refine (countT_den ha).trans ?_
    simp only [(hperm.filter _).length_eq]
    rfl
  case tableAny =>
    simp only [primCode] at h; cases h
    intro ⟨x, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    have ha := slotPreds_aligned hf (fun e => (e.1, e.2, ())) eTab_rels hS hh h2 hc
    refine (rel_bool _ _).2 ?_
    refine (anySlotT_den ha).trans ?_
    rw [hperm.any_eq]
    simp only [Prim.den, toBool_ofBool]
  case tableAll =>
    simp only [primCode] at h; cases h
    intro ⟨x, f, ()⟩ ⟨b, sf, ()⟩ ⟨hb, hf, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨R, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view hb h1
    have ha := slotPreds_aligned hf (fun e => (e.1, e.2, ())) eTab_rels hS hh h2 hc
    refine (rel_bool _ _).2 ?_
    refine (allSlotT_den ha).trans ?_
    rw [hperm.all_eq]
    simp only [Prim.den, toBool_ofBool]
  case bagInsert =>
    simp only [primCode] at h; cases h
    intro ⟨xs, x, ()⟩ ⟨b, sx, ()⟩ ⟨hb, hx, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨xt, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, hl, hw, hperm, hh⟩ := bag_view hb h1
    have hxt := (rel_term (Code.sorted?_raw (need_ok.1 h2)) x).1 hx
    obtain ⟨sv', ys', hS', hl', hw', hperm', hh'⟩ :=
      insert_rel hS hw hh (xt, ()) x ⟨_, rfl, hxt⟩ rfl hc
    exact bag_mk h1 hS' (hl'.trans hl) hw' (hperm'.trans (hperm.cons x)) hh'
  case tableNew =>
    simp only [primCode] at h; cases h
    intro ⟨⟩ ⟨⟩ _ r c hr _
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨S, h2, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    simp only [emptySlots] at h2
    obtain ⟨xs, -, h2⟩ := bind_ok.1 h2
    cases pure_ok.1 h2
    refine table_mk h1 (empty_den xs n) (by simp) (fun p hp => ?_) (ys := []) (List.Perm.refl _)
      (by simp [Holds2, occupied_empty, Forall2])
    simp only [List.mem_replicate] at hp
    rw [hp.2, denotes_eq_map, List.length_map, SlotItems.length_raws]; rfl
  case tableRemove =>
    simp only [primCode] at h; cases h
    intro ⟨x, key, ()⟩ ⟨b, sk, ()⟩ ⟨hb, hk, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨eq, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨kt, h3, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, hl, hw, hperm, hh⟩ := table_view hb h1
    have ha := keep_aligned (eqFn_ok _ h2) key kt ((rel_term (Code.sorted?_raw (need_ok.1 h3)) key).1 hk) hS hh
    obtain ⟨sv', hS', hh', hsnd⟩ := filterSlots_den ha
    have hl' : sv'.length = n := by rw [← hl]; simpa using congrArg List.length hsnd
    have hw' : ∀ p ∈ sv', p.2.length = 2 := fun p hp' => by
      have : p.2 ∈ sv.map (·.2) := hsnd ▸ List.mem_map_of_mem hp'
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact hw q hq
    exact table_mk h1 hS' hl' hw' (hperm.filter _) hh'
  case tableInsert =>
    simp only [primCode] at h; cases h
    intro ⟨x, key, val, ()⟩ ⟨b, sk, sv0, ()⟩ ⟨hb, hk, hv, _⟩ r c hr hc
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨eq, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨kt, h3, hr⟩ := bind_ok.1 hr
    obtain ⟨vt, h4, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    obtain ⟨sv, ys, hS, hl, hw, hperm, hh⟩ := table_view hb h1
    obtain ⟨sv', ys', hS', hl', hw', hperm', hh'⟩ := put_den (eqFn_ok _ h2) hS hw hperm hh key val kt vt
      ((rel_term (Code.sorted?_raw (need_ok.1 h3)) key).1 hk) ((rel_term (Code.sorted?_raw (need_ok.1 h4)) val).1 hv) hc
    exact table_mk h1 hS' (hl'.trans hl) hw' hperm' hh'
  case bagFromList =>
    simp only [primCode] at h; cases h
    intro ⟨xs, ()⟩ ⟨items, ()⟩ ⟨hxs, _⟩ r c hr hc
    change Rel M L (.list ((Ty.param 0).inst args)) xs items at hxs
    obtain ⟨⟨dl, nl, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨sv, hS, -, hw, hh⟩ := list_view hxs h1
    obtain ⟨d, n, dt', S', sv', ys', h2, rfl, hS', hl', hw', hperm', hh'⟩ := collOf_rel hr hS hw hh hc
    exact bag_mk h2 hS' hl' hw' hperm' hh'
  case tableFromList =>
    simp only [primCode] at h; cases h
    intro ⟨pairs, ()⟩ ⟨ps, ()⟩ ⟨hps, _⟩ r c hr hc
    change Rel M L (.list (.tuple [(Ty.param 0).inst args, (Ty.param 1).inst args])) pairs ps at hps
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨⟨dl, nl, dtl⟩, h1', hr⟩ := bind_ok.1 hr
    obtain ⟨eq, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨dp, h3, hr⟩ := bind_ok.1 hr
    obtain ⟨S0, h4, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    have heq := eqFn_ok (M := M) _ h2
    obtain ⟨m, hdp⟩ := tupleD_ok h3
    simp only [emptySlots] at h4
    obtain ⟨dx, -, h4⟩ := bind_ok.1 h4
    cases pure_ok.1 h4
    obtain ⟨lv, hP, -, -, hlh⟩ := list_view hps h1' (.dt dp)
    obtain ⟨sv', ys', hS', hl', hw', hperm', hh'⟩ := putFrom_rel heq d dt dp ⟨m, hdp⟩ hP hlh
      (t0 := Builtin.tableEmpty) (empty_den dx n)
      (fun p hp => by simp only [List.mem_replicate] at hp; rw [hp.2, denotes_eq_map, List.length_map, SlotItems.length_raws]; rfl)
      (ys := []) (List.Perm.refl _) (by simp [Holds2, occupied_empty, Forall2]) hc
    exact table_mk h1 hS' (by simpa using hl') hw' hperm' hh'
  case bagContains =>
    simp only [primCode] at h; cases h
    intro ⟨xs, x, ()⟩ ⟨b, sx, ()⟩ ⟨hb, hx, _⟩ r c hr _
    obtain ⟨⟨d, n, dt⟩, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨eq, h2, hr⟩ := bind_ok.1 hr
    obtain ⟨xt, h3, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    have hxt := (rel_term (Code.sorted?_raw (need_ok.1 h3)) x).1 hx
    obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := bag_view hb h1
    have ha : Aligned M (EBag L _) (fun y => Ty.deq _ x y) _ _ sv ys := aligned_map
        (fun (xs : SlotItems [L.sort _]) => eq xt xs.1) (fun y xs he => by
      obtain ⟨z, hz, hyz⟩ := he
      obtain ⟨t, ⟨⟩⟩ := xs
      change Term.denotes M [t.raw] = _ at hz
      simp only [Term.denotes, List.cons.injEq] at hz
      exact eqFn_ok _ h2 x y _ _ hxt (hz.1 ▸ hyz)) hS hh
    refine (rel_bool _ _).2 ?_
    refine (anySlotT_den ha).trans ?_
    rw [hperm.any_eq]
    simp only [Prim.den, toBool_ofBool]
    rfl
  case fresh =>
    simp only [primCode] at h; cases h
    intro ⟨step, index, ()⟩ ⟨ss, si, ()⟩ ⟨hs, hi, _⟩ r c hr _
    obtain ⟨⟨d, n, hf⟩, -, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    change RelV L (.dsl .fresh []) step (ss.raw.denote M) at hs
    change RelV L .str index (si.raw.denote M) at hi
    simp only [RelV, RelWith, RelDsl.val] at hs hi
    refine ⟨d, n, hf, ?_⟩
    simp only [Found.term, TTerm.ofFound, TTerm.raw_cast, TTerm.raw, TTerm.raws_eq, List.map]
    show Val.ctor d 0 (Term.denotes M [(TTerm.raw ss), TTerm.raw si]) = idVal d (.fresh step index)
    simp only [Term.denotes, hs, hi, idVal]
    rfl
  case outsideId =>
    simp only [primCode] at h; cases h
    intro ⟨name, ()⟩ ⟨sn, ()⟩ ⟨hn, _⟩ r c hr _
    obtain ⟨⟨d, n, hf⟩, -, hr⟩ := bind_ok.1 hr
    cases pure_ok.1 hr
    change RelV L .str name (sn.raw.denote M) at hn
    simp only [RelV, RelWith] at hn
    refine ⟨d, n, hf, ?_⟩
    simp only [Found.term, TTerm.ofFound, TTerm.raw_cast, TTerm.raw, TTerm.raws_eq, List.map]
    show Val.ctor d 1 (Term.denotes M [TTerm.raw sn]) = idVal d (.named name)
    simp only [Term.denotes, hn, idVal]
  case externalCommand =>
    simp only [primCode] at h; cases h
    intro ⟨x, ()⟩ ⟨sx, ()⟩ ⟨hx, _⟩ r c hr _
    change RelV L .str x (Term.denote M (TTerm.raw sx)) at hx
    dsimp only at hr
    split at hr
    · cases hr
      simp only [RelV, RelWith] at hx
      cases Val.str.inj hx; rfl
    · cases hr
  case requestCommand =>
    simp only [primCode] at h; cases h
    intro ⟨nm, x, f, ()⟩ ⟨sn, sx, cf, ()⟩ ⟨hn, hx, hf, _⟩ r c hr _
    change nm = sn at hn
    change ClosureRel M L f cf at hf
    dsimp only at hr
    obtain ⟨it, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨t, h2, e⟩ := map_ok.1 hr
    cases e
    obtain ⟨d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, -, rfl⟩ := effectT_ok h2
    have hd0 := Prim.dataOf hp rfl
    have hi := (rel_term (Code.sorted?_raw (need_ok.1 h1)) x).1 hx
    refine ⟨d, n, hd, k, _, _, hk, (by erw [TTerm.ofFound, TTerm.raw_cast]; rfl), hn, rfl, rfl, rfl, hf.1, hf.2.1, _, _, _, rfl, ?_, ?_, ?_⟩
    · have hdi := Ty.isData_inst hd0 (.param 1) rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by rw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.1 ▸ hda, rfl, by rw [TTerm.raws_eq]; exact hf.2.2⟩
    · exact ⟨de, m, hde, rfl⟩
  case requestQuery =>
    simp only [primCode] at h; cases h
    intro ⟨⟨nm, g⟩, x, f, ()⟩ ⟨⟨sn, cg⟩, sx, cf, ()⟩ ⟨⟨hn, hg⟩, hx, hf, _⟩ r c hr _
    change ClosureRel M L f cf at hf
    dsimp only at hr
    obtain ⟨it, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨t, h2, e⟩ := map_ok.1 hr
    cases e
    obtain ⟨d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, -, rfl⟩ := effectT_ok h2
    have hd0 := Prim.dataOf hp rfl
    have hi := (rel_term (Code.sorted?_raw (need_ok.1 h1)) x).1 hx
    refine ⟨d, n, hd, k, _, _, hk, (by erw [TTerm.ofFound, TTerm.raw_cast]; rfl), hn, rfl, rfl, rfl, hf.1, hf.2.1, _, _, _, rfl, ?_, ?_, ?_⟩
    · have hdi := Ty.isData_inst hd0 (.param 1) rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by rw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.1 ▸ hda, rfl, by rw [TTerm.raws_eq]; exact hf.2.2⟩
    · exact ⟨hg.1, hg.2.1, de, m, _, hg.2.1 ▸ hde, rfl, by rw [TTerm.raws_eq]; exact hg.2.2⟩
  case externalQuery =>
    simp only [primCode] at h; cases h
    intro ⟨x, f, ()⟩ ⟨sx, cf, ()⟩ ⟨hx, hf, _⟩ r c hr _
    change RelV L .str x (Term.denote M (TTerm.raw sx)) at hx
    dsimp only at hr
    split at hr
    · cases hr
      simp only [RelV, RelWith] at hx
      cases Val.str.inj hx; exact ⟨rfl, hf⟩
    · cases hr
  case command =>
    simp only [primCode] at h; cases h
    intro ⟨x, _, _, _, _, ()⟩ ⟨sx, _, _, _, _, ()⟩ ⟨hx, _⟩ r c hr _
    change RelV L .str x (Term.denote M (TTerm.raw sx)) at hx
    dsimp only at hr
    split at hr
    · cases hr
      simp only [RelV, RelWith] at hx
      cases Val.str.inj hx; rfl
    · cases hr
  case query =>
    simp only [primCode] at h; cases h
    intro ⟨x, _, _, _, ()⟩ ⟨sx, _, _, _, ()⟩ ⟨hx, _⟩ r c hr _
    change RelV L .str x (Term.denote M (TTerm.raw sx)) at hx
    dsimp only at hr
    split at hr
    · cases hr
      simp only [RelV, RelWith] at hx
      cases Val.str.inj hx; rfl
    · cases hr
  case sendCommand =>
    simp only [primCode] at h; cases h
    intro ⟨cmd, x, f, ()⟩ ⟨sn, sx, cf, ()⟩ ⟨hn, hx, hf, _⟩ r c hr _
    change cmd.1.name = sn at hn
    change ClosureRel M L f cf at hf
    dsimp only at hr
    obtain ⟨it, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨t, h2, e⟩ := map_ok.1 hr
    cases e
    obtain ⟨d, n, k, da, hd, hk, ⟨m', hda⟩, -, rfl⟩ := ownT_ok h2
    have hd0 := Prim.dataOf hp rfl
    have hi := (rel_term (Code.sorted?_raw (need_ok.1 h1)) x).1 hx
    refine ⟨d, n, hd, k, _, _, hk, (by erw [TTerm.ofFound, TTerm.raw_cast]; rfl), hn, rfl, rfl, rfl, hf.1, hf.2.1, _, _, rfl, ?_, ?_⟩
    · have hdi := Ty.isData_inst hd0 (.param 3) rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by rw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.1 ▸ hda, rfl, by rw [TTerm.raws_eq]; exact hf.2.2⟩
  case sendQuery =>
    simp only [primCode] at h; cases h
    intro ⟨qry, x, f, ()⟩ ⟨sn, sx, cf, ()⟩ ⟨hn, hx, hf, _⟩ r c hr _
    change qry.1.name = sn at hn
    change ClosureRel M L f cf at hf
    dsimp only at hr
    obtain ⟨it, h1, hr⟩ := bind_ok.1 hr
    obtain ⟨t, h2, e⟩ := map_ok.1 hr
    cases e
    obtain ⟨d, n, k, da, hd, hk, ⟨m', hda⟩, -, rfl⟩ := ownT_ok h2
    have hd0 := Prim.dataOf hp rfl
    have hi := (rel_term (Code.sorted?_raw (need_ok.1 h1)) x).1 hx
    refine ⟨d, n, hd, k, _, _, hk, (by erw [TTerm.ofFound, TTerm.raw_cast]; rfl), hn, rfl, rfl, rfl, hf.1, hf.2.1, _, _, rfl, ?_, ?_⟩
    · have hdi := Ty.isData_inst hd0 (.param 3) rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by rw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.1 ▸ hda, rfl, by rw [TTerm.raws_eq]; exact hf.2.2⟩
  all_goals simp [primCode] at h

end

end Tazuna.Smt
