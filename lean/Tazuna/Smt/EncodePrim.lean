import Tazuna.Smt.EncodeRelThm

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout}

theorem two_le_length {β : Type} {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  match l with
  | [] => simp at ha
  | [c] => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _ => simp

section Pick
variable {α : Type} (wins : Int → Int → Bool) (key : α → Int)

def winsAll (l : List α) (y : α) : Bool := (l.filter fun z => !wins (key y) (key z)).length == 1

variable (hirr : ∀ a, wins a a = false) (htrans : ∀ a b c, wins a b = true → wins b c = true → wins a c = true)
include hirr htrans

omit htrans in
include htrans in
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

theorem Ty.eq_of_same {a b : Ty} (h : (Ty.same a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, _⟩ := Option.isSome_iff_exists.1 h; exact e

theorem Ty.eq_of_sames {a b : List Ty} (h : (Ty.sames a b).isSome = true) : a = b := by
  obtain ⟨⟨e⟩, _⟩ := Option.isSome_iff_exists.1 h; exact e

theorem needLazy_ok {α : Type} {r : Unit → EncodeGap} {o : Option α} {a : α} : needLazy r o = .ok a ↔ o = some a := by
  cases o <;> simp [needLazy]

theorem allValid_cons {X : TermTable} {x : Σ s, Tm s} {xs : List (Σ s, Tm s)} :
    X.AllValid (x :: xs) ↔ x.2.Valid X ∧ X.AllValid xs := by
  simp [TermTable.AllValid]

theorem externalT_made {key : ExternalKey} {it : Tm (L.sort key.payload)} {ens ans : List (Σ s, Tm s)}
    {st : Interning} (hit : it.Valid st.tab) (hens : st.tab.AllValid ens) (hans : st.tab.AllValid ans) :
    MadeOk st ((externalT L T key it ens ans).run st) fun X t => t.Valid X ∧ ∃ d n k de da,
      L.find? (.dsl .request [key.event]) = some (d, n) ∧ (L.externalsOf key.event)[k]? = some key ∧
      (∃ m, L.find? (.tuple key.ensures.keyΓ) = some (de, m)) ∧ (∃ m, L.find? (.tuple key.response.Γ) = some (da, m)) ∧
      ∀ M, X.den M t.id = .ctor d k [X.den M it.id, .ctor de 0 (X.dens M ens), .ctor da 0 (X.dens M ans)] := by
  simp only [externalT]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ k => (L.externalsOf key.event).findIdx? (· == key) = some k)
    fun _ h _ _ => needLazy_ok.1 h) fun k st2 h2 hk => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ de => tupleD L T key.ensures.keyΓ = .ok de) fun _ h _ _ => h)
    fun de st3 h3 hde => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ da => tupleD L T key.response.Γ = .ok da) fun _ h _ _ => h)
    fun da st4 h4 hda => ?_
  have l4 := h1.trans (h2.trans (h3.trans h4))
  refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := de) (k := 0) (hens.le l4))) fun e st5 h5 he => ?_
  refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := da) (k := 0) (hans.le (l4.trans h5)))) fun a st6 h6 ha => ?_
  have hargs : st6.tab.AllValid [⟨_, it⟩, ⟨_, e⟩, ⟨_, a⟩] := by
    simp only [allValid_cons]
    exact ⟨hit.le (l4.trans (h5.trans h6)), (he _ h6).1, (ha _ (TermTable.Le.refl _)).1,
      fun _ h => nomatch h⟩
  refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := F.d) (k := k) hargs)) fun c st7 h7 hc => MadeOk.pure fun X hX => ?_
  obtain ⟨hkk, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (hk _ (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  refine ⟨Tm.Valid.cast _ (hc X hX).1, F.d, F.n, k, de, da, F.h, ?_, tupleD_ok (hde _ (h4.trans (h5.trans (h6.trans h7)))),
    tupleD_ok (hda _ (h5.trans (h6.trans h7))), fun M => ?_⟩
  · rw [List.getElem?_eq_getElem hkk, eq_of_beq hsame]
  · show X.den M c.id = _
    rw [(hc X hX).2 M]
    simp only [TermTable.dens, List.map_cons, List.map_nil, (he X (h6.trans (h7.trans hX))).2 M,
      (ha X (h7.trans hX)).2 M]


theorem ownT_made {key : OwnKey} {it : Tm (L.sort key.payload)} {ans : List (Σ s, Tm s)} {st : Interning}
    (hit : it.Valid st.tab) (hans : st.tab.AllValid ans) :
    MadeOk st ((ownT L T key it ans).run st) fun X t => t.Valid X ∧ ∃ d n k da,
      L.find? (.dsl .request [key.event]) = some (d, n) ∧ (L.ownsOf key.event)[k]? = some key ∧
      (∃ m, L.find? (.tuple key.response.Γ) = some (da, m)) ∧
      ∀ M, X.den M t.id = .ctor d ((L.externalsOf key.event).length + k) [X.den M it.id, .ctor da 0 (X.dens M ans)] := by
  simp only [ownT]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ k => (L.ownsOf key.event).findIdx? (· == key) = some k)
    fun _ h _ _ => needLazy_ok.1 h) fun k st2 h2 hk => ?_
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ da => tupleD L T key.response.Γ = .ok da) fun _ h _ _ => h)
    fun da st3 h3 hda => ?_
  have l3 := h1.trans (h2.trans h3)
  refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := da) (k := 0) (hans.le l3))) fun a st4 h4 ha => ?_
  have hargs : st4.tab.AllValid [⟨_, it⟩, ⟨_, a⟩] := by
    simp only [allValid_cons]
    exact ⟨hit.le (l3.trans h4), (ha _ (TermTable.Le.refl _)).1, fun _ h => nomatch h⟩
  refine MadeOk.bind (MadeOk.ofB (B.ctor_made (d := F.d) (k := (L.externalsOf key.event).length + k) hargs))
    fun c st5 h5 hc => MadeOk.pure fun X hX => ?_
  obtain ⟨hkk, hsame, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (hk _ (h3.trans (h4.trans h5)))
  refine ⟨Tm.Valid.cast _ (hc X hX).1, F.d, F.n, k, da, F.h, ?_, tupleD_ok (hda _ (h4.trans h5)), fun M => ?_⟩
  · rw [List.getElem?_eq_getElem hkk, eq_of_beq hsame]
  · show X.den M c.id = _
    rw [(hc X hX).2 M]
    simp only [TermTable.dens, List.map_cons, List.map_nil, (ha X (h5.trans hX)).2 M]


/-- An aligned query list carried to another one related term by term. -/
theorem alignedV_forall2q {ss : List SmtSort} {α : Type} {E : α → List Val → Prop} {s s' : SmtSort}
    {V V' : α → Val → Prop} {X : TermTable} (G : Tm s → Tm s' → Prop)
    (hG : ∀ y q q', G q q' → V y (X.den M q.id) → V' y (X.den M q'.id)) :
    {S : List (Slot ss)} → {qs : List (Tm s)} → {qs' : List (Tm s')} → {sv : List (Bool × List Val)} → {ys : List α} →
    Forall2 G qs qs' → AlignedV X M E V S qs sv ys → AlignedV X M E V' S qs' sv ys
  | [], [], [], [], [], _, _ => trivial
  | (_, _) :: _, _ :: _, _ :: _, (false, _) :: _, _, ⟨_, hG'⟩, ⟨hf, hx, ha⟩ =>
    ⟨hf, hx, alignedV_forall2q G hG hG' ha⟩
  | (_, _) :: _, _ :: _, _ :: _, (true, _) :: _, _ :: _, ⟨hq, hG'⟩, ⟨hf, hx, he, hv, ha⟩ =>
    ⟨hf, hx, he, hG _ _ _ hq hv, alignedV_forall2q G hG hG' ha⟩
  | [], [], _ :: _, _, _, h, _ | [], _ :: _, [], _, _, h, _ | _ :: _, [], _ :: _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | [], [], [], _ :: _, _, _, h | [], _ :: _, _ :: _, _, _, _, h | _ :: _, [], [], _, _, _, h => h.elim
  | (_, _) :: _, _ :: _, _ :: _, [], _, _, h => h.elim
  | (_, _) :: _, _ :: _, _ :: _, (true, _) :: _, [], _, h => h.elim


theorem ctorOf_ok {st : Interning} {i : Nat} {args : List Ty} (v : Fin (TypeDecl.altsAt T i args).length)
    {fs : List (Σ s, Tm s)} (hfs : st.tab.AllValid fs) :
    MadeOk st ((ctorOf L T (.adt i args) v.val fs).run st) fun X t => t.Valid X ∧ ∀ M
      (y : Ty.dens T ((TypeDecl.altsAt T i args).get v).tys),
      RelVs L ((TypeDecl.altsAt T i args).get v).tys y (X.dens M fs) →
      RelV L (.adt i args) (Adt.ofAlts (Alts.inj v y)) (X.den M t.id) :=
  let h := ctorOf_made (L := L) v hfs; ⟨h.1, fun X hX t ht => h.2 X hX t ht⟩

theorem allValid_one {X : TermTable} {s : SmtSort} {x : Tm s} (h : x.Valid X) : X.AllValid [⟨s, x⟩] := by
  simp only [allValid_cons]; exact ⟨h, fun _ h => nomatch h⟩

theorem pickCode_made (lt : Tm .int → Tm .int → B (Tm .bool)) (wins : Int → Int → Bool)
    (hlt : ∀ (st : Interning) (ta tb : Tm .int), ta.Valid st.tab → tb.Valid st.tab → Made st (lt ta tb st) fun X r =>
      r.Valid X ∧ ∀ M a b, X.den M ta.id = .int a → X.den M tb.id = .int b → X.den M r.id = .bool (wins a b))
    (hirr : ∀ a, wins a a = false) (htrans : ∀ a b c, wins a b = true → wins b c = true → wins a c = true)
    (htot : ∀ a b, a ≠ b → wins a b = true ∨ wins b a = true)
    {a : Ty} {b : Tm (L.sort (.bag a))} {f : (Ty.fn [a] .int).den T} {sf : Code L (.fn [a] .int)} {X0 : TermTable}
    (hf : Code.Valid X0 (.fn [a] .int) sf) {st : Interning} (h0 : X0.Le st.tab) (hb : b.Valid st.tab) :
    MadeOk st ((pickCode L T lt a b sf).run st) fun X rc => rc.1.Valid X ∧ rc.2.Valid X ∧
      (Rel M L X0 (.fn [a] .int) f sf → ∀ xs, Rel M L X (.bag a) xs b → X.Holds M rc.2 →
      RelV L (Ty.result a Ty.pickError) (Ty.ofPick (Builtin.pick wins (fun x => f (x, ())) xs)) (X.den M rc.1.id)) ∧
      ∀ φ, FRel M L X0 (.fn [a] .int) f φ sf → ∀ xs, Rel M L X (.bag a) xs b →
        (X.Holds M rc.2 ↔ allFit xs (fun x => (φ (x, ()) (Fitting.dflt _, ())).1)) := by
  let key : a.den T → Int := fun x => f (x, ())
  simp only [pickCode]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.bag a) [a] = .ok p) fun _ h _ _ => h)
    fun p st1 h1 hp => ?_
  obtain ⟨d, n, dt⟩ := p
  dsimp only
  refine MadeOk.bind (MadeOk.ofB (slotsOf_made (n := n) (dt := dt) (ss := [L.sort a]) (hb.le h1))) fun S st2 h2 hS => ?_
  have hS2 := (hS _ (TermTable.Le.refl _)).1
  refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hf (h0.trans (h1.trans h2)) hS2) fun R st3 h3 hR => ?_
  have hR3 := (hR _ (TermTable.Le.refl _)).1.1
  have hks3 : QsValid st3.tab (R.map fun r => (r.1 : Tm .int)) := by
    intro q hq
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hq
    exact (forall2_mem_right hR3 rc hrc).elim fun sl ⟨_, h⟩ => h.1
  have hS3 := hS2.le h3
  refine MadeOk.bind (MadeOk.ofB (B.mapL_made (st0 := st3) (P := fun k X w => w.Valid X ∧ ∀ (kv : Int) sv ys,
      X.den M k.id = .int kv → AlignedV X M (EBag (T := T) L a) (fun y v => v = .int (key y)) S
        (R.map fun r => (r.1 : Tm .int)) sv ys →
      X.den M w.id = .bool ((ys.filter fun z => !wins kv (key z)).length == 1))
    (TermTable.Le.refl _) (R.map fun r => (r.1 : Tm .int)) fun k hk st' h' => ?_)) fun ws st4 h4 hws => ?_
  · have hk' : k.Valid st'.tab := (hks3 k hk).le h'
    refine Made.bind' (B.mapL_made (st0 := st') (P := fun k' X q => q.Valid X ∧ ∀ kv kv', X.den M k.id = .int kv →
        X.den M k'.id = .int kv' → X.den M q.id = .bool (!wins kv kv'))
      (TermTable.Le.refl _) _ fun k' hk'' st'' h'' => ?_) fun qs st5 h5 hqs => ?_
    · refine Made.bind' (hlt st'' k k' (hk'.le h'') ((hks3 k' hk'').le (h'.trans h''))) fun l st6 h6 hl => ?_
      refine (B.not_made (hl _ (TermTable.Le.refl _)).1).mono fun X q hX hq => ⟨hq.1, fun kv kv' e1 e2 => ?_⟩
      have X6 := (Made.le (B.not_made (hl _ (TermTable.Le.refl _)).1)).trans hX
      rw [hq.2 M, (hl X X6).2 M kv kv' e1 e2]; rfl
    have hqv : QsValid st5.tab qs := forall2_qsValid (fun _ _ h => h.1) (hqs _ (TermTable.Le.refl _))
    have hC := fun (kv : Int) => countT_made (E := EBag (T := T) L a) (P := fun z => !wins kv (key z))
      (hS3.le (h'.trans h5)) hqv
    have hC0 := countT_made (E := EBag (T := T) L a) (P := fun _ => true) (hS3.le (h'.trans h5)) hqv
    refine Made.bind' (Made.forall hC0 hC) fun c st6 h6 hc => ?_
    refine Made.bind' (B.int_made 1) fun one st7 h7 hone => ?_
    refine (B.eq_made ((hc _ h7).1.1) (hone _ (TermTable.Le.refl _)).1).mono fun X w hX hw =>
      ⟨hw.1, fun kv sv ys ek hal => ?_⟩
    have X7 := (Made.le (B.eq_made ((hc _ h7).1.1) (hone _ (TermTable.Le.refl _)).1)).trans hX
    have hin : Aligned X M (EBag (T := T) L a) (fun z => !wins kv (key z)) S qs sv ys :=
      alignedV_forall2q _ (fun y _ _ hG hv => hG.2 kv (key y) ek hv) (hqs X (h6.trans (h7.trans X7))) hal
    rw [hw.2 M, ((hc X (h7.trans X7)).2 kv).2 M sv ys hin, (hone X X7).2 M]
    show Val.bool (Val.beq _ _) = _
    simp only [Val.beq]
    congr 1
    (cases e : (List.filter (fun z => !wins kv (key z)) ys).length == 1 <;> simp_all); omega
  have hwv : QsValid st4.tab ws := forall2_qsValid (fun _ _ h => h.1) (hws _ (TermTable.Le.refl _))
  refine MadeOk.bind (MadeOk.needO (defaultS_made a st4)) fun dv st5 h5 hdv => ?_
  have hS5 := hS3.le (h4.trans h5)
  have hR5 : ∀ sl ∈ S, ((fun xs : SlotItems [L.sort a] => xs.1) sl.2).Valid st5.tab :=
    fun sl hsl => (hS5 sl hsl).2.1
  have hP := fun ys : List (a.den T) => pickT_made (M := M) (E := EBag (T := T) L a) (P := winsAll wins key ys)
    (fun xs : SlotItems [L.sort a] => xs.1) (fun y v => RelV L a y v) (hdv _ (TermTable.Le.refl _)) hS5 (hwv.le h5) hR5
  have hP0 := pickT_made (M := M) (E := EBag (T := T) L a) (P := fun _ => true)
    (fun xs : SlotItems [L.sort a] => xs.1) (fun y v => RelV L a y v) (hdv _ (TermTable.Le.refl _)) hS5 (hwv.le h5) hR5
  refine MadeOk.bind (MadeOk.ofB (Made.forall hP0 hP)) fun pk st6 h6 hpk => ?_
  refine MadeOk.bind (ctorOf_ok (L := L) (i := 1) (args := [a, Ty.pickError]) ⟨0, by simp⟩ (allValid_one (hpk _ (TermTable.Le.refl _)).1.1))
    fun found st7 h7 hfound => ?_
  refine MadeOk.bind (ctorOf_ok (L := L) (st := st7) (i := 3) (args := []) ⟨1, by simp⟩ (fs := []) (fun _ h => nomatch h))
    fun tieI st8 h8 htieI => ?_
  refine MadeOk.bind (ctorOf_ok (L := L) (i := 1) (args := [a, Ty.pickError]) ⟨1, by simp⟩ (allValid_one (htieI _ (TermTable.Le.refl _)).1))
    fun tie st9 h9 htie => ?_
  refine MadeOk.bind (ctorOf_ok (L := L) (st := st9) (i := 3) (args := []) ⟨0, by simp⟩ (fs := []) (fun _ h => nomatch h))
    fun emI st10 h10 hemI => ?_
  refine MadeOk.bind (ctorOf_ok (L := L) (i := 1) (args := [a, Ty.pickError]) ⟨1, by simp⟩ (allValid_one (hemI _ (TermTable.Le.refl _)).1))
    fun em st11 h11 hem => ?_
  refine MadeOk.bind (MadeOk.ofB (B.lit_made true)) fun tr st12 h12 htr => ?_
  have l12 := h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans h12)))))
  have hS12 := hS5.le l12
  have hA := fun ys : List (a.den T) => anySlotT_made (E := EBag (T := T) L a) (P := winsAll wins key ys)
    hS12 ((hwv.le h5).le l12)
  have hA0 := anySlotT_made (E := EBag (T := T) L a) (P := fun _ => true) hS12 ((hwv.le h5).le l12)
  refine MadeOk.bind (MadeOk.ofB (Made.forall hA0 hA)) fun a1 st13 h13 ha1 => ?_
  have htrv : QsValid st13.tab (S.map fun _ => tr) := fun q hq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; exact (htr _ h13).1
  refine MadeOk.bind (MadeOk.ofB (anySlotT_made (E := EBag (T := T) L a) (P := fun _ => true)
    (hS12.le h13) htrv)) fun a2 st14 h14 ha2 => ?_
  refine MadeOk.bind (MadeOk.ofB (B.ite_made (ha2 _ (TermTable.Le.refl _)).1
    ((htie _ (h10.trans (h11.trans (h12.trans (h13.trans h14))))).1)
    ((hem _ (h12.trans (h13.trans h14))).1))) fun i2 st15 h15 hi2 => ?_
  refine MadeOk.bind (MadeOk.ofB (B.ite_made ((ha1 _ (h14.trans h15)).1.1)
    ((hfound _ (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans h15)))))))).1)
    (hi2 _ (TermTable.Le.refl _)).1)) fun i1 st16 h16 hi1 => ?_
  have hRc : QsValid st16.tab (R.map (·.2)) := fun q hq => by
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hq
    exact ((forall2_mem_right hR3 rc hrc).elim fun sl ⟨_, h⟩ => h.2).le
      (h4.trans (h5.trans (l12.trans (h13.trans (h14.trans (h15.trans h16))))))
  refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L a) (P := fun _ => true)
    (hS12.le (h13.trans (h14.trans (h15.trans h16)))) hRc)) fun c st17 h17 hc => MadeOk.pure fun X hX => ?_
  have X16 := h17.trans hX
  have X15 := h16.trans X16
  have X14 := h15.trans X15
  have X13 := h14.trans X14
  have X12 := h13.trans X13
  have X11 := h12.trans X12
  have X10 := h11.trans X11
  have X9 := h10.trans X10
  have X8 := h9.trans X9
  have X7 := h8.trans X8
  have X6 := h7.trans X7
  have X5 := h6.trans X6
  have X4 := h5.trans X5
  have X3 := h4.trans X4
  have X2 := h3.trans X3
  have X1 := h2.trans X2
  refine ⟨(hi1 X X16).1, (hc X hX).1, fun hrf xs hbx hcx => ?_, fun φ hfφ xs hbx => ?_⟩
  rotate_right
  · obtain ⟨sv, ys, hden, hl, hw, hperm, hh⟩ := bag_view hbx (hp X X1)
    have hSd := (hS X X2).2.2 M sv hden hl hw
    rw [((hc X hX).2 M).1, slotGuards_exact (ps := [a]) (fun (y : a.den T) => ((y, ()) : Ty.dens T [a]))
      (Fitting.dflt _, ()) eBag_rels ((hR X X3).2 (f, φ) hfφ) hSd hh]
    exact allFit_perm hperm
  obtain ⟨sv, ys, hden, hl, hw, hperm, hh⟩ := bag_view hbx (hp X X1)
  have hSd := (hS X X2).2.2 M sv hden hl hw
  have hg := (((hc X hX).2 M).1).1 hcx
  have hk : AlignedV X M (EBag (T := T) L a) (fun y v => v = .int (key y)) S (R.map fun r => (r.1 : Tm .int)) sv ys :=
    alignedV_mono (fun _ _ h => (RelWith_int L).1 h) <|
      slotTerms_aligned (r := .int) (ps := [a]) (fun (y : a.den T) => ((y, ()) : Ty.dens T [a])) eBag_rels ((hR X X3).1.2 f hrf) hSd hh hg
  have hwsA : Aligned X M (EBag (T := T) L a) (winsAll wins key ys) S ws sv ys :=
    alignedV_forall2q _ (fun y _ _ hG hv => hG.2 (key y) sv ys hv hk) (hws X X4) hk
  have hany := ((ha1 X X13).2 ys).2 M sv ys hwsA
  have hne := (ha2 X X14).2 M sv ys (aligned_map (V := fun _ v => v = .bool true) (fun _ => tr)
    (fun _ _ _ => (htr X X12).2 M) hSd hh)
  have hpick := ((hpk X X6).2 ys).2 sv ys hwsA (fun y xs he => by
    obtain ⟨z, hz, hyz⟩ := he
    obtain ⟨t, ⟨⟩⟩ := xs
    change [X.den M t.id] = _ at hz
    simp only [List.cons.injEq] at hz; simpa [hz.1] using hyz)
  have hW : winsAll wins key xs = winsAll wins key ys := funext fun y => by
    simp only [winsAll, (hperm.filter _).length_eq]
  have hfind : xs.find? (winsAll wins key ys) = ys.find? (winsAll wins key ys) := by
    refine find_perm hperm.symm ?_
    have := winners_unique wins key hirr htrans xs
    rwa [hW] at this
  show RelV L _ (Ty.ofPick (Builtin.pick wins key xs)) _
  rw [pick_eq wins key hirr htrans htot xs, hW, hfind, (hi1 X X16).2 M, hany]
  cases hy : ys.find? (winsAll wins key ys) with
  | some y =>
    have : ys.any (winsAll wins key ys) = true :=
      List.any_eq_true.2 ⟨y, List.mem_of_find?_eq_some hy, List.find?_some hy⟩
    simp only [this, Val.toBool, ite_true]
    exact (hfound X X7).2 M (y, ()) ⟨_, _, rfl, hpick y hy, rfl⟩
  | none =>
    have : ys.any (winsAll wins key ys) = false := by
      cases e : ys.any (winsAll wins key ys)
      · rfl
      · obtain ⟨y, hy', hw⟩ := List.any_eq_true.1 e
        exact absurd hw (by simp [List.find?_eq_none.1 hy y hy'])
    simp only [this, Val.toBool, Bool.false_eq_true, ite_false, (hi2 X X15).2 M, hne]
    have hemp : xs.isEmpty = ys.isEmpty := by
      have := hperm.length_eq
      cases xs <;> cases ys <;> simp_all
    rw [hemp]
    cases ys with
    | nil =>
      simp only [List.any_nil, Bool.false_eq_true, ite_false, List.isEmpty_nil]
      exact (hem X X11).2 M (Adt.ofAlts (D := Dsl.val T) (i := 3) (args := []) (Alts.inj ⟨0, by simp⟩ ()), ())
        ⟨_, _, rfl, (hemI X X10).2 M () rfl, rfl⟩
    | cons y ys =>
      simp only [List.any_cons, Bool.true_or, ite_true, List.isEmpty_cons]
      exact (htie X X9).2 M (Adt.ofAlts (D := Dsl.val T) (i := 3) (args := []) (Alts.inj ⟨1, by simp⟩ ()), ())
        ⟨_, _, rfl, (htieI X X8).2 M () rfl, rfl⟩


theorem scaleT_made {st : Interning} {t : Tm .int} (ht : t.Valid st.tab) (k : Int) :
    Made st (scaleT t k st) fun X r => r.Valid X ∧ ∀ M, X.den M r.id = .int ((X.den M t.id).toInt * k) := by
  unfold scaleT
  split
  · rename_i n _ _ _ hg
    refine (B.int_made (st := st) (n * k)).mono fun X r hX h => ⟨h.1, fun M => ?_⟩
    have X0 := (Made.le (B.int_made (st := st) (n * k))).trans hX
    rw [h.2 M, TermTable.den_get (X0 _ _ hg)]
    simp [Op.eval, Val.toInt]
  · refine Made.bind' (B.int_made k) fun c st1 h1 hc => ?_
    refine (B.mul_made (ht.le h1) (hc _ (TermTable.Le.refl _)).1).mono fun X r hX h => ⟨h.1, fun M => ?_⟩
    have X1 := (Made.le (B.mul_made (ht.le h1) (hc _ (TermTable.Le.refl _)).1)).trans hX
    rw [h.2 M, (hc X X1).2 M]; rfl


/-- A code that builds one term and no condition. -/
theorem MadeOk.withTT {s : SmtSort} {g : B (Tm s)} {st : Interning} {Q : TermTable → Tm s → Prop}
    (hg : Made st (g st) fun X r => r.Valid X ∧ Q X r) :
    MadeOk st ((do Pure.pure (← g, ← tt) : EncM (Tm s × Tm .bool)).run st) fun X sc => sc.2.Valid X ∧ st.tab.Le X ∧
      sc.1.Valid X ∧ Q X sc.1 ∧ ∀ M, X.Holds M sc.2 := by
  refine MadeOk.bind (MadeOk.ofB hg) fun r st1 h1 hr => ?_
  refine MadeOk.bind (MadeOk.ofB tt_made) fun c st2 h2 hc => MadeOk.pure fun X hX => ?_
  exact ⟨(hc X hX).1, h1.trans (h2.trans hX), (hr X (h2.trans hX)).1, (hr X (h2.trans hX)).2,
    fun M => by simp only [TermTable.Holds, (hc X hX).2 M]; rfl⟩

/-- A code that builds one term, read at another sort, and no condition. -/
theorem MadeOk.withTTCast {s s' : SmtSort} (hs : s = s') {g : B (Tm s)} {st : Interning} {Q : TermTable → Tm s → Prop}
    (hg : Made st (g st) fun X r => r.Valid X ∧ Q X r) :
    MadeOk st ((do Pure.pure ((← g).cast hs, ← tt) : EncM (Tm s' × Tm .bool)).run st) fun X sc => sc.2.Valid X ∧
      st.tab.Le X ∧ (∃ r, sc.1 = r.cast hs ∧ r.Valid X ∧ Q X r) ∧ ∀ M, X.Holds M sc.2 := by
  refine MadeOk.bind (MadeOk.ofB hg) fun r st1 h1 hr => ?_
  refine MadeOk.bind (MadeOk.ofB tt_made) fun c st2 h2 hc => MadeOk.pure fun X hX => ?_
  exact ⟨(hc X hX).1, h1.trans (h2.trans hX), ⟨r, rfl, (hr X (h2.trans hX)).1, (hr X (h2.trans hX)).2⟩,
    fun M => by simp only [TermTable.Holds, (hc X hX).2 M]; rfl⟩

/-- A closure built in `X0` run on codes built at the start: what it builds, and for each value related to the closure,
the meaning `Rel` gives. -/
theorem Code.run_ok {ps : List Ty} {r : Ty} {sf : Code L (.fn ps r)} {X0 : TermTable} (hf : Code.Valid X0 (.fn ps r) sf)
    {st : Interning} (h0 : X0.Le st.tab) {ss : Codes L ps} (hs : Codes.Valid st.tab ps ss) :
    MadeOk st ((sf ss).run st) fun X sc => sc.2.Valid X ∧ Code.Valid X r sc.1 ∧ ∀ f : (Ty.fn ps r).den T,
      Rel M L X0 (.fn ps r) f sf → ∀ xs, Rels M L st.tab ps xs ss → X.Holds M sc.2 → Rel M L X r (f xs) sc.1 :=
  (MadeOk.forall_imp (C := fun f : (Ty.fn ps r).den T => Rel M L X0 (.fn ps r) f sf) (hf st ss h0 hs)
    fun _ hrf => hrf st ss h0 hs).mono fun _ _ _ h =>
    ⟨h.1.1, h.1.2, fun f hrf => (h.2 f hrf).2.2⟩

/-- `Code.run_ok` with, for each closure value and fitting exact at `X0`, the run's exactness. -/
theorem Code.run_fits {ps : List Ty} {r : Ty} {sf : Code L (.fn ps r)} {X0 : TermTable} (hf : Code.Valid X0 (.fn ps r) sf)
    {st : Interning} (h0 : X0.Le st.tab) {ss : Codes L ps} (hs : Codes.Valid st.tab ps ss) :
    MadeOk st ((sf ss).run st) fun X sc => (sc.2.Valid X ∧ Code.Valid X r sc.1 ∧ ∀ f : (Ty.fn ps r).den T,
      Rel M L X0 (.fn ps r) f sf → ∀ xs, Rels M L st.tab ps xs ss → X.Holds M sc.2 → Rel M L X r (f xs) sc.1) ∧
      ∀ fφ : (Ty.fn ps r).den T × Fitting T (.fn ps r), FRel M L X0 (.fn ps r) fφ.1 fφ.2 sf → ∀ xs φs,
        Rels M L st.tab ps xs ss → FRels M L st.tab ps xs φs ss →
        (X.Holds M sc.2 ↔ (fφ.2 xs φs).1) ∧ (X.Holds M sc.2 → FRel M L X r (fφ.1 xs) (fφ.2 xs φs).2 sc.1) :=
  MadeOk.forall_imp (Code.run_ok hf h0 hs) fun _ hfr => hfr st ss h0 hs

/-- The term a code is, when it is one. -/
theorem MadeOk.sortedE {t : Ty} {c : Code L t} {st : Interning} (hc : Code.Valid st.tab t c) :
    MadeOk st ((monadLift (Code.sortedE t c) : EncM (Tm (L.sort t))).run st) fun X x =>
      x.Valid X ∧ Code.sorted? t c = some x :=
  MadeOk.ofExcept fun _ h _ hX => ⟨(hc.sorted (need_ok.1 h)).le hX, need_ok.1 h⟩

theorem forall2_qs {ss : List SmtSort} {s : SmtSort} {X : TermTable} {S : List (Slot ss)} {R : List (Tm s × Tm .bool)}
    (h : Forall2 (fun _ rc => rc.1.Valid X ∧ rc.2.Valid X) S R) : QsValid X (R.map (·.1)) ∧ QsValid X (R.map (·.2)) :=
  ⟨fun q hq => by
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hq
    exact (forall2_mem_right h rc hrc).elim fun _ ⟨_, h⟩ => h.1,
   fun q hq => by
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hq
    exact (forall2_mem_right h rc hrc).elim fun _ ⟨_, h⟩ => h.2⟩

theorem slotsDen_widths {X : TermTable} {M : SolverModel} {ss : List SmtSort} : {S : List (Slot ss)} →
    {sv : List (Bool × List Val)} → SlotsDen X M S sv → ∀ p ∈ sv, p.2.length = ss.length
  | [], [], _ => fun _ h => nomatch h
  | (_, xs) :: _, (_, _) :: _, ⟨_, hx, h⟩ => fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [← hx, SlotItems.length_dens]
    · exact slotsDen_widths h p hp

theorem emptySlots_made (item : List Ty) (n : Nat) (st : Interning) :
    MadeOk st ((emptySlots L T item n).run st) fun X S => SlotsValid X S ∧ ∀ M, ∃ vs, vs.length = item.length ∧
      SlotsDen X M S (List.replicate n (false, vs)) := by
  simp only [emptySlots]
  refine MadeOk.bind (defaultItems_made item st) fun xs st1 h1 hxs => ?_
  refine MadeOk.bind (MadeOk.ofB (B.lit_made false)) fun ff st2 h2 hff => MadeOk.pure fun X hX => ?_
  refine ⟨slotsValid_replicate ⟨(hff X hX).1, hxs X (h2.trans hX)⟩ n, fun M => ⟨xs.dens X M, ?_,
    empty_den (fun M => (hff X hX).2 M) xs n⟩⟩
  rw [SlotItems.length_dens]; simp

/-- A code that returns a given code and no condition. -/
theorem MadeOk.pureTT {α : Type} {a : α} {st : Interning} :
    MadeOk st ((do Pure.pure (a, ← tt) : EncM (α × Tm .bool)).run st) fun X sc => sc.2.Valid X ∧ st.tab.Le X ∧
      sc.1 = a ∧ ∀ M, X.Holds M sc.2 := by
  refine MadeOk.bind (MadeOk.ofB tt_made) fun c st1 h1 hc => MadeOk.pure fun X hX => ?_
  exact ⟨(hc X hX).1, h1.trans hX, rfl, fun M => by simp only [TermTable.Holds, (hc X hX).2 M]; rfl⟩

/-- The slots of a bag code, and the values a related bag gives them. -/
theorem bagSlots_made {args : List Ty} {b : Tm (L.sort (.bag ((Ty.param 0).inst args)))} {st : Interning}
    (hb : b.Valid st.tab) :
    MadeOk st ((bagSlots L T args b).run st) fun X S => SlotsValid X S ∧ (∀ d n dt, collD L T
      (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args] = .ok (d, n, dt) → S.length = n) ∧ ∀ xs : (Ty.bag ((Ty.param 0).inst args)).den T,
      Rel M L X (.bag ((Ty.param 0).inst args)) xs b → ∃ sv, ∃ ys : List (((Ty.param 0).inst args).den T), SlotsDen X M S sv ∧ ys.Perm xs ∧
        Holds2 (EBag L ((Ty.param 0).inst args)) ys sv := by
  simp only [bagSlots]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.bag ((Ty.param 0).inst args))
    [(Ty.param 0).inst args] = .ok p) fun _ h _ _ => h) fun p st1 h1 hp => ?_
  obtain ⟨d, n, dt⟩ := p
  refine MadeOk.ofB ((slotsOf_made (n := n) (dt := dt) (ss := [L.sort ((Ty.param 0).inst args)]) (hb.le h1)).mono
    fun X S hX h => ⟨h.1, fun d' n' dt' e => ?_, fun xs hx => ?_⟩)
  · rw [hp X ((Made.le (slotsOf_made (n := n) (dt := dt) (ss := [L.sort ((Ty.param 0).inst args)]) (hb.le h1))).trans
      hX)] at e
    cases e; exact h.2.1
  obtain ⟨sv, ys, hden, hl, hw, hperm, hh⟩ := bag_view hx (hp X ((Made.le (slotsOf_made (n := n) (dt := dt)
    (ss := [L.sort ((Ty.param 0).inst args)]) (hb.le h1))).trans hX))
  exact ⟨sv, ys, h.2.2 M sv hden hl hw, hperm, hh⟩

/-- The slots of a table code, and the entries a related table gives them. -/
theorem tableSlots_made {k w : Ty} {t : Tm (L.sort (.table k w))} {st : Interning} (ht : t.Valid st.tab) :
    MadeOk st ((tableSlots L T k w t).run st) fun X S => SlotsValid X S ∧ (∀ d n dt, collD L T (.table k w) [k, w] =
      .ok (d, n, dt) → S.length = n) ∧ ∀ x : (Ty.table k w).den T,
      Rel M L X (.table k w) x t → ∃ sv ys, SlotsDen X M S sv ∧ ys.Perm x.1 ∧ Holds2 (ETab L k w) ys sv := by
  simp only [tableSlots]
  refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table k w) [k, w] = .ok p) fun _ h _ _ => h)
    fun p st1 h1 hp => ?_
  obtain ⟨d, n, dt⟩ := p
  refine MadeOk.ofB ((slotsOf_made (n := n) (dt := dt) (ss := [L.sort k, L.sort w]) (ht.le h1)).mono
    fun X S hX h => ⟨h.1, fun d' n' dt' e => ?_, fun x hx => ?_⟩)
  · rw [hp X ((Made.le (slotsOf_made (n := n) (dt := dt) (ss := [L.sort k, L.sort w]) (ht.le h1))).trans hX)] at e
    cases e; exact h.2.1
  obtain ⟨sv, ys, hden, hl, hw, hperm, hh⟩ := table_view hx (hp X ((Made.le (slotsOf_made (n := n) (dt := dt)
    (ss := [L.sort k, L.sort w]) (ht.le h1))).trans hX))
  exact ⟨sv, ys, h.2.2 M sv hden hl hw, hperm, hh⟩

/-- A primitive's code, built in any table: related to the primitive's meaning, and exact for its fitting. -/
theorem primCode_ok (p : Prim) (pl : PrimAt p) (args : List Ty) (hp : p.ok T args = true) (s : Code L (p.ty.inst args))
    (h : primCode L p pl.lit args hp = .ok s) (X : TermTable) : Rel M L X (p.ty.inst args) (p.den T pl args hp) s ∧
      FRel M L X (p.ty.inst args) (p.den T pl args hp) (p.fits L.count args hp) s := by
  cases p
  case length =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, u⟩ _ ⟨hv, _⟩ => ?_
    refine (MadeOk.withTT (B.len_made (hv sx rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, u'⟩ ⟨hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_str L).1 (Rel.le h.2.1 hx).2
    refine ⟨h.2.2.1, (RelWith_int L).2 ?_⟩
    rw [h.2.2.2.1 M, hx']; rfl
  case dateAddDays =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.add_made (hvx sx rfl) (hvy sy rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_point L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_int L).1 (Rel.le h.2.1 hy).2
    refine ⟨h.2.2.1, (RelWith_point L).2 ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case dateDaysBetween =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.sub_made (hvy sy rfl) (hvx sx rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_point L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_point L).1 (Rel.le h.2.1 hy).2
    refine ⟨h.2.2.1, (RelWith_int L).2 ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case durationSeconds =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, u⟩ _ ⟨hvx, _⟩ => ?_
    refine (MadeOk.withTT (scaleT_made (hvx sx rfl) 1000)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, u'⟩ ⟨hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_int L).1 (Rel.le h.2.1 hx).2
    refine ⟨h.2.2.1, (RelWith_span L).2 ?_⟩
    rw [h.2.2.2.1 M, hx']
    rfl
  case durationMinutes =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, u⟩ _ ⟨hvx, _⟩ => ?_
    refine (MadeOk.withTT (scaleT_made (hvx sx rfl) 60000)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, u'⟩ ⟨hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_int L).1 (Rel.le h.2.1 hx).2
    refine ⟨h.2.2.1, (RelWith_span L).2 ?_⟩
    rw [h.2.2.2.1 M, hx']
    rfl
  case durationHours =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, u⟩ _ ⟨hvx, _⟩ => ?_
    refine (MadeOk.withTT (scaleT_made (hvx sx rfl) 3600000)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, u'⟩ ⟨hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_int L).1 (Rel.le h.2.1 hx).2
    refine ⟨h.2.2.1, (RelWith_span L).2 ?_⟩
    rw [h.2.2.2.1 M, hx']
    rfl
  case durationAdd =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.add_made (hvx sx rfl) (hvy sy rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_span L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_span L).1 (Rel.le h.2.1 hy).2
    refine ⟨h.2.2.1, (RelWith_span L).2 ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case instantAdd =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.add_made (hvx sx rfl) (hvy sy rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_point L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_span L).1 (Rel.le h.2.1 hy).2
    refine ⟨h.2.2.1, (RelWith_point L).2 ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case instantDiff =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.sub_made (hvy sy rfl) (hvx sx rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_point L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_point L).1 (Rel.le h.2.1 hy).2
    refine ⟨h.2.2.1, (RelWith_span L).2 ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case instantIsBefore =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.lt_made (hvx sx rfl) (hvy sy rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_point L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_point L).1 (Rel.le h.2.1 hy).2
    refine (rel_bool _ _).2 ⟨h.2.2.1, ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case instantIsAfter =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, sy, u⟩ _ ⟨hvx, hvy, _⟩ => ?_
    refine (MadeOk.withTT (B.lt_made (hvy sy rfl) (hvx sx rfl))).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨x, y, u'⟩ ⟨hx, hy, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have hx' := (RelWith_point L).1 (Rel.le h.2.1 hx).2
    have hy' := (RelWith_point L).1 (Rel.le h.2.1 hy).2
    refine (rel_bool _ _).2 ⟨h.2.2.1, ?_⟩
    rw [h.2.2.2.1 M, hx', hy']
    rfl
  case dateFromEpochDay =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, u⟩ _ ⟨hvx, _⟩ => ?_
    refine MadeOk.pureTT.mono fun X sc _ h => ⟨⟨h.1, ?_, fun ⟨x, u'⟩ ⟨hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2⟩
    · rw [h.2.2.1]; exact hvx.le h.2.1
    · obtain ⟨-, hle, e, -⟩ := h
      rw [e]
      have hx' := Rel.le hle hx
      exact ⟨hx'.1, (RelWith_point L).2 ((RelWith_int L).1 hx'.2)⟩
  case durationMilliseconds =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sx, u⟩ _ ⟨hvx, _⟩ => ?_
    refine MadeOk.pureTT.mono fun X sc _ h => ⟨⟨h.1, ?_, fun ⟨x, u'⟩ ⟨hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2⟩
    · rw [h.2.2.1]; exact hvx.le h.2.1
    · obtain ⟨-, hle, e, -⟩ := h
      rw [e]
      have hx' := Rel.le hle hx
      exact ⟨hx'.1, (RelWith_span L).2 ((RelWith_int L).1 hx'.2)⟩
  case externalCommand | command | ownCommand | ownQuery | query =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st _ _ _ => ?_
    refine MadeOk.pureTT.mono fun X sc _ h => ⟨⟨h.1, trivial, fun _ _ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2⟩
    rw [h.2.2.1]; rfl
  case outside =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st _ _ _ => ?_
    exact MadeOk.pureTT.mono fun X sc _ h => ⟨⟨h.1, trivial, fun _ _ _ => trivial⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2⟩
  case externalQuery =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨cf, u⟩ _ ⟨hvf, _⟩ => ?_
    refine MadeOk.pureTT.mono fun X sc _ h => ⟨⟨h.1, ?_, fun ⟨f, u'⟩ ⟨hf, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2⟩
    · rw [h.2.2.1]; exact TermTable.AllValid.le hvf h.2.1
    · rw [h.2.2.1]; exact ⟨rfl, Rel.le h.2.1 hf⟩
  case rule =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st _ _ _ => ?_
    refine (MadeOk.withTT tt_made).mono fun X sc _ h =>
      ⟨⟨h.1, h.2.2.1, fun _ _ _ => ⟨h.2.2.1, trivial⟩⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
  case bagSize =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, u⟩ _ ⟨hvb, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    refine (MadeOk.withTT (sizeT_made (hS _ (TermTable.Le.refl _)).1)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨xb, u'⟩ ⟨hb, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    obtain ⟨sv, ys, hden, hperm, hh⟩ := (hS X h.2.1).2.2 xb (Rel.le (h1.trans h.2.1) hb)
    refine ⟨h.2.2.1, (RelWith_int L).2 ?_⟩
    rw [h.2.2.2.1 M sv hden, ← holds2_length hh, hperm.length_eq]; rfl
  case tableSize =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, u⟩ _ ⟨hvb, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    refine (MadeOk.withTT (sizeT_made (hS _ (TermTable.Le.refl _)).1)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨xb, u'⟩ ⟨hb, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    obtain ⟨sv, ys, hden, hperm, hh⟩ := (hS X h.2.1).2.2 xb (Rel.le (h1.trans h.2.1) hb)
    refine ⟨h.2.2.1, (RelWith_int L).2 ?_⟩
    rw [h.2.2.2.1 M sv hden, ← holds2_length hh, hperm.length_eq]; rfl
  case fresh =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨ss, si, u⟩ _ ⟨hvs, hvi, _⟩ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ => ?_
    have hargs : st1.tab.AllValid [⟨_, ss⟩, ⟨_, si⟩] := by
      simp only [allValid_cons]
      exact ⟨hvs.le h1, (hvi si rfl).le h1, fun _ h => nomatch h⟩
    refine (MadeOk.withTTCast _ (B.ctor_made (d := F.d) (k := 0) hargs)).mono fun X sc _ h => ?_
    obtain ⟨s1, s2⟩ := sc
    obtain ⟨hc, hle, ⟨r, e, hr, hd⟩, htt⟩ := h
    dsimp only at e hc htt ⊢
    subst e
    refine ⟨⟨hc, fun _ e => Option.some.inj e ▸ hr.cast _, fun ⟨xs, xi, u'⟩ ⟨hs, hi, _⟩ _ => ?_⟩,
      fun _ _ _ _ => tt_fits rfl htt⟩
    have hs' := Rel.le (h1.trans hle) hs
    have hi' := (RelWith_str L).1 (Rel.le (h1.trans hle) hi).2
    change Tm.Valid X ss ∧ RelDsl.val (T := T) L .fresh [] xs (X.den M ss.id) at hs'
    simp only [RelDsl.val] at hs'
    refine ⟨hr.cast _, (RelWith_id L).2 ⟨F.d, F.n, F.h, ?_⟩⟩
    rw [Tm.cast_id, hd M]
    simp only [TermTable.dens, List.map_cons, List.map_nil, hs'.2, hi', idVal]
    rfl
  case outsideId =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sn, u⟩ _ ⟨hvn, _⟩ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ _ => True) fun _ _ _ _ => trivial) fun F st1 h1 _ => ?_
    have hargs : st1.tab.AllValid [⟨_, sn⟩] := by
      simp only [allValid_cons]
      exact ⟨(hvn sn rfl).le h1, fun _ h => nomatch h⟩
    refine (MadeOk.withTTCast _ (B.ctor_made (d := F.d) (k := 1) hargs)).mono fun X sc _ h => ?_
    obtain ⟨s1, s2⟩ := sc
    obtain ⟨hc, hle, ⟨r, e, hr, hd⟩, htt⟩ := h
    dsimp only at e hc htt ⊢
    subst e
    refine ⟨⟨hc, fun _ e => Option.some.inj e ▸ hr.cast _, fun ⟨xn, u'⟩ ⟨hn, _⟩ _ => ?_⟩,
      fun _ _ _ _ => tt_fits rfl htt⟩
    have hn' := (RelWith_str L).1 (Rel.le (h1.trans hle) hn).2
    refine ⟨hr.cast _, (RelWith_id L).2 ⟨F.d, F.n, F.h, ?_⟩⟩
    rw [Tm.cast_id, hd M]
    simp only [TermTable.dens, List.map_cons, List.map_nil, hn', idVal]
    rfl
  case require =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sh, srej, snext, u⟩ _ ⟨hvh, hvr, hvn, _⟩ => ?_
    refine MadeOk.bind (Code.run_fits (T := T) (M := M) hvn (TermTable.Le.refl _) (ss := ()) trivial) fun vc st1 h1 hvc => ?_
    obtain ⟨v, c⟩ := vc
    dsimp only
    refine MadeOk.bind (MadeOk.sortedE (hvr.le h1)) fun r st2 h2 hr => ?_
    refine MadeOk.bind (ctorOf_ok (i := 1) (args := [(Ty.param 0).inst args, (Ty.param 1).inst args]) ⟨1, by simp⟩
      (allValid_one (hr _ (TermTable.Le.refl _)).1)) fun err st3 h3 herr => ?_
    have l3 := h1.trans (h2.trans h3)
    refine MadeOk.bind (MadeOk.ofB (B.ite_made ((hvh sh rfl).le l3) ((hvc _ (h2.trans h3)).1.2.1.sorted rfl)
      (herr _ (TermTable.Le.refl _)).1)) fun i1 st4 h4 hi1 => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun t st5 h5 ht => ?_
    have l5 := l3.trans (h4.trans h5)
    refine MadeOk.bind (MadeOk.ofB (B.ite_made ((hvh sh rfl).le l5) ((hvc _ (h2.trans (h3.trans (h4.trans h5)))).1.1)
      (ht _ (TermTable.Le.refl _)).1)) fun i2 st6 h6 hi2 => MadeOk.pure fun X hX => ?_
    have X5 := h6.trans hX
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hi2 X hX).1, fun _ e => Option.some.inj e ▸ (hi1 X X4).1, fun ⟨xh, xr, xn, u'⟩ ⟨hh, hrj, hn, _⟩ hc => ?_⟩,
      fun ⟨xh, xr, xn, u'⟩ ⟨_, _, φn, u''⟩ ⟨hh, _, _, _⟩ ⟨_, _, hfn, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · have hb := (rel_bool _ _).1 (Rel.le (h1.trans X1) hh)
      have hce := ((hvc X X1).2 (xn, φn) hfn () () trivial trivial).1
      show X.Holds M i2 ↔ (if Ty.toBool xh = true then (φn () ()).1 else True)
      by_cases hbt : Ty.toBool xh = true
      · simp only [TermTable.Holds, (hi2 X hX).2 M, hb.2, hbt, Val.toBool, ite_true] at hce ⊢; exact hce
      · simp [TermTable.Holds, (hi2 X hX).2 M, hb.2, hbt, Val.toBool, (ht X X5).2 M]
    have hb := (rel_bool _ _).1 (Rel.le (h1.trans X1) hh)
    refine ⟨(hi1 X X4).1, ?_⟩
    show RelV L (Ty.result _ _) (if Ty.toBool xh then xn () else Ty.error xr) (X.den M i1.id)
    rw [(hi1 X X4).2 M, hb.2]
    by_cases hbt : Ty.toBool xh = true
    · simp only [hbt, Val.toBool, ite_true]
      have hc' : X.Holds M c := by
        simp only [TermTable.Holds, (hi2 X hX).2 M, hb.2, hbt, Val.toBool, ite_true] at hc ⊢; exact hc
      exact ((rel_sorted? rfl _).1 ((hvc X X1).1.2.2 xn hn () trivial hc')).2
    · simp only [hbt, Val.toBool, Bool.false_eq_true, ite_false]
      have hr' := (hr X X2).2
      exact (herr X X3).2 M (xr, ()) ⟨_, _, rfl, ((rel_sorted? hr' xr).1 (Rel.le (h1.trans X1) hrj)).2, rfl⟩
  case tableGet =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨stb, sk, u⟩ _ ⟨hvt, hvk, _⟩ => ?_
    refine MadeOk.bind (MadeOk.sortedE hvk) fun kt st1 h1 hkt => ?_
    refine MadeOk.bind (lookupCode_made (M := M) ((hvt stb rfl).le h1) (hkt _ (TermTable.Le.refl _)).1)
      fun hf st2 h2 hhf => ?_
    obtain ⟨hit, found⟩ := hf
    dsimp only
    refine MadeOk.bind (ctorOf_ok (i := 1) (args := [(Ty.param 1).inst args, Ty.nil]) ⟨0, by simp⟩
      (allValid_one (hhf _ (TermTable.Le.refl _)).2.1)) fun tok st3 h3 htok => ?_
    refine MadeOk.bind (ctorOf_ok (st := st3) (i := 0) (args := []) ⟨0, by simp⟩ (fs := []) (fun _ h => nomatch h))
      fun tnil st4 h4 htnil => ?_
    refine MadeOk.bind (ctorOf_ok (i := 1) (args := [(Ty.param 1).inst args, Ty.nil]) ⟨1, by simp⟩
      (allValid_one (htnil _ (TermTable.Le.refl _)).1)) fun terr st5 h5 hterr => ?_
    refine MadeOk.bind (MadeOk.ofB (B.ite_made ((hhf _ (h3.trans (h4.trans h5))).1)
      ((htok _ (h4.trans h5)).1) (hterr _ (TermTable.Le.refl _)).1)) fun i st6 h6 hi => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun c st7 h7 hc => MadeOk.pure fun X hX => ?_
    have X6 := h7.trans hX
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hi X X6).1, fun ⟨xt, key, u'⟩ ⟨ht, hk, _⟩ _ => ?_⟩,
      fun _ _ _ _ => tt_fits rfl (holds_of_true (hc X hX).2)⟩
    have hk' := ((rel_sorted? (hkt X (h2.trans X2)).2 key).1 (Rel.le h1 hk)).2
    rw [← TermTable.den_le (h2.trans X2) M (hkt _ (TermTable.Le.refl _)).1.1] at hk'
    obtain ⟨hhit, hval⟩ := (hhf X X2).2.2 xt key (Rel.le (h1.trans X1) ht) hk'
    refine ⟨(hi X X6).1, ?_⟩
    simp only [Prim.den, Ty.eqV_eq]
    change RelV L (Ty.result _ _) (match lookupBy (Ty.deq T _) key xt.1 with
      | some v => Ty.ok v
      | none => Ty.error (e := Ty.nil) (.inl ())) (X.den M i.id)
    rw [(hi X X6).2 M]
    cases hl : lookupBy (Ty.deq T _) key xt.1 with
    | none =>
      simp only [hl, Option.isSome_none] at hhit
      simp only [hhit, Val.toBool, Bool.false_eq_true, ite_false]
      exact (hterr X X5).2 M (.inl (), ()) ⟨_, _, rfl, (htnil X X4).2 M () rfl, rfl⟩
    | some val =>
      simp only [hl, Option.isSome_some] at hhit
      simp only [hhit, Val.toBool, ite_true]
      exact (htok X X3).2 M (val, ()) ⟨_, _, rfl, hval val hl, rfl⟩
  case tableLookup =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨stb, sk, srej, snext, u⟩ hX0 ⟨hvt, hvk, hvr, hvn, _⟩ => ?_
    refine MadeOk.bind (MadeOk.sortedE hvk) fun kt st1 h1 hkt => ?_
    refine MadeOk.bind (lookupCode_made (M := M) ((hvt stb rfl).le h1) (hkt _ (TermTable.Le.refl _)).1)
      fun hf st2 h2 hhf => ?_
    obtain ⟨hit, found⟩ := hf
    dsimp only
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ fc => Code.ofSorted? ((Ty.param 1).inst args) found = some fc)
      fun _ h _ _ => need_ok.1 h) fun fc st3 h3 hfc => ?_
    have hfc' := hfc _ (TermTable.Le.refl _)
    have hfv : Codes.Valid st3.tab [(Ty.param 1).inst args] (fc, ()) :=
      ⟨Code.valid_of_sorted (sorted?_of_ofSorted? hfc') ((hhf _ h3).2.1), trivial⟩
    refine MadeOk.bind (Code.run_fits (T := T) (M := M) hvn (h1.trans (h2.trans h3)) hfv) fun vc st4 h4 hvc => ?_
    obtain ⟨v, c⟩ := vc
    dsimp only
    refine MadeOk.bind (MadeOk.sortedE (hvr.le (h1.trans (h2.trans (h3.trans h4))))) fun rt st5 h5 hrt => ?_
    refine MadeOk.bind (ctorOf_ok (i := 1) (args := [(Ty.param 2).inst args, (Ty.param 3).inst args]) ⟨1, by simp⟩
      (allValid_one (hrt _ (TermTable.Le.refl _)).1)) fun err st6 h6 herr => ?_
    have l6 := h3.trans (h4.trans (h5.trans h6))
    refine MadeOk.bind (MadeOk.ofB (B.ite_made ((hhf _ l6).1) ((hvc _ (h5.trans h6)).1.2.1.sorted rfl)
      (herr _ (TermTable.Le.refl _)).1)) fun i1 st7 h7 hi1 => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun t st8 h8 ht => ?_
    refine MadeOk.bind (MadeOk.ofB (B.ite_made ((hhf _ (l6.trans (h7.trans h8))).1)
      ((hvc _ (h5.trans (h6.trans (h7.trans h8)))).1.1) (ht _ (TermTable.Le.refl _)).1)) fun i2 st9 h9 hi2 =>
      MadeOk.pure fun X hX => ?_
    have X8 := h9.trans hX
    have X7 := h8.trans X8
    have X6 := h7.trans X7
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hi2 X hX).1, fun _ e => Option.some.inj e ▸ (hi1 X X7).1,
      fun ⟨xt, key, xr, xn, u'⟩ ⟨ht, hk, hrj, hn, _⟩ hc => ?_⟩,
      fun ⟨xt, key, xr, xn, u'⟩ ⟨_, _, _, φn, u''⟩ ⟨htb, hk, _, _, _⟩ ⟨_, _, _, hfn, _⟩ =>
        ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · have hk' := ((rel_sorted? (hkt X (h2.trans X2)).2 key).1 (Rel.le h1 hk)).2
      rw [← TermTable.den_le (h2.trans X2) M (hkt _ (TermTable.Le.refl _)).1.1] at hk'
      obtain ⟨hhit, hval⟩ := (hhf X X2).2.2 xt key (Rel.le (h1.trans X1) htb) hk'
      show X.Holds M i2 ↔ (match lookupBy (Ty.deq T _) key xt.1 with
        | some v => (φn (v, ()) (Fitting.dflt _, ())).1
        | none => True)
      cases hl : lookupBy (Ty.deq T _) key xt.1 with
      | none =>
        simp only [hl, Option.isSome_none] at hhit
        simp [TermTable.Holds, (hi2 X hX).2 M, hhit, Val.toBool, (ht X X8).2 M]
      | some val =>
        simp only [hl, Option.isSome_some] at hhit
        have hfr : Rels M L st3.tab [(Ty.param 1).inst args] (val, ()) (fc, ()) := by
          refine ⟨(rel_ofSorted? hfc' val).2 ⟨(hhf _ h3).2.1, ?_⟩, trivial⟩
          rw [← TermTable.den_le X3 M (hhf _ h3).2.1.1]; exact hval val hl
        have hce := ((hvc X X4).2 (xn, φn) hfn (val, ()) (Fitting.dflt _, ()) hfr
          ⟨frel_of_notFn (ofSorted_notFn hfc') _ _ _, trivial⟩).1
        simp only [TermTable.Holds, (hi2 X hX).2 M, hhit, Val.toBool, ite_true] at hce ⊢
        exact hce
    have hk' := ((rel_sorted? (hkt X (h2.trans X2)).2 key).1 (Rel.le h1 hk)).2
    rw [← TermTable.den_le (h2.trans X2) M (hkt _ (TermTable.Le.refl _)).1.1] at hk'
    obtain ⟨hhit, hval⟩ := (hhf X X2).2.2 xt key (Rel.le (h1.trans X1) ht) hk'
    refine ⟨(hi1 X X7).1, ?_⟩
    simp only [Prim.den, Ty.eqV_eq]
    change RelV L (Ty.result _ _) (match lookupBy (Ty.deq T _) key xt.1 with
      | some v => xn (v, ())
      | none => Ty.error xr) (X.den M i1.id)
    rw [(hi1 X X7).2 M]
    cases hl : lookupBy (Ty.deq T _) key xt.1 with
    | none =>
      simp only [hl, Option.isSome_none] at hhit
      simp only [hhit, Val.toBool, Bool.false_eq_true, ite_false]
      exact (herr X X6).2 M (xr, ()) ⟨_, _, rfl, ((rel_sorted? (hrt X X5).2 xr).1
        (Rel.le (h1.trans (h2.trans (h3.trans X3))) hrj)).2, rfl⟩
    | some val =>
      simp only [hl, Option.isSome_some] at hhit
      simp only [hhit, Val.toBool, ite_true]
      have hc' : X.Holds M c := by
        simp only [TermTable.Holds, (hi2 X hX).2 M, hhit, Val.toBool, ite_true] at hc ⊢; exact hc
      have hfr : Rels M L st3.tab [(Ty.param 1).inst args] (val, ()) (fc, ()) := by
        refine ⟨(rel_ofSorted? hfc' val).2 ⟨(hhf _ h3).2.1, ?_⟩, trivial⟩
        rw [← TermTable.den_le X3 M (hhf _ h3).2.1.1]; exact hval val hl
      exact ((rel_sorted? rfl _).1 ((hvc X X4).1.2.2 xn hn _ hfr hc')).2
  case bagCount =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (countT_made (E := EBag (T := T) L ((Ty.param 0).inst args))
      (P := fun _ => true) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args] .bool).den T =>
      countT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun y => Ty.toBool (xf (y, ()))) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) (Fitting.dflt _, ()) eBag_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args])
      (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_int L).2 ?_⟩
    refine (((hn X X3).2 xf).2 M sv ys ha).trans ?_
    simp only [(hperm.filter _).length_eq]
    rfl
  case bagAny =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (anySlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args))
      (P := fun _ => true) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args] .bool).den T =>
      anySlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun y => Ty.toBool (xf (y, ()))) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) (Fitting.dflt _, ()) eBag_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args])
      (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_bool L).2 ?_⟩
    refine (((hn X X3).2 xf).2 M sv ys ha).trans ?_
    rw [hperm.any_eq]
    cases u'; rfl
  case bagAll =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args))
      (P := fun _ => true) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args] .bool).den T =>
      allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun y => Ty.toBool (xf (y, ()))) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) (Fitting.dflt _, ()) eBag_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args])
      (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_bool L).2 ?_⟩
    refine ((((hn X X3).2 xf).2 M).2 sv ys ha).trans ?_
    rw [hperm.all_eq]
    cases u'; rfl
  case tableCount =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (countT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      (P := fun _ => true) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args, (Ty.param 1).inst args] .bool).den T =>
      countT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun e => Ty.toBool (xf (e.1, e.2, ()))) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
          (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args]))
          (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
      (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) eTab_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_int L).2 ?_⟩
    refine (((hn X X3).2 xf).2 M sv ys ha).trans ?_
    simp only [(hperm.filter _).length_eq]
    rfl
  case tableAny =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (anySlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      (P := fun _ => true) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args, (Ty.param 1).inst args] .bool).den T =>
      anySlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun e => Ty.toBool (xf (e.1, e.2, ()))) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
          (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args]))
          (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
      (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) eTab_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_bool L).2 ?_⟩
    refine (((hn X X3).2 xf).2 M sv ys ha).trans ?_
    rw [hperm.any_eq]
    cases u'; rfl
  case tableAll =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      (P := fun _ => true) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args, (Ty.param 1).inst args] .bool).den T =>
      allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun e => Ty.toBool (xf (e.1, e.2, ()))) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
          (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args]))
          (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
      (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) eTab_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_bool L).2 ?_⟩
    refine ((((hn X X3).2 xf).2 M).2 sv ys ha).trans ?_
    rw [hperm.all_eq]
    cases u'; rfl
  case bagFilter =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args] = .ok p) fun _ h _ _ => h)
      fun p st3 h3 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (Made.forall (filterSlots_made (E := EBag (T := T) L ((Ty.param 0).inst args))
      (P := fun _ => true) (hS2.le h3) (hq.1.le h3)) fun xf : (Ty.fn [(Ty.param 0).inst args] .bool).den T =>
      filterSlots_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun y => Ty.toBool (xf (y, ()))) (hS2.le h3) (hq.1.le h3)))
      fun S' st4 h4 hS' => ?_
    refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.bag ((Ty.param 0).inst args))) (dt := dt)
      (hS' _ (TermTable.Le.refl _)).1.1)) fun r st5 h5 hr => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true)
      (hS2.le (h3.trans (h4.trans h5))) (hq.2.le (h3.trans (h4.trans h5))))) fun c st6 h6 hc =>
      MadeOk.pure fun X hX => ?_
    have X5 := h6.trans hX
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hr X X5).1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) (Fitting.dflt _, ()) eBag_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args])
      (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    obtain ⟨sv', hSd', hh', hsnd⟩ := ((hS' X X4).2 xf).2 M sv ys ha
    have hl : sv'.length = n := by
      rw [← (hS X X1).2.1 d n dt (hp _ (TermTable.Le.refl _)), slotsDen_length hSd]
      simpa using congrArg List.length hsnd
    exact bag_mk (hp X X3) (hr X X5).1 ((hr X X5).2 M sv' hSd') hl (slotsDen_widths hSd') (hperm.filter _) hh'
  case tableFilter =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args)) [(Ty.param 0).inst args, (Ty.param 1).inst args] = .ok p) fun _ h _ _ => h)
      fun p st3 h3 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (Made.forall (filterSlots_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      (P := fun _ => true) (hS2.le h3) (hq.1.le h3)) fun xf : (Ty.fn [(Ty.param 0).inst args, (Ty.param 1).inst args] .bool).den T =>
      filterSlots_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun e => Ty.toBool (xf (e.1, e.2, ()))) (hS2.le h3) (hq.1.le h3)))
      fun S' st4 h4 hS' => ?_
    refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) (dt := dt)
      (hS' _ (TermTable.Le.refl _)).1.1)) fun r st5 h5 hr => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (P := fun _ => true)
      (hS2.le (h3.trans (h4.trans h5))) (hq.2.le (h3.trans (h4.trans h5))))) fun c st6 h6 hc =>
      MadeOk.pure fun X hX => ?_
    have X5 := h6.trans hX
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hr X X5).1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
          (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args]))
          (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha := slotPreds_aligned (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
      (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) => ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) eTab_rels
      ((hR X X2).1.2 xf hf) hSd hh hg
    obtain ⟨sv', hSd', hh', hsnd⟩ := ((hS' X X4).2 xf).2 M sv ys ha
    have hl : sv'.length = n := by
      rw [← (hS X X1).2.1 d n dt (hp _ (TermTable.Le.refl _)), slotsDen_length hSd]
      simpa using congrArg List.length hsnd
    exact table_mk (hp X X3) (hr X X5).1 ((hr X X5).2 M sv' hSd') hl (slotsDen_widths hSd') (hperm.filter _) hh'
  case bagSum =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    refine MadeOk.bind (MadeOk.ofB (Made.forall (sumSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args))
      (g := fun _ => 0) hS2 hq.1) fun xf : (Ty.fn [(Ty.param 0).inst args] .int).den T =>
      sumSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (g := fun y => xf (y, ())) hS2 hq.1))
      fun n st3 h3 hn => ?_
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun c st4 h4 hc => MadeOk.pure fun X hX => ?_
    have X3 := h4.trans hX
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hn X X3).1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      rw [((hc X hX).2 M).1, slotGuards_exact (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) (Fitting.dflt _, ()) eBag_rels ((hR X X2).2 (xf, φf) hff) hSd hh]
      exact allFit_perm hperm
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hg := (((hc X hX).2 M).1).1 hcx
    have ha : AlignedV X M (EBag (T := T) L ((Ty.param 0).inst args)) (fun y v => v = .int (xf (y, ()))) S
        (R.map (·.1)) sv ys :=
      alignedV_mono (fun _ _ h => (RelWith_int L).1 h) <| slotTerms_aligned (r := .int)
        (ps := [(Ty.param 0).inst args])
        (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels
        ((hR X X2).1.2 xf hf) hSd hh hg
    refine ⟨(hn X X3).1.1, (RelWith_int L).2 ?_⟩
    refine (((hn X X3).2 xf).2 M sv ys ha).trans ?_
    cases u'
    simp only [Prim.den, Builtin.sumBy, foldl_add, Int.zero_add]
    exact congrArg Val.int (sum_perm (hperm.map (fun y => xf (y, ()))))
  case bagMap =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (bagSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    have hm : SlotsValid st2.tab (mapSlots (ss' := [L.sort ((Ty.param 1).inst args)]) (fun _ q => (q, ())) S
        (R.map (·.1))) :=
      mapSlots_valid (t := st2.tab) (ss := [L.sort ((Ty.param 0).inst args)])
        (ss' := [L.sort ((Ty.param 1).inst args)]) (N := fun _ q => (q, ()))
        (fun _ _ _ hq => show _ ∧ True from ⟨hq, trivial⟩) hS2 hq.1
    refine MadeOk.bind (collOf_made (EBag (T := T) L ((Ty.param 1).inst args)) hm) fun rc st3 h3 hrc => ?_
    obtain ⟨r, c⟩ := rc
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true)
      (hS2.le h3) (hq.2.le h3))) fun g st4 h4 hg => ?_
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hg _ (TermTable.Le.refl _)).1 ((hrc _ h4).2.1)))
      fun c' st5 h5 hc' => MadeOk.pure fun X hX => ?_
    have X4 := h5.trans hX
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc' X hX).1, fun _ e => Option.some.inj e ▸ (hrc X X3).1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, hf, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      have hgE := slotGuards_exact (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) (Fitting.dflt _, ()) eBag_rels
        ((hR X X2).2 (xf, φf) hff) hSd hh
      have hlen : GuardsHold X M S (R.map (·.2)) → (X.Holds M c ↔ xb.length ≤ L.count (.bag ((Ty.param 1).inst args))) := by
        intro hgg
        have ha := slotTerms_aligned (ps := [(Ty.param 0).inst args]) (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels ((hR X X2).1.2 xf hf) hSd hh hgg
        obtain ⟨sv1, hS1', -, hw1, hh1⟩ := mapSlots_den (E' := EBag (T := T) L ((Ty.param 1).inst args))
          (ss := [L.sort ((Ty.param 0).inst args)]) (ss' := [L.sort ((Ty.param 1).inst args)]) (fun y => xf (y, ()))
          (fun _ q => (q, ())) (fun _ _ _ _ hq => ⟨_, rfl, hq⟩) ha
        rw [(hrc X X3).2.2.2 M sv1 hS1' hw1, ← holds2_length hh1, List.length_map, hperm.length_eq]
      rw [(hc' X hX).2 M, ((hg X X4).2 M).1]
      show (_ ∧ _) ↔ (allFit xb _ ∧ xb.length ≤ L.count (.bag ((Ty.param 1).inst args)))
      constructor
      · rintro ⟨hgd, hcc⟩
        exact ⟨(allFit_perm hperm).1 (hgE.1 hgd), (hlen hgd).1 hcc⟩
      · rintro ⟨hall, hle⟩
        have hgd := hgE.2 ((allFit_perm hperm).2 hall)
        exact ⟨hgd, (hlen hgd).2 hle⟩
    obtain ⟨hgx, hcc⟩ := ((hc' X hX).2 M).1 hcx
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hgg := (((hg X X4).2 M).1).1 hgx
    have ha := slotTerms_aligned (ps := [(Ty.param 0).inst args])
      (fun (y : ((Ty.param 0).inst args).den T) => ((y, ()) : Ty.dens T [(Ty.param 0).inst args])) eBag_rels
      ((hR X X2).1.2 xf hf) hSd hh hgg
    obtain ⟨sv1, hS1', -, hw1, hh1⟩ := mapSlots_den (E' := EBag (T := T) L ((Ty.param 1).inst args))
      (ss := [L.sort ((Ty.param 0).inst args)]) (ss' := [L.sort ((Ty.param 1).inst args)]) (fun y => xf (y, ()))
      (fun _ q => (q, ())) (fun _ _ _ _ hq => ⟨_, rfl, hq⟩) ha
    obtain ⟨d', n', dt', sv', ys', h4', hden, hl', hw', hp', hh'⟩ := (hrc X X3).2.2.1 M sv1 _ hS1' hw1 hh1 hcc
    cases u'
    exact bag_mk h4' (hrc X X3).1 hden hl' hw' (hp'.trans (hperm.map _)) hh'
  case tableMap =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (slotTerms_fits (T := T) (M := M) hvf h1 hS1) fun R st2 h2 hR => ?_
    have hq := forall2_qs (hR _ (TermTable.Le.refl _)).1.1
    have hS2 := hS1.le h2
    have hm : SlotsValid st2.tab (mapSlots (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 2).inst args)]) (fun (x, _) q => (x, q, ())) S
        (R.map (·.1))) :=
      mapSlots_valid (t := st2.tab) (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 2).inst args)])
        (N := fun (x, _) q => (x, q, ())) (fun xs _ hx hq => by
        obtain ⟨x, y, ⟨⟩⟩ := xs; exact ⟨hx.1, hq, trivial⟩) hS2 hq.1
    refine MadeOk.bind (collOf_made (ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 2).inst args)) hm)
      fun rc st3 h3 hrc => ?_
    obtain ⟨r, c⟩ := rc
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (allSlotT_made (E := ETab (T := T) L ((Ty.param 0).inst args)
      ((Ty.param 1).inst args)) (P := fun _ => true) (hS2.le h3) (hq.2.le h3))) fun g st4 h4 hg => ?_
    refine MadeOk.bind (MadeOk.ofB (B.andT_holds (hg _ (TermTable.Le.refl _)).1 ((hrc _ h4).2.1)))
      fun c' st5 h5 hc' => MadeOk.pure fun X hX => ?_
    have X4 := h5.trans hX
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc' X hX).1, fun _ e => Option.some.inj e ▸ (hrc X X3).1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
      fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, hf, _⟩ ⟨_, hff, _⟩ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      have hgE := slotGuards_exact (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args]) (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) =>
          ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) (Fitting.dflt _, Fitting.dflt _, ()) eTab_rels
        ((hR X X2).2 (xf, φf) hff) hSd hh
      have hlen : GuardsHold X M S (R.map (·.2)) → (X.Holds M c ↔ xb.1.length ≤ L.count (.table ((Ty.param 0).inst args) ((Ty.param 2).inst args))) := by
        intro hgg
        have ha := slotTerms_aligned (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args]) (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) =>
          ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) eTab_rels ((hR X X2).1.2 xf hf) hSd hh hgg
        obtain ⟨sv1, hS1', -, hw1, hh1⟩ := mapSlots_den (E' := ETab (T := T) L ((Ty.param 0).inst args)
          ((Ty.param 2).inst args)) (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
          (ss' := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 2).inst args)]) (fun e => (e.1, xf (e.1, e.2, ())))
          (fun (x, _) q => (x, q, ())) (fun e xs q he hq => by
            obtain ⟨zk, zv, hxs, hzk, -⟩ := he
            obtain ⟨tk, tv, ⟨⟩⟩ := xs
            change [X.den M tk.id, X.den M tv.id] = _ at hxs
            simp only [List.cons.injEq] at hxs
            exact ⟨zk, _, by simp [SlotItems.dens, hxs.1], hzk, hq⟩) ha
        rw [(hrc X X3).2.2.2 M sv1 hS1' hw1, ← holds2_length hh1, List.length_map, hperm.length_eq]
      rw [(hc' X hX).2 M, ((hg X X4).2 M).1]
      show (_ ∧ _) ↔ (allFit xb.1 _ ∧ xb.1.length ≤ L.count (.table ((Ty.param 0).inst args) ((Ty.param 2).inst args)))
      constructor
      · rintro ⟨hgd, hcc⟩
        exact ⟨(allFit_perm hperm).1 (hgE.1 hgd), (hlen hgd).1 hcc⟩
      · rintro ⟨hall, hle⟩
        have hgd := hgE.2 ((allFit_perm hperm).2 hall)
        exact ⟨hgd, (hlen hgd).2 hle⟩
    obtain ⟨hgx, hcc⟩ := ((hc' X hX).2 M).1 hcx
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
    have hgg := (((hg X X4).2 M).1).1 hgx
    have ha := slotTerms_aligned (ps := [(Ty.param 0).inst args, (Ty.param 1).inst args])
      (fun (e : ((Ty.param 0).inst args).den T × ((Ty.param 1).inst args).den T) =>
        ((e.1, e.2, ()) : Ty.dens T [(Ty.param 0).inst args, (Ty.param 1).inst args])) eTab_rels
      ((hR X X2).1.2 xf hf) hSd hh hgg
    obtain ⟨sv1, hS1', -, hw1, hh1⟩ := mapSlots_den (E' := ETab (T := T) L ((Ty.param 0).inst args)
      ((Ty.param 2).inst args)) (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
      (ss' := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 2).inst args)]) (fun e => (e.1, xf (e.1, e.2, ())))
      (fun (x, _) q => (x, q, ())) (fun e xs q he hq => by
        obtain ⟨zk, zv, hxs, hzk, -⟩ := he
        obtain ⟨tk, tv, ⟨⟩⟩ := xs
        change [X.den M tk.id, X.den M tv.id] = _ at hxs
        simp only [List.cons.injEq] at hxs
        exact ⟨zk, _, by simp [SlotItems.dens, hxs.1], hzk, hq⟩) ha
    obtain ⟨d', n', dt', sv', ys', h4', hden, hl', hw', hp', hh'⟩ := (hrc X X3).2.2.1 M sv1 _ hS1' hw1 hh1 hcc
    cases u'
    exact table_mk h4' (hrc X X3).1 hden hl' hw' (hp'.trans (hperm.map _)) hh'
  case tableKeys =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, u⟩ _ ⟨hvb, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (MadeOk.ofB (B.lit_made true)) fun tr st2 h2 htr => ?_
    have hS2 := hS1.le h2
    have htv : QsValid st2.tab (S.map fun _ => tr) := fun q hq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; exact (htr _ (TermTable.Le.refl _)).1
    have hm : SlotsValid st2.tab (mapSlots (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 0).inst args)]) (fun (x, _) _ => (x, ())) S (S.map fun _ => tr)) :=
      mapSlots_valid (t := st2.tab) (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 0).inst args)]) (N := (fun (x, _) _ => (x, ()))) (fun xs _ hx _ => by
          obtain ⟨x, y, ⟨⟩⟩ := xs; exact ⟨hx.1, trivial⟩) hS2 htv
    refine (collOf_made (EBag (T := T) L ((Ty.param 0).inst args)) hm).mono fun X rc hX hrc => ?_
    have X2 := (collOf_made (L := L) (T := T) (EBag (T := T) L ((Ty.param 0).inst args)) hm).1.trans hX
    have X1 := h2.trans X2
    refine ⟨⟨hrc.2.1, fun _ e => Option.some.inj e ▸ hrc.1, fun ⟨xb, u'⟩ ⟨hb, _⟩ hcx => ?_⟩,
      fun ⟨xb, u'⟩ _ ⟨hb, _⟩ _ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    all_goals
      obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      have ha : AlignedV X M (ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (fun _ _ => True) S
          (S.map fun _ => tr) sv ys :=
        aligned_map (fun _ => tr) (fun _ _ _ => trivial) hSd hh
      obtain ⟨sv1, hS1', -, hw1, hh1⟩ := mapSlots_den (E' := EBag (T := T) L ((Ty.param 0).inst args)) (fun e => e.1)
        (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 0).inst args)]) (fun (x, _) _ => (x, ())) (fun e xs q he _ => by
          obtain ⟨zk, zv, hxs, hzk, -⟩ := he
          obtain ⟨tk, tv, ⟨⟩⟩ := xs
          change [X.den M tk.id, X.den M tv.id] = _ at hxs
          simp only [List.cons.injEq] at hxs
          exact ⟨zk, by simp [SlotItems.dens, hxs.1], hzk⟩) ha
    rotate_right
    · rw [hrc.2.2.2 M sv1 hS1' hw1, ← holds2_length hh1, List.length_map, hperm.length_eq]; rfl
    obtain ⟨d', n', dt', sv', ys', h4', hden, hl', hw', hp', hh'⟩ := hrc.2.2.1 M sv1 _ hS1' hw1 hh1 hcx
    cases u'
    exact bag_mk h4' hrc.1 hden hl' hw' (hp'.trans (hperm.map _)) hh'
  case tableValues =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, u⟩ _ ⟨hvb, _⟩ => ?_
    refine MadeOk.bind (tableSlots_made (M := M) (hvb sb rfl)) fun S st1 h1 hS => ?_
    have hS1 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (MadeOk.ofB (B.lit_made true)) fun tr st2 h2 htr => ?_
    have hS2 := hS1.le h2
    have htv : QsValid st2.tab (S.map fun _ => tr) := fun q hq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq; exact (htr _ (TermTable.Le.refl _)).1
    have hm : SlotsValid st2.tab (mapSlots (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 1).inst args)]) (fun (_, y, _) _ => (y, ())) S (S.map fun _ => tr)) :=
      mapSlots_valid (t := st2.tab) (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 1).inst args)]) (N := (fun (_, y, _) _ => (y, ()))) (fun xs _ hx _ => by
          obtain ⟨x, y, ⟨⟩⟩ := xs; exact ⟨hx.2.1, trivial⟩) hS2 htv
    refine (collOf_made (EBag (T := T) L ((Ty.param 1).inst args)) hm).mono fun X rc hX hrc => ?_
    have X2 := (collOf_made (L := L) (T := T) (EBag (T := T) L ((Ty.param 1).inst args)) hm).1.trans hX
    have X1 := h2.trans X2
    refine ⟨⟨hrc.2.1, fun _ e => Option.some.inj e ▸ hrc.1, fun ⟨xb, u'⟩ ⟨hb, _⟩ hcx => ?_⟩,
      fun ⟨xb, u'⟩ _ ⟨hb, _⟩ _ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    all_goals
      obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X1).2.2 xb (Rel.le (h1.trans X1) hb)
      have ha : AlignedV X M (ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args)) (fun _ _ => True) S
          (S.map fun _ => tr) sv ys :=
        aligned_map (fun _ => tr) (fun _ _ _ => trivial) hSd hh
      obtain ⟨sv1, hS1', -, hw1, hh1⟩ := mapSlots_den (E' := EBag (T := T) L ((Ty.param 1).inst args)) (fun e => e.2)
        (ss := [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)])
        (ss' := [L.sort ((Ty.param 1).inst args)]) (fun (_, y, _) _ => (y, ())) (fun e xs q he _ => by
          obtain ⟨zk, zv, hxs, -, hzv⟩ := he
          obtain ⟨tk, tv, ⟨⟩⟩ := xs
          change [X.den M tk.id, X.den M tv.id] = _ at hxs
          simp only [List.cons.injEq] at hxs
          exact ⟨zv, by simp [SlotItems.dens, hxs.2.1], hzv⟩) ha
    rotate_right
    · rw [hrc.2.2.2 M sv1 hS1' hw1, ← holds2_length hh1, List.length_map, hperm.length_eq]; rfl
    obtain ⟨d', n', dt', sv', ys', h4', hden, hl', hw', hp', hh'⟩ := hrc.2.2.1 M sv1 _ hS1' hw1 hh1 hcx
    cases u'
    exact bag_mk h4' hrc.1 hden hl' hw' (hp'.trans (hperm.map _)) hh'
  case bagMinBy =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    have hlt : ∀ (st : Interning) (ta tb : Tm .int), ta.Valid st.tab → tb.Valid st.tab →
        Made st ((fun k k' => B.lt k k') ta tb st) fun X r => r.Valid X ∧ ∀ M a b, X.den M ta.id = .int a →
          X.den M tb.id = .int b → X.den M r.id = .bool ((fun a b => decide (a < b)) a b) :=
      fun st ta tb ha hb => (B.lt_made ha hb).mono fun X r _ h => ⟨h.1, fun M a b ea eb => by
        rw [h.2 M, ea, eb]; simp only [Val.toInt]; rfl⟩
    have hP := fun f => pickCode_made (L := L) (T := T) (M := M) (fun k k' => B.lt k k') (fun a b => decide (a < b)) hlt
      (fun a => by simp) (fun a b c => by simp; omega) (fun a b h => by simp; omega) (f := f) hvf
      (TermTable.Le.refl _) (hvb sb rfl)
    refine (MadeOk.forall_imp (C := fun _ => True) (hP (by exact fun _ => (0 : Int))) fun f _ => hP f).mono
      fun X rc hX h => ⟨⟨h.1.2.1, fun _ e => Option.some.inj e ▸ h.1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
        fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ =>
          ⟨(h.2 xf trivial).2.2.2 φf hff xb (Rel.le ((hP xf).1.trans hX) hb), fun _ => frel_of_notFn rfl _ _ _⟩⟩
    cases u'
    exact ⟨h.1.1, (h.2 xf trivial).2.2.1 hf xb (Rel.le ((hP xf).1.trans hX) hb) hcx⟩
  case bagMaxBy =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sf, u⟩ _ ⟨hvb, hvf, _⟩ => ?_
    have hlt : ∀ (st : Interning) (ta tb : Tm .int), ta.Valid st.tab → tb.Valid st.tab →
        Made st ((fun k k' => B.lt k' k) ta tb st) fun X r => r.Valid X ∧ ∀ M a b, X.den M ta.id = .int a →
          X.den M tb.id = .int b → X.den M r.id = .bool ((fun a b => decide (a > b)) a b) :=
      fun st ta tb ha hb => (B.lt_made hb ha).mono fun X r _ h => ⟨h.1, fun M a b ea eb => by
        rw [h.2 M, ea, eb]; simp only [Val.toInt]; rfl⟩
    have hP := fun f => pickCode_made (L := L) (T := T) (M := M) (fun k k' => B.lt k' k) (fun a b => decide (a > b)) hlt
      (fun a => by simp) (fun a b c => by simp; omega) (fun a b h => by simp; omega) (f := f) hvf
      (TermTable.Le.refl _) (hvb sb rfl)
    refine (MadeOk.forall_imp (C := fun _ => True) (hP (by exact fun _ => (0 : Int))) fun f _ => hP f).mono
      fun X rc hX h => ⟨⟨h.1.2.1, fun _ e => Option.some.inj e ▸ h.1.1, fun ⟨xb, xf, u'⟩ ⟨hb, hf, _⟩ hcx => ?_⟩,
        fun ⟨xb, xf, u'⟩ ⟨_, φf, u''⟩ ⟨hb, _, _⟩ ⟨_, hff, _⟩ =>
          ⟨(h.2 xf trivial).2.2.2 φf hff xb (Rel.le ((hP xf).1.trans hX) hb), fun _ => frel_of_notFn rfl _ _ _⟩⟩
    cases u'
    exact ⟨h.1.1, (h.2 xf trivial).2.2.1 hf xb (Rel.le ((hP xf).1.trans hX) hb) hcx⟩
  case bagInsert =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sx, u⟩ _ ⟨hvb, hvx, _⟩ => ?_
    refine MadeOk.bind (MadeOk.sortedE hvx) fun xt st1 h1 hxt => ?_
    refine MadeOk.bind (MadeOk.ofB (B.lit_made true)) fun tr st2 h2 htr => ?_
    refine MadeOk.bind (bagSlots_made (M := M) ((hvb sb rfl).le (h1.trans h2))) fun S st3 h3 hS => ?_
    have hS3 := (hS _ (TermTable.Le.refl _)).1
    let xi : SlotItems [L.sort ((Ty.param 0).inst args)] := (xt, ())
    have hxv : xi.Valid st3.tab := show _ ∧ True from ⟨(hxt _ (h2.trans h3)).1, trivial⟩
    refine MadeOk.bind (MadeOk.ofB (insertSlots_made hxv (htr _ h3).1 hS3)) fun Sp st4 h4 hSp => ?_
    obtain ⟨S', pt⟩ := Sp
    dsimp only
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.bag ((Ty.param 0).inst args))
      [(Ty.param 0).inst args] = .ok p) fun _ h _ _ => h) fun p st5 h5 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.bag ((Ty.param 0).inst args))) (dt := dt)
      ((hSp _ h5).1))) fun r st6 h6 hr => ?_
    refine MadeOk.bind (MadeOk.ofB (B.not_made ((hSp _ (h5.trans h6)).2.1))) fun c st7 h7 hc =>
      MadeOk.pure fun X hX => ?_
    have X6 := h7.trans hX
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, fun _ e => Option.some.inj e ▸ (hr X X6).1, fun ⟨xb, xx, u'⟩ ⟨hb, hx, _⟩ hcx => ?_⟩,
      fun ⟨xb, xx, u'⟩ _ ⟨hb, _, _⟩ _ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X3).2.2 xb (Rel.le (h1.trans X1) hb)
      obtain ⟨-, hpb⟩ := (hSp X X4).2.2.2 M sv true ((htr X X2).2 M) hSd
      have hn : sv.length = L.count (.bag ((Ty.param 0).inst args)) := by
        rw [← slotsDen_length hSd, (hS X X3).2.1 d n dt (hp _ (TermTable.Le.refl _)),
          collD_count (hp _ (TermTable.Le.refl _))]
      show X.Holds M c ↔ xb.length + 1 ≤ L.count (.bag ((Ty.param 0).inst args))
      simp only [TermTable.Holds, (hc X hX).2 M, hpb, Val.toBool, Bool.not_eq_true']
      rw [insert_exact, ← holds2_length hh, hperm.length_eq, hn]
      exact Iff.rfl
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X3).2.2 xb (Rel.le (h1.trans X1) hb)
    obtain ⟨hSd', hpb⟩ := (hSp X X4).2.2.2 M sv true ((htr X X2).2 M) hSd
    have hfit : (insertVals (xi.dens X M) true sv).2 = false := by
      have := (hc X hX).2 M
      rw [hpb] at this
      simp only [TermTable.Holds, this] at hcx
      cases e : (insertVals _ true sv).2 <;> simp_all [Val.toBool]
    have hxr := ((rel_sorted? (hxt X X1).2 xx).1 (Rel.le h1 hx)).2
    rw [← TermTable.den_le X1 M (hxt _ (TermTable.Le.refl _)).1.1] at hxr
    obtain ⟨ys', hl', hw', hperm', hh'⟩ := insertVals_rel (slotsDen_widths hSd) hh (y := xx)
      (xv := xi.dens X M) (SlotItems.length_dens X M _)
      ⟨_, rfl, hxr⟩ hfit
    have hl : (insertVals (xi.dens X M) true sv).1.length = n := by
      rw [hl', ← slotsDen_length hSd, (hS X X3).2.1 d n dt (hp _ (TermTable.Le.refl _))]
    cases u'
    exact bag_mk (hp X X5) (hr X X6).1 ((hr X X6).2 M _ hSd') hl hw' (hperm'.trans (hperm.cons xx)) hh'
  case bagContains =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sx, u⟩ _ ⟨hvb, hvx, _⟩ => ?_
    refine MadeOk.bind (eqFn_made (M := M) _ st) fun eq st1 h1 heq => ?_
    refine MadeOk.bind (MadeOk.sortedE (hvx.le h1)) fun xt st2 h2 hxt => ?_
    refine MadeOk.bind (bagSlots_made (M := M) ((hvb sb rfl).le (h1.trans h2))) fun S st3 h3 hS => ?_
    have hS3 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (MadeOk.ofB (hitQs_made (heq _ (TermTable.Le.refl _)).2 (h2.trans h3) (hxt _ h3).1 hS3
      (E := EBag (T := T) L ((Ty.param 0).inst args)) (fun y => y)
      (fun y vs h => by obtain ⟨z, rfl, hz⟩ := h; exact ⟨z, [], rfl, hz⟩))) fun qs st4 h4 hqs => ?_
    have hS4 := hS3.le h4
    have hq4 := (hqs _ (TermTable.Le.refl _)).1
    have hA := Made.forall (anySlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args)) (P := fun _ => true) hS4 hq4)
      fun key : ((Ty.param 0).inst args).den T => anySlotT_made (E := EBag (T := T) L ((Ty.param 0).inst args))
        (P := fun y => Ty.deq T _ key y) hS4 hq4
    refine (MadeOk.withTT (hA.mono fun _ _ _ h => ⟨h.1.1, h⟩)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨xb, xx, u'⟩ ⟨hb, hx, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have X4 := h.2.1
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X3).2.2 xb (Rel.le (h1.trans X1) hb)
    have hxr := ((rel_sorted? (hxt X X2).2 xx).1 (Rel.le (h1.trans X1) hx)).2
    have ha := (hqs X X4).2.2 xx sv ys hxr hSd hh
    refine ⟨h.2.2.1, (RelWith_bool L).2 ?_⟩
    refine ((h.2.2.2.1.2 xx).2 M sv ys ha).trans ?_
    rw [hperm.any_eq]
    cases u'
    simp only [Prim.den, Ty.eqV_eq]
    rfl
  case tableNew =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st u _ _ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table ((Ty.param 0).inst args)
      ((Ty.param 1).inst args)) [(Ty.param 0).inst args, (Ty.param 1).inst args] = .ok p) fun _ h _ _ => h)
      fun p st1 h1 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (emptySlots_made (L := L) (T := T) _ n st1) fun S st2 h2 hS => ?_
    refine (MadeOk.withTT (slotsTerm_made (d := L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args)))
      (dt := dt) (hS _ (TermTable.Le.refl _)).1)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun _ _ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    obtain ⟨vs, hvl, hSd⟩ := (hS X h.2.1).2 M
    refine table_mk (hp X (h2.trans h.2.1)) h.2.2.1 (h.2.2.2.1 M _ hSd) (by simp) (fun p hp => ?_) (ys := [])
      (List.Perm.refl _) (by simp [Holds2, occupied_empty, Forall2])
    simp only [List.mem_replicate] at hp
    rw [hp.2, hvl]; rfl
  case tableRemove =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sk, u⟩ _ ⟨hvb, hvk, _⟩ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args)) [(Ty.param 0).inst args, (Ty.param 1).inst args] = .ok p)
      fun _ h _ _ => h) fun p st1 h1 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (eqFn_made (M := M) _ st1) fun eq st2 h2 heq => ?_
    refine MadeOk.bind (MadeOk.sortedE (hvk.le (h1.trans h2))) fun kt st3 h3 hkt => ?_
    refine MadeOk.bind (tableSlots_made (M := M) ((hvb sb rfl).le (h1.trans (h2.trans h3)))) fun S st4 h4 hS => ?_
    have hS4 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (MadeOk.ofB (keepQs_made (w := (Ty.param 1).inst args) (heq _ (TermTable.Le.refl _)).2 (h3.trans h4)
      (hkt _ h4).1 hS4)) fun qs st5 h5 hqs => ?_
    have hq5 := (hqs _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (MadeOk.ofB (Made.forall (filterSlots_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      (P := fun _ => true) (hS4.le h5) hq5) fun key : ((Ty.param 0).inst args).den T =>
      filterSlots_made (E := ETab (T := T) L ((Ty.param 0).inst args) ((Ty.param 1).inst args))
        (P := fun e => !(Ty.deq T _ key e.1 || Ty.deq T _ e.1 key)) (hS4.le h5) hq5)) fun S' st6 h6 hS' => ?_
    refine (MadeOk.withTT (slotsTerm_made (d := L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) (dt := dt)
      (hS' _ (TermTable.Le.refl _)).1.1)).mono fun X sc _ h =>
      ⟨⟨h.1, fun _ e => Option.some.inj e ▸ h.2.2.1, fun ⟨xb, key, u'⟩ ⟨hb, hk, _⟩ _ => ?_⟩, fun _ _ _ _ => tt_fits rfl h.2.2.2.2⟩
    have X6 := h.2.1
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X4).2.2 xb (Rel.le (h1.trans X1) hb)
    have hkr := ((rel_sorted? (hkt X X3).2 key).1 (Rel.le (h1.trans X1) hk)).2
    have ha := (hqs X X5).2.2 key sv ys hkr hSd hh
    obtain ⟨sv', hSd', hh', hsnd⟩ := ((hS' X X6).2 key).2 M sv ys ha
    have hl : sv'.length = n := by
      rw [← (hS X X4).2.1 d n dt (hp _ (h2.trans (h3.trans h4))), slotsDen_length hSd]
      simpa using congrArg List.length hsnd
    cases u'
    exact table_mk (hp X X1) h.2.2.1 (h.2.2.2.1 M _ hSd') hl (slotsDen_widths hSd') (hperm.filter _)
      (by simpa only [Builtin.sameKey, Ty.eqV_eq] using hh')
  case tableInsert =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sb, sk, sv0, u⟩ _ ⟨hvb, hvk, hvv, _⟩ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args)) [(Ty.param 0).inst args, (Ty.param 1).inst args] = .ok p)
      fun _ h _ _ => h) fun p st1 h1 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (eqFn_made (M := M) _ st1) fun eq st2 h2 heq => ?_
    refine MadeOk.bind (MadeOk.sortedE (hvk.le (h1.trans h2))) fun kt st3 h3 hkt => ?_
    refine MadeOk.bind (MadeOk.sortedE (hvv.le (h1.trans (h2.trans h3)))) fun vt st4 h4 hvt => ?_
    refine MadeOk.bind (tableSlots_made (M := M) ((hvb sb rfl).le (h1.trans (h2.trans (h3.trans h4)))))
      fun S st5 h5 hS => ?_
    have hS5 := (hS _ (TermTable.Le.refl _)).1
    refine MadeOk.bind (MadeOk.ofB (putSlots_made (heq _ (TermTable.Le.refl _)).2 (h3.trans (h4.trans h5))
      (hkt _ (h4.trans h5)).1 (hvt _ h5).1 hS5)) fun Sc st6 h6 hSc => ?_
    obtain ⟨S', c⟩ := Sc
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) (dt := dt)
      (hSc _ (TermTable.Le.refl _)).1)) fun r st7 h7 hr => MadeOk.pure fun X hX => ?_
    have X6 := h7.trans hX
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hSc X X6).2.1, fun _ e => Option.some.inj e ▸ (hr X hX).1,
      fun ⟨xb, key, val, u'⟩ ⟨hb, hk, hv, _⟩ hcx => ?_⟩,
      fun ⟨xb, key, val, u'⟩ _ ⟨hb, hk, _, _⟩ _ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X5).2.2 xb (Rel.le (h1.trans X1) hb)
      have hkr := ((rel_sorted? (hkt X X3).2 key).1 (Rel.le (h1.trans X1) hk)).2
      rw [(hSc X X6).2.2.2.2 xb sv ys key val hSd hperm hh hkr, ← slotsDen_length hSd,
        (hS X X5).2.1 d n dt (hp _ (h2.trans (h3.trans (h4.trans h5)))), ← collD_count (hp _ (TermTable.Le.refl _))]
      exact Iff.rfl
    obtain ⟨sv, ys, hSd, hperm, hh⟩ := (hS X X5).2.2 xb (Rel.le (h1.trans X1) hb)
    have hkr := ((rel_sorted? (hkt X X3).2 key).1 (Rel.le (h1.trans X1) hk)).2
    have hvr := ((rel_sorted? (hvt X X4).2 val).1 (Rel.le (h1.trans X1) hv)).2
    obtain ⟨sv', ys', hSd', hl', hw', hperm', hh'⟩ := (hSc X X6).2.2.2.1 xb sv ys key val hSd (slotsDen_widths hSd)
      hperm hh hkr hvr hcx
    have hl : sv'.length = n := by
      rw [hl', ← (hS X X5).2.1 d n dt (hp _ (h2.trans (h3.trans (h4.trans h5)))), slotsDen_length hSd]
    cases u'
    exact table_mk (hp X X1) (hr X hX).1 ((hr X hX).2 M _ hSd') hl hw' hperm' hh'
  case bagFromList =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨si, u⟩ _ ⟨hvi, _⟩ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.list ((Ty.param 0).inst args)) [(Ty.param 0).inst args] = .ok p)
      fun _ h _ _ => h) fun p st1 h1 hp => ?_
    obtain ⟨dl, nl, dt⟩ := p
    dsimp only
    have hso := slotsOf_made (n := nl) (dt := dt) (ss := [L.sort ((Ty.param 0).inst args)]) ((hvi si rfl).le h1)
    refine MadeOk.bind (MadeOk.ofB hso) fun S st2 h2 hS => ?_
    refine (collOf_made (EBag (T := T) L ((Ty.param 0).inst args)) (hS _ (TermTable.Le.refl _)).1).mono fun X rc hX hrc => ?_
    have X2 := (collOf_made (L := L) (T := T) (EBag (T := T) L ((Ty.param 0).inst args)) (hS _ (TermTable.Le.refl _)).1).1.trans hX
    have X1 := h2.trans X2
    refine ⟨⟨hrc.2.1, fun _ e => Option.some.inj e ▸ hrc.1, fun ⟨xs, u'⟩ ⟨hxs, _⟩ hcx => ?_⟩,
      fun ⟨xs, u'⟩ _ ⟨hxs, _⟩ _ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨sv, hden, hl, hw, hh⟩ := list_view (Rel.le (h1.trans X1) hxs) (hp X X1)
      have hSd := (hS X X2).2.2 M sv hden hl hw
      rw [hrc.2.2.2 M sv hSd hw, ← holds2_length hh]
      exact Iff.rfl
    obtain ⟨sv, hden, hl, hw, hh⟩ := list_view (Rel.le (h1.trans X1) hxs) (hp X X1)
    have hSd := (hS X X2).2.2 M sv hden hl hw
    obtain ⟨d', n', dt', sv', ys', h4', hden', hl', hw', hp', hh'⟩ := hrc.2.2.1 M sv xs hSd hw hh hcx
    cases u'
    exact bag_mk h4' hrc.1 hden' hl' hw' hp' hh'
  case tableFromList =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨si, u⟩ _ ⟨hvi, _⟩ => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args)) [(Ty.param 0).inst args, (Ty.param 1).inst args] = .ok p)
      fun _ h _ _ => h) fun p st1 h1 hp => ?_
    obtain ⟨d, n, dt⟩ := p
    dsimp only
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ p => collD L T (.list (.tuple [(Ty.param 0).inst args, (Ty.param 1).inst args])) [.tuple [(Ty.param 0).inst args, (Ty.param 1).inst args]] = .ok p)
      fun _ h _ _ => h) fun p st2 h2 hpl => ?_
    obtain ⟨dl, nl, dtl⟩ := p
    dsimp only
    refine MadeOk.bind (eqFn_made (M := M) _ st2) fun eq st3 h3 heq => ?_
    refine MadeOk.bind (MadeOk.ofExcept (P := fun _ dp => tupleD L T [(Ty.param 0).inst args, (Ty.param 1).inst args] = .ok dp) fun _ h _ _ => h)
      fun dp st4 h4 hdp => ?_
    refine MadeOk.bind (emptySlots_made (L := L) (T := T) _ n st4) fun S0 st5 h5 hS0 => ?_
    have hso := slotsOf_made (n := nl) (dt := dtl) (ss := [.dt dp]) (st := st5)
      ((hvi si rfl).le (h1.trans (h2.trans (h3.trans (h4.trans h5)))))
    refine MadeOk.bind (MadeOk.ofB hso) fun P st6 h6 hP => ?_
    refine MadeOk.bind (MadeOk.ofB (putFrom_made (heq _ (TermTable.Le.refl _)).2 d dt dp
      (tupleD_ok (hdp _ (TermTable.Le.refl _))) (h4.trans (h5.trans h6)) (hP _ (TermTable.Le.refl _)).1
      ((hS0 _ h6).1))) fun Sc st7 h7 hSc => ?_
    obtain ⟨S, c⟩ := Sc
    dsimp only
    refine MadeOk.bind (MadeOk.ofB (slotsTerm_made (d := L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) (dt := dt)
      (hSc _ (TermTable.Le.refl _)).1)) fun r st8 h8 hr => MadeOk.pure fun X hX => ?_
    have X7 := h8.trans hX
    have X6 := h7.trans X7
    have X5 := h6.trans X6
    have X4 := h5.trans X5
    have X3 := h4.trans X4
    have X2 := h3.trans X3
    have X1 := h2.trans X2
    refine ⟨⟨(hSc X X7).2.1, fun _ e => Option.some.inj e ▸ (hr X hX).1, fun ⟨xs, u'⟩ ⟨hxs, _⟩ hcx => ?_⟩,
      fun ⟨xs, u'⟩ _ ⟨hxs, _⟩ _ => ⟨?_, fun _ => frel_of_notFn rfl _ _ _⟩⟩
    rotate_right
    · obtain ⟨lv, hden, hl, hw, hh⟩ := list_view (Rel.le (h1.trans X1) hxs) (hpl X X2)
      have hPd := (hP X X6).2.2 M lv hden hl hw
      obtain ⟨vs, hvl, hS0d⟩ := (hS0 X X5).2 M
      rw [(hSc X X7).2.2.2.2 lv xs Builtin.tableEmpty (List.replicate n (false, vs)) [] hPd hh hS0d
        (fun p hp => by simp only [List.mem_replicate] at hp; rw [hp.2, hvl]; rfl) (List.Perm.refl _)
        (by simp [Holds2, occupied_empty, Forall2]), List.length_replicate, ← collD_count (hp _ (TermTable.Le.refl _))]
      exact Iff.rfl
    obtain ⟨lv, hden, hl, hw, hh⟩ := list_view (Rel.le (h1.trans X1) hxs) (hpl X X2)
    have hPd := (hP X X6).2.2 M lv hden hl hw
    obtain ⟨vs, hvl, hS0d⟩ := (hS0 X X5).2 M
    obtain ⟨sv', ys', hSd', hl', hw', hperm', hh'⟩ := (hSc X X7).2.2.2.1 lv xs
      Builtin.tableEmpty (List.replicate n (false, vs)) [] hPd hh hS0d
      (fun p hp => by simp only [List.mem_replicate] at hp; rw [hp.2, hvl]; rfl) (List.Perm.refl _)
      (by simp [Holds2, occupied_empty, Forall2]) hcx
    cases u'
    exact table_mk (hp X X1) (hr X hX).1 ((hr X hX).2 M _ hSd') (by simpa using hl') hw' hperm' hh'
  case requestExternalCommand =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sn, sx, cf, u⟩ _ ⟨_, hvx, hvf, _⟩ => ?_
    refine MadeOk.bind (MadeOk.sortedE hvx) fun it st1 h1 hit => ?_
    refine MadeOk.bind (externalT_made (L := L) (T := T) (hit _ (TermTable.Le.refl _)).1 (fun _ h => nomatch h)
      (TermTable.AllValid.le hvf h1)) fun t st2 h2 ht => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun c st3 h3 hc => MadeOk.pure fun X hX => ?_
    have X2 := h3.trans hX
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, (ht X X2).1, fun ⟨nm, x, f, u'⟩ ⟨hn, hx, hf, _⟩ _ => ?_⟩,
      fun _ _ _ _ => tt_fits rfl (holds_of_true (hc X hX).2)⟩
    change nm = sn at hn
    replace hf : ClosureRel X M L f cf := closureRel_le (h1.trans X1) hf
    obtain ⟨htv, d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, hden⟩ := ht X X2
    have hd0 := Prim.structureFreeOf hp rfl
    have hi := ((rel_sorted? (hit X X1).2 x).1 (Rel.le (h1.trans X1) hx)).2
    refine ⟨htv, d, n, hd, k, _, _, hk, hden M, hn, rfl, rfl, rfl, hf.2.1, hf.2.2.1, _, _, _, rfl, ?_, ?_, ?_⟩
    · have hdi := (Ty.isStructureFree_inst hd0 (.param 1)).trans rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩
    · exact ⟨de, m, hde, rfl⟩
  case requestExternalQuery =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨⟨sn, cg⟩, sx, cf, u⟩ _ ⟨hvg, hvx, hvf, _⟩ => ?_
    refine MadeOk.bind (MadeOk.sortedE hvx) fun it st1 h1 hit => ?_
    refine MadeOk.bind (externalT_made (L := L) (T := T) (hit _ (TermTable.Le.refl _)).1
      (TermTable.AllValid.le hvg h1) (TermTable.AllValid.le hvf h1)) fun t st2 h2 ht => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun c st3 h3 hc => MadeOk.pure fun X hX => ?_
    have X2 := h3.trans hX
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, (ht X X2).1, fun ⟨⟨nm, g⟩, x, f, u'⟩ ⟨⟨hn, hg⟩, hx, hf, _⟩ _ => ?_⟩,
      fun _ _ _ _ => tt_fits rfl (holds_of_true (hc X hX).2)⟩
    replace hf : ClosureRel X M L f cf := closureRel_le (h1.trans X1) hf
    replace hg : ClosureRel X M L g cg := closureRel_le (h1.trans X1) hg
    obtain ⟨htv, d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, hden⟩ := ht X X2
    have hd0 := Prim.structureFreeOf hp rfl
    have hi := ((rel_sorted? (hit X X1).2 x).1 (Rel.le (h1.trans X1) hx)).2
    refine ⟨htv, d, n, hd, k, _, _, hk, hden M, hn, rfl, rfl, rfl, hf.2.1, hf.2.2.1, _, _, _, rfl, ?_, ?_, ?_⟩
    · have hdi := (Ty.isStructureFree_inst hd0 (.param 1)).trans rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩
    · exact ⟨hg.2.1, hg.2.2.1, de, m, _, hg.2.2.1 ▸ hde, rfl, hg.2.2.2⟩
  case requestCommand | requestQuery =>
    simp only [primCode] at h; cases h
    refine rel_frel_fn fun st ⟨sn, sx, cf, u⟩ _ ⟨_, hvx, hvf, _⟩ => ?_
    refine MadeOk.bind (MadeOk.sortedE hvx) fun it st1 h1 hit => ?_
    refine MadeOk.bind (ownT_made (L := L) (T := T) (hit _ (TermTable.Le.refl _)).1
      (TermTable.AllValid.le hvf h1)) fun t st2 h2 ht => ?_
    refine MadeOk.bind (MadeOk.ofB tt_made) fun c st3 h3 hc => MadeOk.pure fun X hX => ?_
    have X2 := h3.trans hX
    have X1 := h2.trans X2
    refine ⟨⟨(hc X hX).1, (ht X X2).1, fun ⟨cmd, x, f, u'⟩ ⟨hn, hx, hf, _⟩ _ => ?_⟩,
      fun _ _ _ _ => tt_fits rfl (holds_of_true (hc X hX).2)⟩
    change cmd.1.handle = sn at hn
    replace hf : ClosureRel X M L f cf := closureRel_le (h1.trans X1) hf
    obtain ⟨htv, d, n, k, da, hd, hk, ⟨m', hda⟩, hden⟩ := ht X X2
    have hd0 := Prim.structureFreeOf hp rfl
    have hi := ((rel_sorted? (hit X X1).2 x).1 (Rel.le (h1.trans X1) hx)).2
    refine ⟨htv, d, n, hd, k, _, _, hk, hden M, hn, rfl, rfl, hf.2.1, hf.2.2.1, _, _, rfl, ?_, ?_⟩
    · have hdi := (Ty.isStructureFree_inst hd0 (.param 2)).trans rfl
      exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
    · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩
  all_goals simp [primCode] at h

end

end Tazuna.Smt
