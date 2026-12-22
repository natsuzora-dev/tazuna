import Tazuna.Smt.Encode.PrimTables

/-! The claims of the built-ins that look a key up, require a condition, or make a request. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- What a function's code answers at one term. -/
theorem CodeIn.item_keeps {a r : Ty} (ha : a.termCoded = true) {f : CodeIn L (.fn [a] r) t} {g : (Ty.fn [a] r).den T}
    (hf : Rel M L t (.fn [a] r) g f.val) (x : TmIn t (L.sort a)) :
    KeepsOk (f.app (.cons (.ofTerm ha x) .nil)) fun X o => ∀ v : a.den T, RelV L a v (X.den M x.id) →
      (X.Holds M o.2.tm → Rel M L X r (g (v, ())) o.1.val) ∧
      ∀ φ, FRel M L t (.fn [a] r) g φ f.val → (X.Holds M o.2.tm ↔ (φ (v, ()) (Fitting.dflt _, ())).1) := by
  intro X hX o eo v hv
  have hs : Rels M L t [a] (v, ()) (CodesIn.cons (.ofTerm ha x) .nil).val :=
    ⟨(rel_ofTerm (h := ha) (.refl _)).2 (by rw [TmIn.den_at x ((Grown.le _).trans hX) M] at hv; exact hv), trivial⟩
  have h := CodeIn.app_keeps hf _ (v, ()) hs X hX o eo
  exact ⟨h.1, fun φ hφ => (h.2 φ (Fitting.dflt _, ()) hφ ⟨frel_of_notFn (Ty.notFn_of_termCoded ha) _ _ _, trivial⟩).1⟩

/-- A choice between two results, each with its condition: the second always answers. -/
theorem choose_keeps {r : Ty} {hr : r.termCoded = true} {c : TmIn t .bool} {v : CondIn L r t} {err : TmIn t (L.sort r)} (b : Bool) :
    (chooseT c v err hr).Keeps fun X o =>
      X.den M c.id = .bool b → (X.Holds M o.2.tm ↔ if b then X.Holds M v.2.tm else True) ∧
        ∀ y : r.den T, RelV L r y (if b then X.den M (v.1.term hr).id else X.den M err.id) → Rel M L X r y o.1.val :=
  .bind (ite_keeps _ _ _) fun h1 x hx => .bind (lit_keeps true) fun h2 tr htr => .bind (ite_keeps _ _ _) fun h3 g hg X hX hc => by
    have hg := hg X hX M
    have hx := hx X (h2.trans (h3.trans hX)) M
    simp only [TmIn.lift_id, hc, Val.toBool] at hg hx
    refine ⟨?_, fun y hy => (rel_ofTerm (h := hr) hX).2 ?_⟩
    · cases b
      · simp only [Bool.false_eq_true, ite_false] at hg ⊢
        exact iff_true_intro (congrArg Val.toBool (hg.trans (htr X (h3.trans hX) M)))
      · simp only [ite_true] at hg ⊢
        exact iff_of_eq (congrArg (fun v => Val.toBool v = true) hg)
    · rw [TmIn.lift_id, hx]; exact hy

theorem require_ok : PrimOk T M L .require := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (c, e, n, _) ⟨hc, he, hn, _⟩ => .bind (CodeIn.app_keeps (f := xs.tl.tl.hd) hn .nil () trivial) fun h1 v hv =>
    termOf_keeps (T := T) (M := M) fun r _ hr => .bind (adt_keeps M (i := 1) (args := [argOf args 0, argOf args 1]) ⟨1, by simp⟩) fun h2 err herr =>
    .ofG <| .mono (choose_keeps (T := T) (M := M) (Ty.toBool c)) fun X hX h => ?_
  have hX := (Grown.le _).trans hX
  obtain ⟨hex, hrel⟩ := h (Rel.bool (c := xs.hd) hc (h1.trans (h2.trans hX)))
  have hv := hv X (by le_chain)
  have he := hr X (h2.trans hX) e (Rel.le (h1.trans (h2.trans hX)) he)
  refine ⟨fun h => hrel _ ?_, fun φs hs => hex.trans ?_⟩
  · show RelV L (Ty.result _ _) (if Ty.toBool c then n () else Ty.error e) _
    cases hb : Ty.toBool c
    · exact herr X hX (e, ()) ⟨_, _, rfl, he, rfl⟩
    · rw [hb] at hex
      exact (rel_term (c := v.1) rfl _ (h2.trans hX)).1 (hv.1 (hex.1 h))
  · show (if Ty.toBool c = true then _ else True) ↔ if Ty.toBool c = true then (φs.2.2.1 () ()).1 else True
    cases Ty.toBool c
    · exact Iff.rfl
    · exact (hv.2 φs.2.2.1 () hs.2.2.1 trivial).1

theorem tableGet_ok : PrimOk T M L .tableGet := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (x, k, _) ⟨hx, hk, _⟩ => termOf_keeps (T := T) (M := M) fun kt _ hkt => .bind (lookupCode_keeps (T := T) (M := M) _ _) fun h1 r hr =>
    .bind (adt_keeps M (i := 1) (args := [argOf args 1, Ty.nil]) ⟨0, by simp⟩) fun h2 ok hok =>
    .bind (adt_keeps M (i := 0) (args := []) ⟨0, by simp⟩) fun h3 nil hnil =>
    .bind (adt_keeps M (i := 1) (args := [argOf args 1, Ty.nil]) ⟨1, by simp⟩) fun h4 err herr => one_keeps ((ite_keeps _ _ _).mono fun X hX h => ?_)
  have hX := (Grown.le _).trans hX
  obtain ⟨hhit, hval⟩ := hr X (by le_chain) x k (Rel.term (c := xs.hd) hx rfl (by le_chain)) (hkt X (by le_chain) k (Rel.le (by le_chain) hk))
  rw [h M]
  simp only [Prim.den, Ty.eqV_eq, TmIn.lift_id, hhit]
  change RelV L (Ty.result _ _) (match lookupBy (Ty.deq T _) k x.1 with
    | some v => Ty.ok v
    | none => Ty.error (e := Ty.nil) (.inl ())) _
  cases hl : lookupBy (Ty.deq T _) k x.1 with
  | none => exact herr X hX (.inl (), ()) ⟨_, _, rfl, hnil X (by le_chain) () rfl, rfl⟩
  | some v => exact hok X (by le_chain) (v, ()) ⟨_, _, rfl, hval v hl, rfl⟩

theorem tableLookup_ok : PrimOk T M L .tableLookup := by
  intro pl args hp t s h X; cases h
  refine rel_closed rfl ?_
  refine fun xs (x, k, e, n, _) ⟨hx, hk, he, hn, _⟩ => termOf_keeps (T := T) (M := M) fun kt _ hkt =>
    .bind (lookupCode_keeps (T := T) (M := M) _ _) fun h1 r hr => .needs fun hv1 =>
    .bind (CodeIn.item_keeps hv1 (Rel.le h1 hn) r.2) fun h2 v hv =>
    termOf_keeps (T := T) (M := M) fun rj _ hrj => .bind (adt_keeps M (i := 1) (args := [argOf args 2, argOf args 3]) ⟨1, by simp⟩) fun h3 err herr =>
    .ofG <| .mono (choose_keeps (T := T) (M := M) (lookupBy (Ty.deq T _) k x.1).isSome) fun X hX h => ?_
  have hX := (Grown.le _).trans hX
  have hX2 := h2.trans (h3.trans hX)
  have hk := hkt X (h1.trans hX2) k (Rel.le (h1.trans hX2) hk)
  have hx := Rel.term (c := xs.hd) hx rfl (h1.trans hX2)
  obtain ⟨hhit, hval⟩ := hr X hX2 x k hx hk
  obtain ⟨hex, hrel⟩ := h hhit
  have hv := hv X (by le_chain)
  have he := hrj X (h3.trans hX) e (Rel.le (h1.trans (h2.trans (h3.trans hX))) he)
  refine ⟨fun h => hrel _ ?_, fun φs hs => hex.trans ?_⟩
  · simp only [Prim.den, Ty.eqV_eq]
    change RelV L (Ty.result _ _) (match lookupBy (Ty.deq T _) k x.1 with
      | some v => n (v, ())
      | none => Ty.error e) _
    cases hl : lookupBy (Ty.deq T _) k x.1 with
    | none => exact herr X hX (e, ()) ⟨_, _, rfl, he, rfl⟩
    | some w =>
      rw [hl] at hex
      exact (rel_term (c := v.1) rfl _ (h3.trans hX)).1 ((hv w (hval w hl)).1 (hex.1 h))
  · show _ ↔ (match lookupBy (Ty.deq T _) k x.1 with
      | some v => (φs.2.2.2.1 (v, ()) (Fitting.dflt _, ())).1
      | none => True)
    cases hl : lookupBy (Ty.deq T _) k x.1 with
    | none => exact Iff.rfl
    | some w => exact (hv w (hval w hl)).2 φs.2.2.2.1 (FRel.le h1 hs.2.2.2.1)
end Tazuna.Smt
