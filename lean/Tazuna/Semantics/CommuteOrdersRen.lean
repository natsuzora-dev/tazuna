import Tazuna.Semantics.CommuteOrders
import Tazuna.Semantics.StepShift

/-! `commuteOrders` reads steps in progress that a renaming `step_ren` takes relates alike (`commuteOrders_ren`): the
runs it compares relate under the same renaming (`runOwn_ren`, `canonOther_ren`), and two terms it compares stay
equal or unequal once both sides' names are renamed (`accTerm_transport`). A term reads a value only through its
type, so the terms carry the types of the values whose types differ between items (`Ty.term`): equal terms then read
values of one type, and a renaming acts on both alike. explore checks a commute target at the states it keeps, so
this carries its check to every state a run reaches. -/

namespace Tazuna.Ir

open Tazuna.Ir Tazuna.Ir.Step

attribute [local instance] lexOrd

section Lists
variable {α γ : Type} {r : α → α → Prop} {f g f' g' : α → γ}

/-- Lists whose images are equal have related lists' images equal, where related items with equal images have
equal images. -/
theorem map_transport (ht : ∀ a a' b b', r a a' → r b b' → f a = g b → f' a' = g' b') :
    {xs xs' ys ys' : List α} → Forall2 r xs xs' → Forall2 r ys ys' → xs.map f = ys.map g → xs'.map f' = ys'.map g'
  | [], [], [], [], _, _, _ => rfl
  | a :: xs, a' :: xs', b :: ys, b' :: ys', ⟨h1, hs⟩, ⟨h2, hs'⟩, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨ht _ _ _ _ h1 h2 h.1, map_transport ht hs hs' h.2⟩
  | [], [], _ :: _, _, _, _, h | _ :: _, _, [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ | _, _, [], _ :: _, _, h, _
  | _, _, _ :: _, [], _, h, _ => h.elim

variable [Ord γ] [Std.TransOrd γ] [Std.LawfulEqOrd γ]

/-- The multiset version of `map_transport`. -/
theorem sort_transport (ht : ∀ a a' b b', r a a' → r b b' → f a = g b → f' a' = g' b') {xs xs' ys ys' : List α}
    (hx : Multi r xs xs') (hy : Multi r ys ys') (h : ErlangTerm.sort (xs.map f) = ErlangTerm.sort (ys.map g)) :
    ErlangTerm.sort (xs'.map f') = ErlangTerm.sort (ys'.map g') := by
  have hm := multi_of_perm_map xs ys ((ErlangTerm.sort_eq_iff _ _).1 h)
  have hc := (hx.flip.comp hm).comp hy
  exact (ErlangTerm.sort_eq_iff _ _).2 (perm_map_of_multi
    (hc.imp fun a' b' ⟨b, ⟨a, hxa, hab⟩, hby⟩ => ht a a' b b' hxa hby hab))

end Lists

theorem Dsl.idxOf_inj {k k' : Dsl} (h : Dsl.all.idxOf k = Dsl.all.idxOf k') : k = k' := by
  have hk := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (Dsl.mem_all k))
  have hk' := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (Dsl.mem_all k'))
  simp only [h] at hk
  exact hk.symm.trans hk'

mutual
theorem Ty.term_inj : (t : Ty) → {t' : Ty} → Ty.term t = Ty.term t' → t = t'
  | .int, t', h | .str, t', h | .id, t', h | .span, t', h | .bool, t', h => by cases t' <;> first | rfl | (simp [Ty.term] at h)
  | .point u, t', h => by
    cases t' <;> simp [Ty.term] at h
    rename_i u'
    cases u <;> cases u' <;> simp_all
  | .param k, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Int.ofNat_inj.1 h]
  | .list a, t', h => by
    cases t' <;> simp [Ty.term] at h
    exact congrArg Ty.list (Ty.term_inj a h)
  | .bag a, t', h => by
    cases t' <;> simp [Ty.term] at h
    exact congrArg Ty.bag (Ty.term_inj a h)
  | .table a b, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Ty.term_inj a h.1, Ty.term_inj b h.2]
  | .tuple ts, t', h => by
    cases t' <;> simp [Ty.term] at h
    exact congrArg Ty.tuple (Ty.terms_inj ts h)
  | .fn ps r, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Ty.terms_inj ps h.1, Ty.term_inj r h.2]
  | .adt i args vs, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Int.ofNat_inj.1 h.1, Ty.terms_inj args h.2.1, Ty.termss_inj vs h.2.2]
  | .dsl k args, t', h => by
    cases t' <;> simp [Ty.term] at h
    rw [Dsl.idxOf_inj (Int.ofNat_inj.1 h.1), Ty.terms_inj args h.2]
theorem Ty.terms_inj : (ts : List Ty) → {ts' : List Ty} → Ty.terms ts = Ty.terms ts' → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.terms] at h
  | t :: ts, t' :: ts', h => by
    simp only [Ty.terms, List.cons.injEq] at h
    rw [Ty.term_inj t h.1, Ty.terms_inj ts h.2]
theorem Ty.termss_inj : (vs : List (List Ty)) → {vs' : List (List Ty)} → Ty.termss vs = Ty.termss vs' → vs = vs'
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.termss] at h
  | ts :: vs, ts' :: vs', h => by
    simp only [Ty.termss, List.cons.injEq, ErlangTerm.list.injEq] at h
    rw [Ty.terms_inj ts h.1, Ty.termss_inj vs h.2]
end

section Canon
variable {R : ValRen} {σ1 σ2 σ1' σ2' : Nat → Nat}

theorem ValRen.point_det {u : TimeUnit} {a b b' : Int} (h : R.point u a b) (h' : R.point u a b') : b = b' := by
  cases u with
  | day => exact h.symm.trans h'
  | ms =>
    simp only [ValRen.point] at h h'
    omega

mutual
/-- Two values whose terms are equal have related values' terms equal, where the counters' renamings meet as the
renaming `R` relates them (`hσ`): `Ty.canonBy` reads a counter only through `σ`, an instant as moved by `R` on both
sides, and a bag or table as a multiset. -/
theorem Ty.canonBy_transport (hσ : ∀ {c c' d d'}, R.rel c c' → R.rel d d' → σ1 c = σ2 d → σ1' c' = σ2' d') : (t : Ty) → {x x' y y' : t.den0} → Ty.rel0 R t x x' → Ty.rel0 R t y y' →
    Ty.canonBy σ1 0 t x = Ty.canonBy σ2 0 t y → Ty.canonBy σ1' 0 t x' = Ty.canonBy σ2' 0 t y'
  | .int, _, _, _, _, hx, hy, h | .str, _, _, _, _, hx, hy, h | .span, _, _, _, _, hx, hy, h => by
    cases hx; cases hy; exact h
  | .bool, x, _, y, _, hx, hy, h => by
    cases hx; cases hy; cases x <;> cases y <;> first | rfl | exact absurd h (by simp [Ty.canonBy])
  | .point .ms, x, _, y, _, hx, hy, h => by
    have e : x = y := by have e := ErlangTerm.int.inj h; rwa [Int.add_zero, Int.add_zero] at e
    subst e
    show ErlangTerm.int (_ + 0) = ErlangTerm.int (_ + 0)
    rw [ValRen.point_det hx hy]
  | .point .day, _, _, _, _, hx, hy, h => by
    have e : _ = _ := ErlangTerm.int.inj h
    subst e
    exact congrArg ErlangTerm.int (ValRen.point_det hx hy)
  | .list t, _, _, _, _, hx, hy, h => by
    simp only [Ty.canonBy, ErlangTerm.list.injEq] at h ⊢
    exact map_transport (r := Ty.rel0 R t) (fun _ _ _ _ ha hb e => Ty.canonBy_transport hσ t ha hb e) hx hy h
  | .bag t, _, _, _, _, hx, hy, h => by
    simp only [Ty.canonBy, ErlangTerm.list.injEq] at h ⊢
    exact sort_transport (r := Ty.rel0 R t) (fun _ _ _ _ ha hb e => Ty.canonBy_transport hσ t ha hb e) hx hy h
  | .table k v, x, x', y, y', hx, hy, h => by
    simp only [Ty.canonBy, ErlangTerm.map.injEq, map_fst_snd_iff] at h ⊢
    exact sort_transport (fun _ _ _ _ ha hb e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨Ty.canonBy_transport hσ k ha.1 hb.1 e.1, Ty.canonBy_transport hσ v ha.2 hb.2 e.2⟩) hx hy h
  | .tuple ts, _, _, _, _, hx, hy, h => by
    simp only [Ty.canonBy, ErlangTerm.tuple.injEq] at h ⊢
    exact Ty.canonsBy_transport hσ ts hx hy h
  | .adt _ _ vs, _, _, _, _, hx, hy, h => Ty.canonAltsBy_transport hσ 0 vs hx hy h
  | .fn .., _, _, _, _, _, _, _ | .param _, _, _, _, _, _, _, _ => rfl
  | .id, _, _, _, _, hx, hy, h => by
    rcases hx with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩ <;>
      rcases hy with ⟨s', rfl, rfl⟩ | ⟨d, d', j, hd, rfl, rfl⟩
    · exact h
    · cases h
    · cases h
    · simp only [Ty.canonBy, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.ofNat_inj, and_true] at h ⊢
      exact ⟨hσ hc hd h.1, h.2⟩
  | .dsl k _, _, _, _, _, hx, hy, h => by
    cases k <;> first
      | rfl
      | exact congrArg (fun n : Nat => ErlangTerm.int n) (hσ hx hy (Int.ofNat_inj.1 (ErlangTerm.int.inj h)))
theorem Ty.canonsBy_transport (hσ : ∀ {c c' d d'}, R.rel c c' → R.rel d d' → σ1 c = σ2 d → σ1' c' = σ2' d') : (ts : List Ty) → {x x' y y' : (Ty.semsWith Dsl.base ts).1} →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x x' → Ty.relsWith Dsl.base (Dsl.rel0 R) R ts y y' →
    Ty.canonsBy σ1 0 ts x = Ty.canonsBy σ2 0 ts y → Ty.canonsBy σ1' 0 ts x' = Ty.canonsBy σ2' 0 ts y'
  | [], _, _, _, _, _, _, _ => rfl
  | t :: ts, (_, _), (_, _), (_, _), (_, _), ⟨hx, hxs⟩, ⟨hy, hys⟩, h => by
    simp only [Ty.canonsBy, List.cons.injEq] at h ⊢
    exact ⟨Ty.canonBy_transport hσ t hx hy h.1, Ty.canonsBy_transport hσ ts hxs hys h.2⟩
theorem Ty.canonAltsBy_transport (hσ : ∀ {c c' d d'}, R.rel c c' → R.rel d d' → σ1 c = σ2 d → σ1' c' = σ2' d') (k : Nat) : (vs : List (List Ty)) → {x x' y y' : (Ty.semAltsWith Dsl.base vs).1} →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x x' → Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs y y' →
    Ty.canonAltsBy σ1 0 k vs x = Ty.canonAltsBy σ2 0 k vs y → Ty.canonAltsBy σ1' 0 k vs x' = Ty.canonAltsBy σ2' 0 k vs y'
  | [], x, _, _, _, _, _, _ => nomatch x
  | fs :: _, .inl _, .inl _, .inl _, .inl _, hx, hy, h => by
    simp only [Ty.canonAltsBy, ErlangTerm.tuple.injEq, List.cons.injEq, true_and] at h ⊢
    exact Ty.canonsBy_transport hσ fs hx hy h
  | _ :: vs, .inr _, .inr _, .inr _, .inr _, hx, hy, h => Ty.canonAltsBy_transport hσ (k + 1) vs hx hy h
  | _ :: vs, .inl _, .inl _, .inr y, .inr _, _, _, h => by
    obtain ⟨m, hm, rest, ht⟩ := Ty.canonAltsBy_tag σ2 0 (k + 1) vs y
    simp only [Ty.canonAltsBy, ht, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.ofNat_inj] at h
    omega
  | _ :: vs, .inr x, .inr _, .inl _, .inl _, _, _, h => by
    obtain ⟨m, hm, rest, ht⟩ := Ty.canonAltsBy_tag σ1 0 (k + 1) vs x
    simp only [Ty.canonAltsBy, ht, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.ofNat_inj] at h
    omega
  | _ :: _, .inl _, .inr _, _, _, hx, _, _ | _ :: _, .inr _, .inl _, _, _, hx, _, _
  | _ :: _, _, _, .inl _, .inr _, _, hx, _ | _ :: _, _, _, .inr _, .inl _, _, hx, _ => hx.elim
end

end Canon

section Terms
variable {v : ServiceV} {R : Renaming} {σ1 σ2 σ1' σ2' τ1 τ2 τ1' τ2' : Nat → Nat}
  (hσ : ∀ {c c' d d'}, R.ctr.rel c c' → R.ctr.rel d d' → σ1 c = σ2 d → σ1' c' = σ2' d')

include hσ

theorem funTerm_transport {t u : Ty} {f f' : Fun t} {g g' : Fun u} (hf : Fun.Rel R.ctr f f') (hg : Fun.Rel R.ctr g g')
    (h : funTerm σ1 f = funTerm σ2 g) : funTerm σ1' f' = funTerm σ2' g' := by
  obtain ⟨e1, rfl, he1⟩ := hf
  obtain ⟨e2, rfl, he2⟩ := hg
  obtain ⟨⟨Γ1, ⟨s1, G1, d1, hΓ1, b1⟩, x1⟩, ht1⟩ := f
  obtain ⟨⟨Γ2, ⟨s2, G2, d2, hΓ2, b2⟩, x2⟩, ht2⟩ := g
  simp only [funTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h ⊢
  obtain ⟨hs, hT, hc⟩ := h
  cases Ty.term_inj _ hT
  exact ⟨hs, rfl, Ty.canonBy_transport hσ _ he1 he2 hc⟩

theorem wireTerm_transport {w w' x x' : WireVal} (hw : WireVal.Rel R.ctr w w') (hx : WireVal.Rel R.ctr x x')
    (h : wireTerm σ1 w = wireTerm σ2 x) : wireTerm σ1' w' = wireTerm σ2' x' := by
  cases hw with
  | mk hw =>
    cases hx with
    | mk hx =>
      simp only [wireTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h ⊢
      obtain ⟨hT, hc⟩ := h
      cases Ty.term_inj _ hT
      exact ⟨rfl, Ty.canonBy_transport hσ _ hw hx hc⟩

theorem requesterTerm_transport {a a' b b' : Requester} (ha : Requester.Rel R.ctr a a') (hb : Requester.Rel R.ctr b b')
    (h : requesterTerm σ1 a = requesterTerm σ2 b) : requesterTerm σ1' a' = requesterTerm σ2' b' := by
  cases ha <;> cases hb <;> simp only [requesterTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true, List.nil_eq,
    reduceCtorEq, and_false] at h ⊢
  · exact ⟨h.1, wireTerm_transport hσ (by assumption) (by assumption) h.2⟩
  · exact h

theorem requestTerm_transport {e : Ty} {r r' q q' : RequestV e} (hr : RequestV.Rel R.ctr r r')
    (hq : RequestV.Rel R.ctr q q') (h : requestTerm σ1 (funTerm σ1) r = requestTerm σ2 (funTerm σ2) q) :
    requestTerm σ1' (funTerm σ1') r' = requestTerm σ2' (funTerm σ2') q' := by
  cases hr with
  | mk n i o j hv he ha =>
    cases hq with
    | mk n' i' o' j' hv' he' ha' =>
      simp only [requestTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h ⊢
      obtain ⟨hn, hT, hO, hJ, hc, hens, hon⟩ := h
      cases Ty.term_inj _ hT
      refine ⟨hn, rfl, hO, hJ, Ty.canonBy_transport hσ _ hv hv' hc, ?_, funTerm_transport hσ ha ha' hon⟩
      cases he <;> cases he' <;> simp only [Ensures.get?, Option.toList, List.map_nil, List.map_cons, ErlangTerm.list.injEq,
        List.cons.injEq, and_true, reduceCtorEq] at hens ⊢
      · exact funTerm_transport hσ (by assumption) (by assumption) hens

theorem ownTerm_transport {e : Ty} {a a' b b' : OwnEffectV e} (ha : OwnEffectV.Rel R.ctr a a')
    (hb : OwnEffectV.Rel R.ctr b b') (h : ownTerm σ1 (funTerm σ1) a = ownTerm σ2 (funTerm σ2) b) :
    ownTerm σ1' (funTerm σ1') a' = ownTerm σ2' (funTerm σ2') b' := by
  cases ha <;> cases hb <;> simp only [ownTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true, true_and,
    ErlangTerm.atom.injEq, String.reduceEq, false_and] at h ⊢ <;>
  · obtain ⟨hn, hC, hT, hJ, hc, hf⟩ := h
    cases Ty.term_inj _ hT
    exact ⟨hn, hC, rfl, hJ, Ty.canonBy_transport hσ _ (by assumption) (by assumption) hc,
      funTerm_transport hσ (by assumption) (by assumption) hf⟩

theorem machinesTerm_transport {r e : Ty} : {ms : List (MachineV r e)} → {x x' y y' : Machines ms} →
    Machines.Renaming R.ctr x x' → Machines.Renaming R.ctr y y' → machinesTerm σ1 x = machinesTerm σ2 y →
    machinesTerm σ1' x' = machinesTerm σ2' y'
  | [], .nil, .nil, .nil, .nil, _, _, _ => rfl
  | _ :: _, .cons _ _, .cons _ _, .cons _ _, .cons _ _, hx, hy, h => by
    obtain ⟨hx, hxs⟩ := (hx : Instances.Renaming _ _ _ ∧ Machines.Renaming _ _ _)
    obtain ⟨hy, hys⟩ := (hy : Instances.Renaming _ _ _ ∧ Machines.Renaming _ _ _)
    simp only [machinesTerm, List.cons.injEq, ErlangTerm.list.injEq] at h ⊢
    refine ⟨sort_transport (r := Instance.Rel R.ctr) (fun _ _ _ _ ha hb e => ?_) (Multi.of_forall2 hx)
      (Multi.of_forall2 hy) h.1, machinesTerm_transport hxs hys h.2⟩
    simp only [instTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at e ⊢
    exact ⟨Ty.canonBy_transport hσ _ ha.1 hb.1 e.1, Ty.canonBy_transport hσ _ ha.2 hb.2 e.2⟩

/-- Two steps in progress whose terms are equal have related steps' terms equal, where each side's renamings of
counters and of wire ids meet as `R` relates them. -/
theorem accTerm_transport (hτ : ∀ {i i' j j'}, R.wire.rel i i' → R.wire.rel j j' → τ1 i = τ2 j → τ1' i' = τ2' j')
    {a a' b b' : Acc v} (ha : AccRen R a a') (hb : AccRen R b b')
    (h : accTerm σ1 τ1 (funTerm σ1) a = accTerm σ2 τ2 (funTerm σ2) b) :
    accTerm σ1' τ1' (funTerm σ1') a' = accTerm σ2' τ2' (funTerm σ2') b' := by
  obtain ⟨⟨arec, amach, apend, anow, afr, an⟩, aev, aout, aown⟩ := ha
  obtain ⟨⟨brec, bmach, bpend, bnow, bfr, bn⟩, bev, bout, bown⟩ := hb
  simp only [accTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.list.injEq, ErlangTerm.int.injEq, Int.ofNat_inj, and_true]
    at h ⊢
  obtain ⟨hrec, hmach, hpend, hnow, hfr, hn, hev, hout, hown⟩ := h
  refine ⟨Ty.canonBy_transport hσ _ arec brec hrec, machinesTerm_transport hσ amach bmach hmach, ?_,
    ?_, ?_, ?_, sort_transport (r := Ty.rel0 R.ctr v.event) (fun _ _ _ _ hx hy e => Ty.canonBy_transport hσ _ hx hy e)
      (Multi.of_forall2 aev) (Multi.of_forall2 bev) hev, ?_, ?_⟩
  · refine sort_transport (r := Pending.Rel R) (fun p p' q q' hp hq e => ?_) (Multi.of_forall2 apend)
      (Multi.of_forall2 bpend) hpend
    simp only [ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.ofNat_inj, ErlangTerm.bin.injEq, and_true] at e ⊢
    exact ⟨hτ hp.1 hq.1 e.1, requesterTerm_transport hσ hp.2.1 hq.2.1 e.2.1, by rw [← hp.2.2.1, ← hq.2.2.1]; exact e.2.2.1,
      requestTerm_transport hσ hp.2.2.2 hq.2.2.2 e.2.2.2⟩
  · rw [hnow] at anow; exact ValRen.point_det anow bnow
  · have := afr 0; rw [hfr] at this; exact R.ctr.func this (bfr 0)
  · have := an 0; rw [hn] at this; exact R.wire.func this (bn 0)
  · refine sort_transport (r := OutLine.Rel R) (fun o o' q q' ho hq e => ?_) (Multi.of_forall2 aout)
      (Multi.of_forall2 bout) hout
    simp only [ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.ofNat_inj, ErlangTerm.bin.injEq, and_true] at e ⊢
    exact ⟨hτ ho.1 hq.1 e.1, by rw [← ho.2.1, ← hq.2.1]; exact e.2.1, by rw [← ho.2.2.1, ← hq.2.2.1]; exact e.2.2.1,
      wireTerm_transport hσ ho.2.2.2 hq.2.2.2 e.2.2.2⟩
  · exact sort_transport (r := OwnEffectV.Rel R.ctr) (fun _ _ _ _ hx hy e => ownTerm_transport hσ hx hy e)
      (Multi.of_forall2 aown) (Multi.of_forall2 bown) hown

end Terms

section Anchors
variable {W : PartialBijection}

/-- Ids related to ids from an anchor on are the anchor's other side moved as far. -/
theorem anchor_from {n n' i i' : Nat} (hn : ∀ j, W.rel (n + j) (n' + j)) (h : W.rel i i') (hi : n ≤ i) :
    i' = n' + (i - n) := W.func h (by have := hn (i - n); rwa [Nat.add_sub_cancel' hi] at this)

theorem anchor_below {n n' i i' : Nat} (hn : ∀ j, W.rel (n + j) (n' + j)) (h : W.rel i i') (hi : i < n) : i' < n' := by
  refine Nat.lt_of_not_le fun hi' => ?_
  have := W.inj h (by have := hn (i' - n'); rwa [Nat.add_sub_cancel' hi'] at this)
  omega

/-- Two anchors a renaming relates are moved as far. -/
theorem anchor_offset {n n' m m' : Nat} (hn : ∀ j, W.rel (n + j) (n' + j)) (hm : ∀ j, W.rel (m + j) (m' + j)) :
    m + n' = n + m' := by
  by_cases h : n ≤ m
  · have := anchor_from hn (hm 0) h; simp only [Nat.add_zero] at this; omega
  · have := anchor_from hm (hn 0) (by omega); simp only [Nat.add_zero] at this; omega

theorem swapFn_rel {f f' c c' : Nat} (hf : ∀ j, W.rel (f + j) (f' + j)) (h : W.rel c c') :
    W.rel (swapFn f c) (swapFn f' c') := by
  have h0 := hf 0
  have h1 := hf 1
  simp only [Nat.add_zero] at h0
  unfold swapFn
  by_cases e0 : c = f
  · subst e0; rw [W.func h h0]; simpa using h1
  · by_cases e1 : c = f + 1
    · subst e1; rw [W.func h h1]; simpa using h0
    · have : c' ≠ f' := fun e => e0 (W.inj h (e ▸ h0))
      have : c' ≠ f' + 1 := fun e => e1 (W.inj h (e ▸ h1))
      simp only [ite_false, *]

theorem wireSwap_rel {n n' m m' k k' i i' : Nat} (hn : ∀ j, W.rel (n + j) (n' + j))
    (hm : ∀ j, W.rel (m + j) (m' + j)) (hk : ∀ j, W.rel (k + j) (k' + j)) (h : W.rel i i') :
    W.rel (wireSwap n m k i) (wireSwap n' m' k' i') := by
  have e1 := anchor_offset hn hm
  have e2 := anchor_offset hn hk
  by_cases hlo : i < n ∧ i < m ∧ i < k
  · have := anchor_below hn h hlo.1
    have := anchor_below hm h hlo.2.1
    have := anchor_below hk h hlo.2.2
    unfold wireSwap
    simp only [show ¬ (n ≤ i ∧ i < m) by omega, show ¬ (m ≤ i ∧ i < k) by omega,
      show ¬ (n' ≤ i' ∧ i' < m') by omega, show ¬ (m' ≤ i' ∧ i' < k') by omega, ite_false]
    exact h
  · have hi' : i' + n = i + n' := by
      by_cases a : n ≤ i
      · have := anchor_from hn h a; omega
      · by_cases b : m ≤ i
        · have := anchor_from hm h b; omega
        · have := anchor_from hk h (by omega); omega
    have key : ∀ x, (n ≤ x ∨ m ≤ x ∨ k ≤ x) → W.rel x (x + n' - n) := by
      intro x hx
      rcases hx with hx | hx | hx
      · have := hn (x - n); rw [Nat.add_sub_cancel' hx] at this; rwa [show x + n' - n = n' + (x - n) by omega]
      · have := hm (x - m); rw [Nat.add_sub_cancel' hx] at this; rwa [show x + n' - n = m' + (x - m) by omega]
      · have := hk (x - k); rw [Nat.add_sub_cancel' hx] at this; rwa [show x + n' - n = k' + (x - k) by omega]
    unfold wireSwap
    by_cases c1 : n ≤ i ∧ i < m
    · rw [ite_eq_left c1, ite_eq_left (show n' ≤ i' ∧ i' < m' by omega)]
      rw [show i' + (k' - m') = i + (k - m) + n' - n by omega]
      exact key _ (by omega)
    · rw [ite_eq_right c1, ite_eq_right (show ¬ (n' ≤ i' ∧ i' < m') by omega)]
      by_cases c2 : m ≤ i ∧ i < k
      · rw [ite_eq_left c2, ite_eq_left (show m' ≤ i' ∧ i' < k' by omega)]
        rw [show i' - (m' - n') = i - (m - n) + n' - n by omega]
        exact key _ (by omega)
      · rw [ite_eq_right c2, ite_eq_right (show ¬ (m' ≤ i' ∧ i' < k') by omega)]
        rw [show i' = i + n' - n by omega]
        exact key _ (by omega)

theorem eraseNew_rel_both {n n' i i' j j' : Nat} (hn : ∀ x, W.rel (n + x) (n' + x)) (hi : W.rel i i')
    (hj : W.rel j j') (h : eraseNew n i = eraseNew n j) : eraseNew n' i' = eraseNew n' j' := by
  unfold eraseNew at h ⊢
  by_cases a : i < n <;> by_cases b : j < n <;> simp only [a, b, ite_true, ite_false] at h
  · subst h
    rw [W.func hi hj]
  · omega
  · omega
  · have := anchor_from hn hi (by omega)
    have := anchor_from hn hj (by omega)
    simp only [show ¬ i' < n' by omega, show ¬ j' < n' by omega, ite_false]

end Anchors

section Orders
variable {v : ServiceV} {R : Renaming} {T : List TypeDecl}

theorem withFresh_ren {a a' : Acc v} (ha : AccRen R a a') {k k' : Nat} (hk : ∀ j, R.ctr.rel (k + j) (k' + j)) :
    AccRen R (a.withFresh k) (a'.withFresh k') :=
  ⟨⟨ha.1.1, ha.1.2.1, ha.1.2.2.1, ha.1.2.2.2.1, hk, ha.1.2.2.2.2.2⟩, ha.2⟩

theorem mapWire_ren {a a' : Acc v} (ha : AccRen R a a') {ω ω' : Nat → Nat}
    (hω : ∀ {i i'}, R.wire.rel i i' → R.wire.rel (ω i) (ω' i')) (hinj : ∀ {i j}, ω i = ω j → i = j)
    (hinj' : ∀ {i j}, ω' i = ω' j → i = j) (hlt : ∀ i < a.state.nextId, ω i < a.state.nextId)
    (hlt' : ∀ i < a'.state.nextId, ω' i < a'.state.nextId) : AccRen R (a.mapWire ω hinj hlt) (a'.mapWire ω' hinj' hlt') := by
  obtain ⟨⟨hrec, hmach, hpend, hnow, hfr, hn⟩, hev, hout, hown⟩ := ha
  refine ⟨⟨hrec, hmach, ?_, hnow, hfr, hn⟩, hev, ?_, hown⟩
  · exact forall2_map2 (fun _ _ h => ⟨hω h.1, h.2⟩) hpend
  · exact forall2_map2 (fun _ _ h => ⟨hω h.1, h.2⟩) hout

/-- Related runs' ends read alike under the counter renamings the comparison tries. -/
theorem orderTerm_iff {a0 a0' A A' C C' : Acc v} (ha : AccRen R a0 a0') (hA : AccRen R A A') (hC : AccRen R C C')
    {σ σ' : Nat → Nat} (hσ : (σ = id ∧ σ' = id) ∨ (σ = swapFn a0.state.fresh ∧ σ' = swapFn a0'.state.fresh)) :
    orderTerm σ a0.state.nextId C = orderTerm id a0.state.nextId A ↔
      orderTerm σ' a0'.state.nextId C' = orderTerm id a0'.state.nextId A' := by
  have hf := ha.1.2.2.2.2.1
  have hn := ha.1.2.2.2.2.2
  have fwd : ∀ {c c'}, R.ctr.rel c c' → R.ctr.rel (σ c) (σ' c') := by
    intro c c' h
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact swapFn_rel hf h
  have bwd : ∀ {c c'}, R.ctr.rel c c' → R.ctr.rel (σ c) (σ' c') := fwd
  constructor
  · exact accTerm_transport (fun hc hd e => R.ctr.func (fwd hc) (e ▸ hd))
      (fun hi hj e => eraseNew_rel_both hn hi hj e) hC hA
  · refine accTerm_transport (R := R.inv) (fun {c c' d d'} hc hd e => ?_)
      (fun hi hj e => eraseNew_rel_both (W := R.wire.inv) (fun x => hn x) hi hj e) (accRen_inv hC) (accRen_inv hA)
    exact R.ctr.inj (bwd hc) (e ▸ hd)

theorem sameUpToSwap_ren {a0 a0' A A' C C' : Acc v} (ha : AccRen R a0 a0') (hA : AccRen R A A')
    (hC : AccRen R C C') :
    sameUpToSwap a0.state.fresh a0.state.nextId A C = sameUpToSwap a0'.state.fresh a0'.state.nextId A' C' := by
  simp only [sameUpToSwap, List.any_cons, List.any_nil, Bool.or_false]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  rw [orderTerm_iff ha hA hC (.inl ⟨rfl, rfl⟩), orderTerm_iff ha hA hC (.inr ⟨rfl, rfl⟩)]

variable (ho : Step.Ordered T v) (hmo : R.ctr.Mono)
include ho hmo

theorem canonOther_ren {a0 a0' : Acc v} (ha : AccRen R a0 a0') {e1 e1' e2 e2' : OwnEffectV v.event}
    (h1 : OwnEffectV.Rel R.ctr e1 e1') (h2 : OwnEffectV.Rel R.ctr e2 e2') :
    ExRen R (canonOther T a0 e1 e2) (canonOther T a0' e1' e2') := by
  have hf := ha.1.2.2.2.2.1
  unfold canonOther
  refine (runOwn_ren ho hmo (withFresh_ren ha (from_succ hf)) h2).bind fun c c' hc => ?_
  refine (runOwn_ren ho hmo (withFresh_ren hc hf) h1).bind fun d d' hd => ?_
  exact mapWire_ren (withFresh_ren hd (from_succ (from_succ hf)))
    (wireSwap_rel ha.1.2.2.2.2.2 hc.1.2.2.2.2.2 hd.1.2.2.2.2.2) wireSwap_inj wireSwap_inj (fun _ => wireSwap_lt)
    (fun _ => wireSwap_lt)

/-- `commuteOrders` reads steps in progress and own effects that a renaming keeping the counters' order relates
alike. -/
theorem commuteOrders_ren {a0 a0' : Acc v} (ha : AccRen R a0 a0') {e1 e1' e2 e2' : OwnEffectV v.event}
    (h1 : OwnEffectV.Rel R.ctr e1 e1') (h2 : OwnEffectV.Rel R.ctr e2 e2') :
    commuteOrders T a0 e1 e2 = commuteOrders T a0' e1' e2' := by
  have hf := ha.1.2.2.2.2.1
  unfold commuteOrders
  have r1 := runOwn_ren ho hmo ha h1
  revert r1
  generalize runOwn T a0 e1 = x1
  generalize runOwn T a0' e1' = x1'
  intro r1
  match x1, x1', r1 with
  | .error _, .error _, _ => rfl
  | .ok b, .ok b', hb =>
    dsimp only
    have r2 := runOwn_ren ho hmo (withFresh_ren ha (from_succ hf)) h2
    have r3 := runOwn_ren ho hmo hb h2
    have r4 := canonOther_ren ho hmo ha h1 h2
    have hD : ∀ {D D' : Acc v}, AccRen R D D' → ∀ {A A' : Acc v}, AccRen R A A' →
        (orderTerm id a0.state.nextId D == orderTerm id a0.state.nextId A) =
          (orderTerm id a0'.state.nextId D' == orderTerm id a0'.state.nextId A') := by
      intro D D' hD A A' hA
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact orderTerm_iff ha hA hD (.inl ⟨rfl, rfl⟩)
    have r5 := (runOwn_ren ho hmo ha h2).bind fun c c' hc => runOwn_ren ho hmo hc h1
    revert r2 r3 r4 r5
    generalize runOwn T (a0.withFresh (a0.state.fresh + 1)) e2 = x2
    generalize runOwn T (a0'.withFresh (a0'.state.fresh + 1)) e2' = x2'
    generalize runOwn T b e2 = x3
    generalize runOwn T b' e2' = x3'
    generalize canonOther T a0 e1 e2 = x4
    generalize canonOther T a0' e1' e2' = x4'
    generalize runOwn T a0 e2 >>= (runOwn T · e1) = x5
    generalize runOwn T a0' e2' >>= (runOwn T · e1') = x5'
    intro r2 r3 r4 r5
    match x2, x2', r2, x3, x3', r3, x4, x4', r4, x5, x5', r5 with
    | .error _, .error _, _, .error _, .error _, _, _, _, _, _, _, _ => rfl
    | .error _, .error _, _, .ok _, .ok _, _, _, _, _, _, _, _ => rfl
    | .ok _, .ok _, _, .error _, .error _, _, .error _, .error _, _, _, _, _ => rfl
    | .ok _, .ok _, _, .ok _, .ok _, _, .error _, .error _, _, _, _, _ => rfl
    | .ok _, .ok _, _, .error _, .error _, _, .ok _, .ok _, _, _, _, _ => rfl
    | .ok _, .ok _, _, .ok _, .ok _, hA, .ok _, .ok _, hC, .error _, .error _, _ =>
      simp only [sameUpToSwap_ren ha hA hC]
    | .ok _, .ok _, _, .ok _, .ok _, hA, .ok _, .ok _, hC, .ok _, .ok _, hD' =>
      simp only [sameUpToSwap_ren ha hA hC, hD hD' hA]

end Orders

section Shapes
variable {e : Ty}


/-- A pending request's term with its wire id left out. -/
def restTerm (p : Step.Pending e) : ErlangTerm :=
  .tuple [requesterTerm _root_.id p.requester, .bin p.external, requestTerm _root_.id (funTerm _root_.id) p.request]
theorem rejection_term_inj {j j' : Option Ty} (h : ErlangTerm.list (j.toList.map Ty.term) = .list (j'.toList.map Ty.term)) :
    j = j' := by
  cases j <;> cases j' <;> simp only [Option.toList, List.map, ErlangTerm.list.injEq, List.cons.injEq, and_true, List.nil_eq, List.cons_ne_nil] at h ⊢
  exact congrArg some (Ty.term_inj _ h)

/-- Requesters of one term are of one requester shape, with keys of one canonical term. -/
theorem requester_of_terms : {ks ks' : List Ty} → (rq : RequesterShape ks) → (rq' : RequesterShape ks') →
    {yk : (Ty.tuple ks).den0} → {yk' : (Ty.tuple ks').den0} →
    requesterTerm _root_.id (rq.requester yk) = requesterTerm _root_.id (rq'.requester yk') →
    ∃ h : ks = ks', HEq rq rq' ∧ Ty.canon (.tuple ks) yk = Ty.canon (.tuple ks) (h ▸ yk')
  | _, _, .machine n k, .machine n' k', (y, ()), (y', ()), h => by
    simp only [RequesterShape.requester, requesterTerm, wireTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨rfl, hT, hk⟩ := h
    obtain rfl := Ty.term_inj _ hT
    exact ⟨rfl, HEq.rfl, by simp only [Ty.canon, Ty.canonBy, Ty.canonsBy, hk]⟩
  | _, _, .reaction n, .reaction n', (), (), h => by
    simp only [RequesterShape.requester, requesterTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    subst h
    exact ⟨rfl, HEq.rfl, rfl⟩
  | _, _, .machine .., .reaction .., (_, ()), (), h => by
    simp [RequesterShape.requester, requesterTerm] at h
  | _, _, .reaction .., .machine .., (), (_, ()), h => by
    simp [RequesterShape.requester, requesterTerm] at h

/-- Requests whose terms with their wire ids left out are one are of shapes with one key. -/
theorem key_of_restTerm {sh sh' : PendingShape e} {n n' : Nat} {fx : Ty.dens sh.fields} {fx' : Ty.dens sh'.fields}
    (h : restTerm (sh.pending n fx) = restTerm (sh'.pending n' fx')) : sh.key = sh'.key := by
  simp only [restTerm, PendingShape.pending, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h
  obtain ⟨hreq, hext, hrq⟩ := h
  generalize Ty.down (.tuple sh.fields) sh.hdata fx = y at hreq hrq
  generalize Ty.down (.tuple sh'.fields) sh'.hdata fx' = y' at hreq hrq
  obtain ⟨⟨x, nm, i, o, rj, ens, aΓ, ans, hf⟩, ks, rq, hks⟩ := sh
  obtain ⟨⟨x', nm', i', o', rj', ens', aΓ', ans', hf'⟩, ks', rq', hks'⟩ := sh'
  obtain ⟨yk, yi, ye, ya, ⟨⟩⟩ := y
  obtain ⟨yk', yi', ye', ya', ⟨⟩⟩ := y'
  simp only [requestTerm, funTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at hrq
  obtain ⟨rfl, hI, hO, hJ, -, hens, hsite, hG, -⟩ := hrq
  cases Ty.term_inj _ hI
  cases Ty.term_inj _ hO
  cases rejection_term_inj hJ
  obtain rfl := ErlangTerm.bin.inj hext
  have hG' := Ty.term_inj _ hG
  simp only [Ty.tuple.injEq] at hG'
  subst hG'
  obtain ⟨hks1, hrq1, -⟩ := requester_of_terms rq rq' hreq
  subst hks1
  cases eq_of_heq hrq1
  have hek : ens.get?.map (fun s => (s.2.site, s.1)) = ens'.get?.map (fun s => (s.2.site, s.1)) := by
    cases ens with
    | command => cases ens'; rfl
    | query s =>
      cases ens' with
      | query s' =>
        obtain ⟨Γ, s⟩ := s
        obtain ⟨Γ', s'⟩ := s'
        simp only [Ensures.fn, Ensures.get?, Option.toList, List.map, DataSite.fn, ErlangTerm.list.injEq, List.cons.injEq,
          ErlangTerm.tuple.injEq, and_true] at hens
        obtain ⟨hs1, hG1, -⟩ := hens
        have hG1' := Ty.term_inj _ hG1
        simp only [Ty.tuple.injEq] at hG1'
        subst hG1'
        simp only [Ensures.get?, Option.map_some, siteTerm_inj hs1]
  simp only [PendingShape.key, hek, ShapeKey.mk.injEq, Prod.mk.injEq, true_and]
  exact ⟨siteTerm_inj hsite, rfl⟩

/-- Shapes listed once by key at two places with one key are at one place. -/
theorem index_of_key {shs : List (PendingShape e)} (hnd : shs.Pairwise fun a b => decide (b.key = a.key) = false)
    {j j' : Nat} {sh sh' : PendingShape e} (h : shs[j]? = some sh) (h' : shs[j']? = some sh') (hk : sh.key = sh'.key) :
    j = j' := by
  obtain ⟨hl, hg⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨hl', hg'⟩ := List.getElem?_eq_some_iff.1 h'
  rcases Nat.lt_trichotomy j j' with hj | hj | hj
  · have := List.pairwise_iff_getElem.1 hnd j j' hl hl' hj
    rw [hg, hg', hk] at this; simp at this
  · exact hj
  · have := List.pairwise_iff_getElem.1 hnd j' j hl' hl hj
    rw [hg, hg', hk] at this; simp at this

end Shapes

end Tazuna.Ir
