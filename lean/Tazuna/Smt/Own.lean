import Tazuna.Smt.MachineStarts

/-! Own commands and queries among the effects a step starts. A request goes out at once with the next wire id; an
own command or query waits in the own queue and runs later as an internal step, in the order the step started it
(`Step.start`). The effect datatype codes the request kinds first and the own kinds after them, so a term tells an own
effect by its variant (`isOwnT`). Each place where effects start splits its slots by that test: the requests' slots
are the ones the pending write reads, and the own slots hold each own effect with its place in the queue (`OwnRel`),
numbered as wire ids are. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- Whether the effect value `t` of the effect datatype `dE` is an own command or query: one of the `nO` variants
after the `nR` request variants. -/
def isOwnT (L : Layout) (e : Ty) (nR nO : Nat) (t : TTerm (L.sort (.dsl .effect [e]))) : TTerm .bool :=
  anyT ((List.range nO).map fun k => .is (L.dtOf (.dsl .effect [e])) (nR + k) t)

/-- A slot of the own queue a step writes: whether it holds an own command or query, its place in the queue and the
effect. -/
structure OwnSlot (L : Layout) (e : Ty) where
  flag : TTerm .bool
  place : TTerm .int
  effect : TTerm (L.sort (.dsl .effect [e]))

/-- An own slot as a slot of its place and effect. -/
def OwnSlot.slot {L : Layout} {e : Ty} (s : OwnSlot L e) : Slot [.int, L.sort (.dsl .effect [e])] := (s.flag, s.place, s.effect, ())

/-- The own slots with each flag and-ed with `f`. -/
def gateOwns {L : Layout} {e : Ty} (f : TTerm .bool) (S : List (OwnSlot L e)) : List (OwnSlot L e) :=
  S.map fun s => { s with flag := TTerm.share (.and f s.flag) }

/-- A list's effect slots as own slots, each occupied slot at the place `q` plus the occupied slots before it, and the
place after them. -/
def ownSlots {L : Layout} {e : Ty} : List (Slot [L.sort (.dsl .effect [e])]) → TTerm .int → List (OwnSlot L e) × TTerm .int
  | [], q => ([], q)
  | (f, x, ()) :: S, q =>
    let rest := ownSlots S (TTerm.share (.add q (.ite f (.int 1) (.int 0))))
    (⟨f, q, x⟩ :: rest.1, rest.2)

/-- The slots with each flag and-ed with whether its effect is a request (`own` false) or an own command or query. -/
def gateOwn (L : Layout) (e : Ty) (nR nO : Nat) (own : Bool) (S : List (Slot [L.sort (.dsl .effect [e])])) :
    List (Slot [L.sort (.dsl .effect [e])]) :=
  S.map fun (f, x, ()) => let o := isOwnT L e nR nO x; (TTerm.share (.and f (if own then o else .not o)), x, ())

/-- An effect list's slots split into the requests' and the own commands' and queries' (`gateOwn`). With no own kinds
every effect is a request, and the slots are used as they are: splitting them anyway grows such a service's scripts. -/
def splitItems (L : Layout) (e : Ty) (nR nO : Nat) (noOwn : Bool) (S : List (Slot [L.sort (.dsl .effect [e])])) :
    List (Slot [L.sort (.dsl .effect [e])]) × List (Slot [L.sort (.dsl .effect [e])]) :=
  if noOwn then (S, []) else (gateOwn L e nR nO false S, gateOwn L e nR nO true S)

/-- The own effect at the queue place `k`: whether a flagged own slot holds that place, and its effect (`dflt`, any
term of the effect's sort, where none does). An internal step runs the own effect at its place. -/
def queueAt {L : Layout} {e : Ty} (dflt : TTerm (L.sort (.dsl .effect [e]))) (S : List (OwnSlot L e)) (k : Int) :
    TTerm .bool × TTerm (L.sort (.dsl .effect [e])) :=
  (anyT (S.map fun s => .and s.flag (.eq s.place (.int k))),
    TTerm.pickT dflt (S.map fun s => (s.flag, .eq s.place (.int k), s.effect)))

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

/-- An own command or query with its place in the queue, and its own slot's items. -/
def EOwn (L : Layout) (e : Ty) : EffectV e × Nat → List Val → Prop :=
  fun x vs => ∃ zx, vs = [.int (x.2 : Int), zx] ∧ RelV L (.dsl .effect [e]) x.1 zx

/-- The own slots hold, where flagged, the effects of `xs` each with its place in the queue, in some order. -/
def OwnAt (M : Model) (L : Layout) (S : List (OwnSlot L e)) (xs : List (EffectV e × Nat)) : Prop :=
  ∃ sv zs, SlotsDen M (S.map OwnSlot.slot) sv ∧ (∀ p ∈ sv, p.2.length = 2) ∧ Holds2 (EOwn L e) zs sv ∧ zs.Perm xs

theorem ownAt_perm {S : List (OwnSlot L e)} {xs xs' : List (EffectV e × Nat)} (h : OwnAt M L S xs) (hp : xs.Perm xs') :
    OwnAt M L S xs' := by
  obtain ⟨sv, zs, hS, hw, hh, hz⟩ := h
  exact ⟨sv, zs, hS, hw, hh, hz.trans hp⟩

theorem ownAt_append {S S' : List (OwnSlot L e)} {xs xs' : List (EffectV e × Nat)} (h : OwnAt M L S xs)
    (h' : OwnAt M L S' xs') : OwnAt M L (S ++ S') (xs ++ xs') := by
  obtain ⟨sv, zs, hS, hw, hh, hp⟩ := h
  obtain ⟨sv', zs', hS', hw', hh', hp'⟩ := h'
  refine ⟨sv ++ sv', zs ++ zs', by rw [List.map_append]; exact slotsDen_append hS hS', ?_, ?_, hp.append hp'⟩
  · intro p hp; rcases List.mem_append.1 hp with hp | hp
    · exact hw p hp
    · exact hw' p hp
  · unfold Holds2 at *; rw [occupied_append]; exact forall2_append hh hh'

/-- The own effects own slots hold are coded by the slots' values. -/
theorem ownAt_coded {S : List (OwnSlot L e)} {os : List (EffectV e)} {q0 : Nat} (h : OwnAt M L S (os.zipIdx q0)) :
    ∀ y ∈ os, ∃ z, RelV L (.dsl .effect [e]) y z := by
  intro y hy
  obtain ⟨sv, zs, -, -, hh, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hm : (os[i], q0 + i) ∈ zs := hp.symm.mem_iff.1 (List.mem_iff_getElem.2 ⟨i, by simpa using hi,
    by simp [List.getElem_zipIdx]⟩)
  obtain ⟨vs, -, zx, -, hz⟩ := forall2_mem_left hh _ hm
  exact ⟨zx, hz⟩

/-- The variant test reads whether an effect is an own command or query. -/
theorem isOwn_den {dE nE : Nat} (hE : L.find? (.dsl .effect [e]) = some (dE, nE)) {x : EffectV e}
    {t : TTerm (L.sort (.dsl .effect [e]))} (h : RelV L (.dsl .effect [e]) x (t.raw.denote M)) :
    (isOwnT L e (L.effectsOf e).length (L.ownsOf e).length t).raw.denote M = .bool (!x.isRequest) := by
  obtain ⟨d, n, hd, h⟩ := h
  obtain rfl : dE = d := find_det hE hd
  rw [isOwnT, anyT_raw, List.map_map]
  simp only [Function.comp_def, TTerm.is, Layout.dtOf_eq hE]
  cases x with
  | request =>
    obtain ⟨k, key, vals, hk, hz, -⟩ := h
    have hlt : k < (L.effectsOf e).length := (List.getElem?_eq_some_iff.1 hk).1
    simp only [anyTRaw_denote, List.any_map, Function.comp_def, Term.denote, hz, Val.toBool,
      EffectV.isRequest, Bool.not_true]
    congr 1
    rw [List.any_eq_false]
    intro j _
    simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq]
    omega
  | own =>
    obtain ⟨k, key, vals, hk, hz, -⟩ := h
    have hlt : k < (L.ownsOf e).length := (List.getElem?_eq_some_iff.1 hk).1
    simp only [anyTRaw_denote, List.any_map, Function.comp_def, Term.denote, hz, Val.toBool,
      EffectV.isRequest, Bool.not_false]
    congr 1
    rw [List.any_eq_true]
    exact ⟨k, List.mem_range.2 hlt, by simp⟩

/-- With no own kinds every effect value the layout codes is a request. -/
theorem request_of_rel (ho : L.ownsOf e = []) {x : EffectV e} {z : Val} (h : RelV L (.dsl .effect [e]) x z) :
    x.isRequest = true := by
  cases x with
  | request => rfl
  | own =>
    obtain ⟨d, n, hd, k, key, vals, hk, -, -⟩ := h
    rw [ho] at hk; cases hk


/-- An effect list's slots gated by the variant test hold, where occupied, the requests (`own` false) or the own
commands and queries among the effects, in order. -/
theorem gateOwn_rel {dE nE : Nat} (hE : L.find? (.dsl .effect [e]) = some (dE, nE)) (own : Bool) :
    (S : List (Slot [L.sort (.dsl .effect [e])])) → (sv : List (Bool × List Val)) → (effs : List (EffectV e)) →
    SlotsDen M S sv → Holds2 (EBag L (.dsl .effect [e])) effs sv →
    ∃ sv', SlotsDen M (gateOwn L e (L.effectsOf e).length (L.ownsOf e).length own S) sv' ∧
      Holds2 (EBag L (.dsl .effect [e])) (effs.filter fun x => own == !x.isRequest) sv'
  | [], [], effs, _, hh => by
    cases effs with
    | nil => exact ⟨[], trivial, trivial⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (b, vs) :: sv, effs, ⟨hf, hx, hS⟩, hh => by
    cases b with
    | false =>
      obtain ⟨sv', h1, h2⟩ := gateOwn_rel hE own S sv effs hS (by simpa [Holds2, occupied] using hh)
      refine ⟨(false, vs) :: sv', ⟨by simp [Term.denote, hf, Val.toBool], hx, h1⟩, by simpa [Holds2, occupied] using h2⟩
    | true =>
      match effs, hh with
      | x :: effs, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        obtain ⟨sv', h1, h2⟩ := gateOwn_rel hE own S sv effs hS hh
        rw [hz] at hx
        have ht : t.raw.denote M = z := by simpa [Term.denotes] using hx
        have ho := isOwn_den (M := M) hE (t := t) (by rw [ht]; exact hxz)
        refine ⟨(own == !x.isRequest, [z]) :: sv', ⟨?_, by simp [Term.denotes, ht], h1⟩, ?_⟩
        · cases own <;> simp [Term.denote, hf, ho, Val.toBool]
        · cases hp : (own == !x.isRequest)
          · have hfl : (x :: effs).filter (fun x => own == !x.isRequest) = effs.filter (fun x => own == !x.isRequest) :=
              List.filter_cons_of_neg (by simp [hp])
            show Forall2 _ ((x :: effs).filter (fun x => own == !x.isRequest)) _
            rw [hfl]
            exact h2
          · have hfl : (x :: effs).filter (fun x => own == !x.isRequest) =
                x :: effs.filter (fun x => own == !x.isRequest) := List.filter_cons_of_pos (by simp [hp])
            show Forall2 _ ((x :: effs).filter (fun x => own == !x.isRequest)) _
            rw [hfl]
            exact ⟨⟨z, rfl, hxz⟩, h2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

/-- `step_encode` for an effect list's own slots: the own slots hold, where occupied, the effects in list order at the places from
`q0`, and the place term after them denotes the place after them. -/
theorem ownSlots_at : (S : List (Slot [L.sort (.dsl .effect [e])])) → (sv : List (Bool × List Val)) →
    (os : List (EffectV e)) → SlotsDen M S sv →
    Holds2 (EBag L (.dsl .effect [e])) os sv → {q : TTerm .int} → {q0 : Nat} → q.raw.denote M = .int q0 →
    (ownSlots S q).2.raw.denote M = .int ((q0 + os.length : Nat) : Int) ∧ OwnAt M L (ownSlots S q).1 (os.zipIdx q0)
  | [], [], os, _, hh, q, q0, hq => by
    cases os with
    | nil => exact ⟨by simpa [ownSlots] using hq, ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩⟩
    | cons _ _ => exact hh.elim
  | (f, t, ()) :: S, (b, vs) :: sv, os, ⟨hf, hx, hS⟩, hh, q, q0, hq => by
    have hl : (Term.denotes M [q.raw, t.raw]).length = 2 := rfl
    cases b with
    | false =>
      have hq' : (TTerm.share (.add q (.ite f (.int 1) (.int 0)))).raw.denote M = .int q0 := by
        simp [Term.denote_share, Term.denote, hq, hf, Val.toInt, Val.toBool]
      obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := ownSlots_at S sv os hS (by simpa [Holds2, occupied] using hh) hq'
      refine ⟨h1, (false, _) :: sv', zs, ⟨hf, rfl, hS'⟩, ?_, by simpa [Holds2, occupied] using hh', hp⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hl, hw⟩
    | true =>
      match os, hh with
      | x :: os, ⟨⟨z, hz, hxz⟩, hh⟩ =>
        have hq' : (TTerm.share (.add q (.ite f (.int 1) (.int 0)))).raw.denote M = .int ((q0 + 1 : Nat) : Int) := by
          simp [Term.denote_share, Term.denote, hq, hf, Val.toInt, Val.toBool]
        obtain ⟨h1, sv', zs, hS', hw, hh', hp⟩ := ownSlots_at S sv os hS hh hq'
        rw [hz] at hx
        have ht : t.raw.denote M = z := by simpa [Term.denotes] using hx
        refine ⟨by show (ownSlots S _).2.raw.denote M = _; rw [h1]; simp; omega, (true, _) :: sv', (x, q0) :: zs,
          ⟨hf, rfl, hS'⟩, ?_, ⟨⟨z, by simp [Term.denotes, hq, ht], hxz⟩, hh'⟩, ?_⟩
        · simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨hl, hw⟩
        · simp only [List.zipIdx_cons]
          exact hp.cons _
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => h.elim

theorem queueAt_slots (dflt : TTerm (L.sort (.dsl .effect [e]))) {k : TTerm .int} {K : Int} (hk : k.raw.denote M = .int K) :
    (S : List (OwnSlot L e)) → (sv : List (Bool × List Val)) → (zs : List (EffectV e × Nat)) →
    SlotsDen M (S.map OwnSlot.slot) sv → Holds2 (EOwn L e) zs sv →
    ((S.map fun s => TTerm.and s.flag (.eq s.place k)).any fun t => (t.raw.denote M).toBool) =
        (zs.any fun z => (z.2 : Int) == K) ∧
      ∀ z, zs.find? (fun z => (z.2 : Int) == K) = some z →
        RelV L (.dsl .effect [e]) z.1 ((TTerm.pickT dflt (S.map fun s => (s.flag, .eq s.place k, s.effect))).raw.denote M)
  | [], [], zs, _, hh => by
    cases zs with
    | nil => exact ⟨rfl, fun z h => by simp at h⟩
    | cons _ _ => exact hh.elim
  | ⟨⟨f⟩, ⟨a⟩, ⟨c⟩⟩ :: S, (b, vs) :: sv, zs, ⟨hf, hx, hS⟩, hh => by
    change f.denote M = .bool b at hf
    change Term.denotes M [a, c] = vs at hx
    have hand : ∀ h : Term, (Term.and f h).denote M = .bool (b && (h.denote M).toBool) := fun h => by
      show Val.bool ((f.denote M).toBool && (h.denote M).toBool) = _
      rw [hf]; rfl
    have hpick : ∀ h r rest, (TTerm.pickT dflt ((⟨f⟩, h, r) :: rest)).raw.denote M =
        if b && (h.raw.denote M).toBool then r.raw.denote M else (TTerm.pickT dflt rest).raw.denote M := fun h r rest => by
      show (if ((Term.and f h.raw).denote M).toBool then _ else _) = _
      rw [hand]; rfl
    cases b with
    | false =>
      obtain ⟨h1, h2⟩ := queueAt_slots dflt hk S sv zs hS (by simpa [Holds2, occupied] using hh)
      refine ⟨?_, fun z hz => ?_⟩
      · simp only [List.map_cons, List.any_cons, TTerm.and, TTerm.eq, hand, Val.toBool, Bool.false_and, Bool.false_or]
        exact h1
      · simp only [List.map_cons, hpick, Bool.false_and]
        exact h2 z hz
    | true =>
      match zs, hh with
      | z :: zs, ⟨⟨zx, hz, hzx⟩, hh⟩ =>
        obtain ⟨h1, h2⟩ := queueAt_slots dflt hk S sv zs hS hh
        rw [← hx] at hz
        simp only [Term.denotes, List.cons.injEq, and_true] at hz
        obtain ⟨ha, hc⟩ := hz
        have hhit : (TTerm.eq (⟨a⟩ : TTerm .int) k).raw.denote M = .bool ((z.2 : Int) == K) := by
          show Val.bool (a.denote M == k.raw.denote M) = _
          rw [ha, hk]; rfl
        refine ⟨?_, fun z' hz' => ?_⟩
        · have hhit' : (Term.eq a k.raw).denote M = .bool ((z.2 : Int) == K) := hhit
          simp only [List.map_cons, List.any_cons, TTerm.and, TTerm.eq, hand, hhit', Val.toBool, Bool.true_and]
          congr 1
        · simp only [List.map_cons, hpick, hhit, Val.toBool, Bool.true_and]
          cases hq : ((z.2 : Int) == K)
          · simp only [List.find?_cons, hq] at hz'
            exact h2 z' hz'
          · simp only [List.find?_cons, hq, Option.some.injEq] at hz'
            subst hz'
            simp only [ite_true, hc]
            exact hzx
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

/-- `step_encode` for the queue's head at place `q0 + i`: a flagged own slot holds that place exactly when the queue has an `i`-th
own effect, and then the effect term denotes it. -/
theorem queueAt_at (dflt : TTerm (L.sort (.dsl .effect [e]))) {S : List (OwnSlot L e)} {os : List (EffectV e)} {q0 : Nat} (h : OwnAt M L S (os.zipIdx q0))
    {k : Int} (i : Nat) (hk : k = ((q0 + i : Nat) : Int)) :
    (queueAt dflt S k).1.raw.denote M = .bool (decide (i < os.length)) ∧
      ∀ hi : i < os.length, RelV L (.dsl .effect [e]) os[i] ((queueAt dflt S k).2.raw.denote M) := by
  obtain ⟨sv, zs, hS, -, hh, hp⟩ := h
  obtain ⟨h1, h2⟩ := queueAt_slots dflt (k := .int k) (K := ((q0 + i : Nat) : Int)) (by simp [Term.denote, hk]) S sv zs hS hh
  have h1' : (queueAt dflt S k).1.raw.denote M = .bool (zs.any fun z => (z.2 : Int) == ((q0 + i : Nat) : Int)) := by
    rw [← h1]; exact anyT_denote _
  have hplace : ∀ z ∈ zs, (z.2 : Int) = ((q0 + i : Nat) : Int) → ∃ hi : i < os.length, z = (os[i], q0 + i) := by
    intro z hz he
    have hm := hp.mem_iff.1 hz
    obtain ⟨x, j⟩ := z
    have he' : j = q0 + i := by exact_mod_cast he
    subst he'
    obtain ⟨-, hlt, hx⟩ := List.mem_zipIdx hm
    refine ⟨by omega, ?_⟩
    rw [hx]
    simp
  refine ⟨?_, fun hi => ?_⟩
  · rw [h1']
    congr 1
    by_cases hi : i < os.length
    · rw [decide_eq_true hi, List.any_eq_true]
      refine ⟨(os[i], q0 + i), hp.symm.mem_iff.1 ?_, by simp⟩
      exact List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simp [List.getElem?_eq_getElem hi]⟩
    · rw [decide_eq_false hi, List.any_eq_false]
      intro z hz he
      obtain ⟨hi', -⟩ := hplace z hz (by simpa using he)
      exact hi hi'
  · have hin : (os[i], q0 + i) ∈ zs := hp.symm.mem_iff.1
      (List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simp [List.getElem?_eq_getElem hi]⟩)
    obtain ⟨z, hz⟩ : ∃ z, zs.find? (fun z => (z.2 : Int) == ((q0 + i : Nat) : Int)) = some z :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hin, by simp⟩)
    obtain ⟨_, hzeq⟩ := hplace z (List.mem_of_find?_eq_some hz) (by simpa using List.find?_some hz)
    have := h2 z hz
    rw [hzeq] at this
    exact this

/-- The own slots hold, where flagged, the own commands and queries `os` with their places in the queue from `q0`, in
some order. -/
abbrev OwnRel (M : Model) (L : Layout) (S : List (OwnSlot L e)) (os : List (OwnEffectV e)) (q0 : Nat) : Prop :=
  OwnAt M L S ((os.map EffectV.own).zipIdx q0)

theorem ownRel_coded {S : List (OwnSlot L e)} {os : List (OwnEffectV e)} {q0 : Nat} (h : OwnRel M L S os q0) :
    ∀ y ∈ os, ∃ z, RelV L (.dsl .effect [e]) (EffectV.own y) z :=
  fun _ hy => ownAt_coded h _ (List.mem_map_of_mem hy)

theorem ownRel_nil (q0 : Nat) : OwnRel M L [] ([] : List (OwnEffectV e)) q0 :=
  ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], by simp⟩

theorem ownRel_append {S S' : List (OwnSlot L e)} {os os' : List (OwnEffectV e)} {q0 : Nat} (h : OwnRel M L S os q0)
    (h' : OwnRel M L S' os' (q0 + os.length)) : OwnRel M L (S ++ S') (os ++ os') q0 := by
  unfold OwnRel; rw [List.map_append, List.zipIdx_append]; exact ownAt_append h (by simpa using h')

theorem ownSlots_rel (S : List (Slot [L.sort (.dsl .effect [e])])) (sv : List (Bool × List Val))
    (os : List (OwnEffectV e)) (hS : SlotsDen M S sv)
    (hh : Holds2 (EBag L (.dsl .effect [e])) (os.map EffectV.own) sv) {q : TTerm .int} {q0 : Nat}
    (hq : q.raw.denote M = .int q0) :
    (ownSlots S q).2.raw.denote M = .int ((q0 + os.length : Nat) : Int) ∧ OwnRel M L (ownSlots S q).1 os q0 := by
  obtain ⟨h1, h2⟩ := ownSlots_at S sv _ hS hh hq
  exact ⟨by rw [h1]; congr 3; exact List.length_map (as := os) EffectV.own, h2⟩

theorem queueAt_rel (dflt : TTerm (L.sort (.dsl .effect [e]))) {S : List (OwnSlot L e)} {os : List (OwnEffectV e)} {q0 : Nat} (h : OwnRel M L S os q0)
    {k : Int} (i : Nat) (hk : k = ((q0 + i : Nat) : Int)) :
    (queueAt dflt S k).1.raw.denote M = .bool (decide (i < os.length)) ∧
      ∀ hi : i < os.length, RelV L (.dsl .effect [e]) (EffectV.own os[i]) ((queueAt dflt S k).2.raw.denote M) := by
  obtain ⟨h1, h2⟩ := queueAt_at dflt h i hk
  rw [List.length_map] at h1
  refine ⟨h1, fun hi => ?_⟩
  have h3 := h2 (by rw [List.length_map]; exact hi)
  rwa [List.getElem_map] at h3

end

end Tazuna.Smt
