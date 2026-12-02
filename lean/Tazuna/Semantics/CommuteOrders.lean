import Tazuna.Semantics.Commute

/-! Whether the two orders of two own effects end the same once the names the two effects made are renamed, run in
Lean on a counterexample of a commute question. `Same` allows few renamings from the two effects' start: the two counters the
two effects used kept or swapped, and the wire ids they sent mapped one to one onto the other order's. So Lean reads each step
in progress as one term (`orderTerm`) with collections as sorted lists, as `Ty.canon` reads bags and tables, kept
functions by their site and captured values, and every wire id the two effects sent as one same number, and compares `A` with
the other order under each of the two counter renamings (`sameUpToSwap`). Steps in progress that `Same` relates meet
under one of them (`same_meets`), so two effects whose orders meet under neither does not commute (`commute_violates`).
`commuteOrders` is the one reading of two effects' orders that prove's commute lines, explore's commute check and
smt-check use. -/

namespace Tazuna.Ir

open Tazuna.Ir Tazuna.Ir.Step

attribute [local instance] lexOrd

variable {v : ServiceV}

mutual
/-- A type as a term, which two types share exactly when they are equal (`Ty.term_inj`). -/
def Ty.term : Ty → ErlangTerm
  | .int => .atom "int"
  | .span => .atom "span"
  | .str => .atom "str"
  | .bool => .atom "bool"
  | .list t => .tuple [.atom "list", Ty.term t]
  | .tuple ts => .tuple [.atom "tuple", .list (Ty.terms ts)]
  | .fn ps r => .tuple [.atom "fn", .list (Ty.terms ps), Ty.term r]
  | .adt i args vs => .tuple [.atom "adt", .int i, .list (Ty.terms args), .list (Ty.termss vs)]
  | .param k => .tuple [.atom "param", .int k]
  | .bag t => .tuple [.atom "bag", Ty.term t]
  | .table k v => .tuple [.atom "table", Ty.term k, Ty.term v]
  | .point u => .tuple [.atom "point", .atom (match u with | .day => "day" | .ms => "ms")]
  | .id => .atom "id"
  | .dsl k args => .tuple [.atom "dsl", .int (Dsl.all.idxOf k), .list (Ty.terms args)]
def Ty.terms : List Ty → List ErlangTerm
  | [] => []
  | t :: ts => Ty.term t :: Ty.terms ts
def Ty.termss : List (List Ty) → List ErlangTerm
  | [] => []
  | ts :: vs => .list (Ty.terms ts) :: Ty.termss vs
end

section Terms
variable (σ τ : Nat → Nat) (fn : {t : Ty} → Fun t → ErlangTerm)

def siteTerm (s : SiteId) : ErlangTerm := .tuple [.bin s.global, .int s.ordinal, .bin s.digest]

/-- A kept function by its site and captured values. The values' types are part of the term, as in every term of a
value whose type differs between items, so that equal terms read values of one type. -/
def funTerm {t : Ty} (f : Fun t) : ErlangTerm := .tuple [siteTerm f.source.site, Ty.term (.tuple f.Γ), Ty.canonBy σ 0 (.tuple f.Γ) f.env]

def wireTerm (w : WireVal) : ErlangTerm := .tuple [Ty.term w.1, Ty.canonBy σ 0 w.1 w.2]

def requesterTerm : Requester → ErlangTerm
  | .machine n k => .tuple [.bin n, wireTerm σ k]
  | .reaction n => .tuple [.bin n]

/-- A request with its types, so requests of two shapes never share a term, and its kept functions read by `fn`. -/
def requestTerm {e : Ty} (r : RequestV e) : ErlangTerm :=
  .tuple [.bin r.name, Ty.term r.input, Ty.term r.output, .list (r.rejection.toList.map Ty.term),
    Ty.canonBy σ 0 r.input r.value, .list (r.ensures.get?.toList.map fun f => fn f), fn r.onAnswer]

/-- An own command or query with all its kind names: its caller's, input's and answer's types, so own effects of two
kinds never share a term. -/
def ownTerm {e : Ty} : OwnEffectV e → ErlangTerm
  | .command n c i j value f =>
    .tuple [.atom "command", .bin n, Ty.term c, Ty.term i, Ty.term j, Ty.canonBy σ 0 i value, fn f]
  | .query n c i o value f => .tuple [.atom "query", .bin n, Ty.term c, Ty.term i, Ty.term o, Ty.canonBy σ 0 i value, fn f]

def instTerm {r e : Ty} {m : MachineV r e} (i : Instance m) : ErlangTerm :=
  .tuple [Ty.canonBy σ 0 m.key i.key, Ty.canonBy σ 0 m.state i.state]

def machinesTerm {r e : Ty} : {ms : List (MachineV r e)} → Machines ms → List ErlangTerm
  | [], .nil => []
  | _ :: _, .cons l rest => .list (ErlangTerm.sort (l.map (instTerm σ))) :: machinesTerm rest

/-- A step in progress as one term, with fresh ids' counters renamed by `σ`, wire ids by `τ` and kept functions read
by `fn`, and every multiset as a sorted list. -/
def accTerm (a : Acc v) : ErlangTerm :=
  .tuple [Ty.canonBy σ 0 v.records a.state.records, .list (machinesTerm σ a.state.machines),
    .list (ErlangTerm.sort (a.state.pending.map fun p =>
      .tuple [.int (τ p.id), requesterTerm σ p.requester, .bin p.external, requestTerm σ fn p.request])),
    .int a.state.now, .int a.state.fresh, .int a.state.nextId,
    .list (ErlangTerm.sort (a.events.map (Ty.canonBy σ 0 v.event))),
    .list (ErlangTerm.sort (a.out.map fun o => .tuple [.int (τ o.id), .bin o.external, .bin o.name, wireTerm σ o.input])),
    .list (ErlangTerm.sort (a.own.map (ownTerm σ fn)))]

end Terms

/-- The wire id `i`, or `n0` for every id from `n0` on: the ids two effects send, compared without their numbers. A new
request's out line is its pending entry's line, so the sorted pending entries and out lines still pair them. -/
def eraseNew (n0 i : Nat) : Nat := if i < n0 then i else n0

/-- A step in progress as two effects' orders are compared: counters renamed by `σ`, the wire ids from `n0` on erased,
kept functions by their site and captured values. -/
abbrev orderTerm (σ : Nat → Nat) (n0 : Nat) (a : Acc v) : ErlangTerm := accTerm σ (eraseNew n0) (funTerm σ) a

theorem siteTerm_inj {s s' : SiteId} (h : siteTerm s = siteTerm s') : s = s' := by
  obtain ⟨g, o, d⟩ := s
  obtain ⟨g', o', d'⟩ := s'
  simp only [siteTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, ErlangTerm.int.injEq,
    Int.ofNat_inj, and_true] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem eraseNew_wireSwap (n m k i : Nat) : eraseNew n (wireSwap n m k i) = eraseNew n i := by
  unfold eraseNew wireSwap
  repeat' split
  all_goals omega

/-- Renaming wire ids so that the ids below `n0` stay and the others stay at or past it changes no order term. -/
theorem orderTerm_mapWire {n0 : Nat} {σ : Nat → Nat} (hσ : ∀ i, eraseNew n0 (σ i) = eraseNew n0 i)
    {ρ : Nat → Nat} (a : Step.Acc v) : orderTerm ρ n0 (a.mapWire σ) = orderTerm ρ n0 a := by
  simp only [orderTerm, accTerm, Step.Acc.mapWire, List.map_map, Function.comp_def, hσ]

/-- Whether `A` and `C`, the two orders of two own effects run from a step with the counter `f` and the next wire id `n0`, end
the same once the two effects' counters are kept or swapped and its wire ids erased. -/
def sameUpToSwap (f n0 : Nat) (A C : Acc v) : Bool :=
  [id, swapFn f].any fun σ => orderTerm σ n0 C == orderTerm id n0 A

/-- Whether `A` and `C` end with the same data once the two effects' counters are kept or swapped, kept functions left out:
where they do, two effects whose orders differ differs only in the functions they keep. -/
def sameDataUpToSwap (f n0 : Nat) (A C : Acc v) : Bool :=
  [id, swapFn f].any fun σ => accTerm σ (eraseNew n0) (fun _ => .atom "") C == accTerm id (eraseNew n0) (fun _ => .atom "") A

/-- How the two orders of two own effects compare, run in Lean from a step in progress: `e1` then `e2` (`A`), the
canonical other order (`Step.canonOther`, `C`) and the actual one, `e2` then `e1` each at the counter it gets (`D`).
The first three are what a counterexample of a commute target's target question gives; the others no model of it gives
(`commute_cti`). -/
inductive CommuteOrders where
  /-- The second faults alone but not after the first. -/
  | disabled
  /-- One order faults and the other does not. -/
  | faultsInOneOrder
  /-- Both end, and differ under both counter renamings. -/
  | differ
  /-- `A` ends as `C` under one of the counter renamings, or as `D`: the question compares `A` with `C` and with `D`,
  which is `C` with the counters swapped where the effects hold only names made before their step, as the question
  assumes. -/
  | sameAsAsked
  | firstFaults
  | secondFaultsInBoth
  | bothFault

/-- The two orders of two own effects. -/
def commuteOrders (T : List TypeDecl) (a0 : Step.Acc v) (e1 e2 : OwnEffectV v.event) : CommuteOrders :=
  match Step.runOwn T a0 e1 with
  | .error _ => .firstFaults
  | .ok b =>
    match Step.runOwn T (a0.withFresh (a0.state.fresh + 1)) e2, Step.runOwn T b e2, Step.canonOther T a0 e1 e2 with
    | .error _, .error _, _ => .secondFaultsInBoth
    | .error _, .ok _, _ => .disabled
    | .ok _, .error _, .error _ => .bothFault
    | .ok _, .ok _, .error _ => .faultsInOneOrder
    | .ok _, .error _, .ok _ => .faultsInOneOrder
    | .ok _, .ok A, .ok C =>
      let n0 := a0.state.nextId
      let asD := match Step.runOwn T a0 e2 >>= (Step.runOwn T · e1) with
        | .ok D => orderTerm id n0 D == orderTerm id n0 A
        | .error _ => false
      if sameUpToSwap a0.state.fresh n0 A C || asD then .sameAsAsked else .differ

/-- Whether the orders show that the two effects do not commute (`commute_violates`). -/
def CommuteOrders.violated : CommuteOrders → Bool
  | .disabled | .faultsInOneOrder | .differ => true
  | .sameAsAsked | .firstFaults | .secondFaultsInBoth | .bothFault => false

section Complete

/-! The comparison is complete for `Same`: steps in progress that `Same` relates meet in `orderTerm` under one of the
two counter renamings. `Same` is the closure of `RenamedFrom`, so the proof carries what every step of the closure
keeps: each counter renaming of one side gives a term some counter renaming of the other side gives (`SwapCovered`). -/

variable {f n0 : Nat}

/-- A counter renaming the comparison tries: the two counters two effects use kept or swapped. -/
def CtrRen (f : Nat) (σ : Nat → Nat) : Prop := σ = id ∨ σ = swapFn f

/-- Each counter renaming of `b` gives a term that one of `a` gives. -/
def SwapCovered (f n0 : Nat) (a b : Acc v) : Prop :=
  ∀ σ, CtrRen f σ → ∃ σ', CtrRen f σ' ∧ orderTerm σ n0 b = orderTerm σ' n0 a

theorem instTerm_rel {R : PartialBijection} {σ σ' : Nat → Nat} (hσ : ∀ {c c'}, R.rel c c' → σ' c = σ c')
    (h0 : R.shift = 0) {r e : Ty} {m : MachineV r e} {i j : Instance m} (h : Instance.Rel R i j) :
    instTerm σ' i = instTerm σ j := by
  obtain ⟨hk, hs⟩ := h
  simp only [instTerm, Ty.canonBy_rel hσ h0 _ _ _ hk, Ty.canonBy_rel hσ h0 _ _ _ hs]

theorem machinesTerm_rel {R : PartialBijection} {σ σ' : Nat → Nat} (hσ : ∀ {c c'}, R.rel c c' → σ' c = σ c')
    (h0 : R.shift = 0) {r e : Ty} :
    {ms : List (MachineV r e)} → (x y : Machines ms) → Machines.Rel R x y → machinesTerm σ' x = machinesTerm σ y
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons _ _, .cons _ _, h => by
    have h' : Insts.Rel R _ _ ∧ Machines.Rel R _ _ := h
    simp only [machinesTerm, Multi.sort_map (fun _ _ hij => instTerm_rel hσ h0 hij) h'.1.1,
      machinesTerm_rel hσ h0 _ _ h'.2]

theorem wireTerm_rel {R : PartialBijection} {σ σ' : Nat → Nat} (hσ : ∀ {c c'}, R.rel c c' → σ' c = σ c')
    (h0 : R.shift = 0) {x y : WireVal} (h : WireVal.Rel R x y) : wireTerm σ' x = wireTerm σ y := by
  cases h with | mk h => simp only [wireTerm, Ty.canonBy_rel hσ h0 _ _ _ h]

theorem funTerm_rel {R : PartialBijection} {σ σ' : Nat → Nat} (hσ : ∀ {c c'}, R.rel c c' → σ' c = σ c')
    (h0 : R.shift = 0) {t : Ty} {f g : Fun t} (h : Fun.Rel R f g) : funTerm σ' f = funTerm σ g := by
  obtain ⟨env', rfl, he⟩ := h
  simp only [funTerm, Ty.canonBy_rel hσ h0 _ _ _ he]

/-- Steps in progress related by `R` with the same counter and next wire id are one term once each side's names are
renamed so that the names `R` relates meet. -/
theorem accTerm_rel {R : Renaming} {σ σ' τ τ' : Nat → Nat} (hσ : ∀ {c c'}, R.ctr.rel c c' → σ' c = σ c')
    (hτ : ∀ {i j}, R.wire.rel i j → τ' i = τ j) (h0 : R.ctr.shift = 0) {a b : Acc v} (h : Acc.Rel R a b)
    (hf : a.state.fresh = b.state.fresh) (hn : a.state.nextId = b.state.nextId) :
    accTerm σ' τ' (funTerm σ') a = accTerm σ τ (funTerm σ) b := by
  obtain ⟨⟨hrec, hmach, hpend, hnow, -, -⟩, hev, hout, -, -, hown⟩ := h
  have hp := Multi.sort_map (g := fun p : Pending v.event =>
      ErlangTerm.tuple [.int (τ p.id), requesterTerm σ p.requester, .bin p.external, requestTerm σ (funTerm σ) p.request])
    (f := fun p : Pending v.event =>
      ErlangTerm.tuple [.int (τ' p.id), requesterTerm σ' p.requester, .bin p.external, requestTerm σ' (funTerm σ') p.request])
    (fun ⟨_, ps, _, pr⟩ ⟨_, qs, _, qr⟩ ⟨hi, hs, hx, hr⟩ => by
      have hs' : requesterTerm σ' ps = requesterTerm σ qs := by
        cases hs with
        | machine n hk => simp only [requesterTerm, wireTerm_rel hσ h0 hk]
        | reaction n => rfl
      have hr' : requestTerm σ' (funTerm σ') pr = requestTerm σ (funTerm σ) qr := by
        cases hr with
        | mk n i o j hv he ha =>
          cases he with
          | command => simp only [requestTerm, Ty.canonBy_rel hσ h0 _ _ _ hv, Ensures.get?, Option.toList, List.map,
              funTerm_rel hσ h0 ha]
          | query he => simp only [requestTerm, Ty.canonBy_rel hσ h0 _ _ _ hv, Ensures.get?, Option.toList, List.map,
              funTerm_rel hσ h0 ha, funTerm_rel hσ h0 he]
      rw [hτ hi, hs', hx, hr']) hpend
  have ho := Multi.sort_map
    (f := fun o : OutLine => ErlangTerm.tuple [.int (τ' o.id), .bin o.external, .bin o.name, wireTerm σ' o.input])
    (g := fun o : OutLine => ErlangTerm.tuple [.int (τ o.id), .bin o.external, .bin o.name, wireTerm σ o.input])
    (fun o o' ⟨hi, hx, hm, hw⟩ => by rw [hτ hi, hx, hm, wireTerm_rel hσ h0 hw]) hout
  have hq := Multi.sort_map (f := ownTerm σ' (funTerm σ')) (g := ownTerm σ (funTerm σ))
    (fun x y hxy => by
      cases hxy with
      | command n c i j hv hf => simp only [ownTerm, Ty.canonBy_rel hσ h0 _ _ _ hv, funTerm_rel hσ h0 hf]
      | query n c i o hv hf => simp only [ownTerm, Ty.canonBy_rel hσ h0 _ _ _ hv, funTerm_rel hσ h0 hf]) hown
  simp only [accTerm, Ty.canonBy_rel hσ h0 _ _ _ hrec, machinesTerm_rel hσ h0 _ _ hmach, hp,
    PartialBijection.point_eq h0 hnow, hf, hn, Multi.sort_map (fun x y => Ty.canonBy_rel hσ h0 v.event x y) hev, ho, hq]

/-- A counter renaming that fixes every counter but `f` and `f + 1` agrees with keeping or swapping the two. -/
theorem ctr_choice {R : PartialBijection} (hfix : ∀ n, (n < f ∨ f + 2 ≤ n) → R.rel n n) :
    ∃ ρ, CtrRen f ρ ∧ ∀ {c c'}, R.rel c c' → ρ c = c' := by
  have out : ∀ {c c'}, R.rel c c' → (c < f ∨ f + 2 ≤ c ∨ c' < f ∨ f + 2 ≤ c') → c = c' := by
    intro c c' h hc
    rcases hc with hc | hc | hc | hc
    · exact R.func (hfix c (.inl hc)) h
    · exact R.func (hfix c (.inr hc)) h
    · exact R.inj h (hfix c' (.inl hc))
    · exact R.inj h (hfix c' (.inr hc))
  by_cases hs : R.rel f (f + 1) ∨ R.rel (f + 1) f
  · refine ⟨swapFn f, .inr rfl, fun {c c'} h => ?_⟩
    by_cases hc : c < f ∨ f + 2 ≤ c ∨ c' < f ∨ f + 2 ≤ c'
    · have e := out h hc
      subst e
      unfold swapFn; split <;> (try split) <;> omega
    · rcases hs with hs | hs
      · have : c = f → c' = f + 1 := fun e => R.func (e ▸ h) hs
        have : c' = f + 1 → c = f := fun e => R.inj (e ▸ h) hs
        unfold swapFn; split <;> (try split) <;> omega
      · have : c = f + 1 → c' = f := fun e => R.func (e ▸ h) hs
        have : c' = f → c = f + 1 := fun e => R.inj (e ▸ h) hs
        unfold swapFn; split <;> (try split) <;> omega
  · refine ⟨id, .inl rfl, fun {c c'} h => ?_⟩
    by_cases hc : c < f ∨ f + 2 ≤ c ∨ c' < f ∨ f + 2 ≤ c'
    · exact out h hc
    · show c = c'
      have : ¬ (c = f ∧ c' = f + 1) := fun ⟨e, e'⟩ => hs (.inl (by subst e; subst e'; exact h))
      have : ¬ (c = f + 1 ∧ c' = f) := fun ⟨e, e'⟩ => hs (.inr (by subst e; subst e'; exact h))
      omega

theorem CtrRen.comp {σ ρ : Nat → Nat} (hσ : CtrRen f σ) (hρ : CtrRen f ρ) : CtrRen f (σ ∘ ρ) := by
  rcases hσ with rfl | rfl <;> rcases hρ with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (funext fun a => swapFn_swapFn f a)

/-- A wire renaming that keeps every id below `n0` maps the ids from `n0` on to ids from `n0` on. -/
theorem eraseNew_rel {W : PartialBijection} (hw : ∀ i < n0, W.rel i i) {i j : Nat} (h : W.rel i j) :
    eraseNew n0 i = eraseNew n0 j := by
  unfold eraseNew
  by_cases hi : i < n0
  · obtain rfl := W.func (hw i hi) h
    rfl
  · by_cases hj : j < n0
    · obtain rfl := W.inj h (hw j hj)
      exact absurd hj hi
    · simp only [hi, hj, ite_false]

theorem covered_of_renamed {a b : Acc v} (h : RenamedFrom f n0 a b) (hf : a.state.fresh = f + 2) :
    SwapCovered f n0 a b := by
  obtain ⟨R, h0, hr, hfr, hn, -, hfix, hw⟩ := h
  obtain ⟨ρ, hρ, hρR⟩ := ctr_choice (R := R.ctr) (f := f) fun n hn' => hfix n (hf ▸ hn')
  intro σ hσ
  exact ⟨σ ∘ ρ, hσ.comp hρ, (accTerm_rel (fun {c c'} h => by simp only [Function.comp, hρR h])
    (fun h => eraseNew_rel hw h) h0 hr hfr hn).symm⟩

/-- `Same` keeps the counter, and from the counter two effects end at, each side covers the other. -/
theorem covered_of_same {a b : Acc v} (h : Same f n0 a b) :
    a.state.fresh = b.state.fresh ∧ (a.state.fresh = f + 2 → SwapCovered f n0 a b ∧ SwapCovered f n0 b a) := by
  induction h with
  | @base a b h =>
    have hfr : a.state.fresh = b.state.fresh := by obtain ⟨_, _, _, e, _⟩ := h; exact e
    exact ⟨hfr, fun hf => ⟨covered_of_renamed h hf, covered_of_renamed h.symm (hfr ▸ hf)⟩⟩
  | refl a => exact ⟨rfl, fun _ => ⟨fun σ hσ => ⟨σ, hσ, rfl⟩, fun σ hσ => ⟨σ, hσ, rfl⟩⟩⟩
  | symm _ ih => exact ⟨ih.1.symm, fun hf => (ih.2 (ih.1 ▸ hf)).symm⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun hf => ?_⟩
    have h1 := ih1.2 hf
    have h2 := ih2.2 (ih1.1 ▸ hf)
    refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
    · obtain ⟨σ1, hσ1, e1⟩ := h2.1 σ hσ
      obtain ⟨σ2, hσ2, e2⟩ := h1.1 σ1 hσ1
      exact ⟨σ2, hσ2, e1.trans e2⟩
    · obtain ⟨σ1, hσ1, e1⟩ := h1.2 σ hσ
      obtain ⟨σ2, hσ2, e2⟩ := h2.2 σ1 hσ1
      exact ⟨σ2, hσ2, e1.trans e2⟩

/-- Steps in progress that `Same` relates, from the counter two effects end at, meet under one of the two counter
renamings. -/
theorem same_meets {A C : Acc v} (h : Same f n0 A C) (hf : A.state.fresh = f + 2) : sameUpToSwap f n0 A C = true := by
  obtain ⟨σ, hσ, e⟩ := ((covered_of_same h).2 hf).2 id (.inl rfl)
  simp only [sameUpToSwap, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  rcases hσ with rfl | rfl
  · exact .inl e.symm
  · exact .inr e.symm

end Complete

/-- Where two effects hold only names made before their step, as the step in progress does, the actual other order
ends as the canonical one with the two effects' counters swapped: the comparison a commute question makes of `A` with
the actual other order stands for the one `sameUpToSwap` makes with the counters swapped. -/
theorem swap_meets (T : List TypeDecl) (hv : v.Equivariant) {a0 : Acc v} (ha : Below Acc.Self a0.state.fresh a0)
    {e1 e2 : OwnEffectV v.event} (he1 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh e1)
    (he2 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh e2) {c1 D C : Acc v}
    (h1 : runOwn T a0 e2 = .ok c1) (h2 : runOwn T c1 e1 = .ok D) (hC : canonOther T a0 e1 e2 = .ok C) :
    orderTerm id a0.state.nextId D = orderTerm (swapFn a0.state.fresh) a0.state.nextId C := by
  generalize hf : a0.state.fresh = f at ha he1 he2 ⊢
  have hA := (ha _ (PartialBijection.swap_fixes f)).1
  have hctr : (PartialBijection.swap f).rel f (f + 1) := by show _ = _; simp [swapFn]
  have hl := runOwn_rel T hv (R := ⟨PartialBijection.swap f, PartialBijection.refl⟩) (a := a0)
    (a' := a0.withFresh (f + 1)) (hA.withFresh f (f + 1)) (by rw [hf]; exact hctr) (he2 _ (PartialBijection.swap_fixes f))
  have hfr1 : c1.state.fresh = f + 1 := by rw [runOwn_fresh T h1, hf]
  rcases hl with ⟨h1', -⟩ | ⟨b, c', R', hb1, hc1, hc, hb, -, -, hn, hl1, hw1⟩
  · rw [h1] at h1'; exact h1'.elim
  rw [h1] at hb1; cases hb1
  have hctr2 : R'.ctr.rel (f + 1) f := by rw [hc]; show _ = _; simp [swapFn]
  have hl2 := runOwn_rel T hv (hb.withFresh (f + 1) f) hctr2 (by rw [hc]; exact he1 _ (PartialBijection.swap_fixes f))
  have hb1 : c1 = c1.withFresh (f + 1) := by rw [← hfr1]; rfl
  rw [← hb1] at hl2
  simp only [canonOther, hf, hc1, bind, Except.bind] at hC
  rcases hl2 with ⟨h3, -⟩ | ⟨d, d', R'', h3, h4, hc', hd, -, -, hn', hl2, hw2⟩
  · rw [h2] at h3; exact h3.elim
  rw [h2] at h3; cases h3
  rw [h4] at hC
  simp only [pure, Except.pure, Except.ok.injEq] at hC
  subst hC
  simp only [Acc.withFresh] at hn hn' hl1 hl2 hw1 hw2
  have hfD : D.state.fresh = f + 2 := by rw [runOwn_fresh T h2, hfr1]
  have hrel := (hd.withFresh D.state.fresh (f + 2)).mapWire
    (σ := wireSwap a0.state.nextId c'.state.nextId d'.state.nextId) wireSwap_inj fun _ => wireSwap_lt
  have hw : ∀ i < a0.state.nextId,
      (R''.wire.post (wireSwap a0.state.nextId c'.state.nextId d'.state.nextId) wireSwap_inj).rel i i := fun i hi =>
    ⟨i, hw2 (by omega) (by omega) (hw1 hi (by omega) rfl), by unfold wireSwap; split <;> (try split) <;> omega⟩
  refine accTerm_rel (fun {c c2} h => ?_) (fun h => eraseNew_rel hw h) (by show R''.ctr.shift = 0; rw [hc', hc]; rfl)
    hrel (by simp [Acc.mapWire, Acc.withFresh, hfD]) (by simp [Acc.mapWire, Acc.withFresh]; omega)
  have h' : (PartialBijection.swap f).rel c c2 := by
    have e : R''.ctr = PartialBijection.swap f := hc'.trans hc
    rw [← e]; exact h
  change c2 = swapFn f c at h'
  rw [h', swapFn_swapFn]
  rfl


/-- Two effects whose orders show a disabling, a fault in one order only, or different ends under both counter renamings
does not commute. -/
theorem commute_violates (T : List TypeDecl) {a0 : Step.Acc v} {e1 e2 : OwnEffectV v.event}
    (hr : (commuteOrders T a0 e1 e2).violated = true) : ¬ Step.Commutes T a0 e1 e2 := by
  intro hc
  unfold commuteOrders at hr
  cases h1 : Step.runOwn T a0 e1 with
  | error _ => rw [h1] at hr; simp [CommuteOrders.violated] at hr
  | ok b =>
    rw [h1] at hr
    obtain ⟨hc1, hc2⟩ := hc b h1
    cases h2 : Step.runOwn T (a0.withFresh (a0.state.fresh + 1)) e2 <;>
      cases h3 : Step.runOwn T b e2 <;> cases h4 : Step.canonOther T a0 e1 e2 <;>
      simp only [h2, h3, h4] at hr hc1 hc2
    all_goals first
      | exact (hc2 _ rfl).elim
      | exact (hc1 _ rfl).elim (fun h => h.elim) fun h => h.2.elim
      | exact (hc1 _ rfl).elim (fun h => h.elim) fun h => h.1.elim
      | (simp [CommuteOrders.violated] at hr; done)
      | skip
    rename_i c A C
    have hs : Same a0.state.fresh a0.state.nextId A C :=
      (hc1 c rfl).elim id fun h => h.1.elim
    have hf : A.state.fresh = a0.state.fresh + 2 := by
      rw [runOwn_fresh T h3, runOwn_fresh T h1]
    simp [same_meets hs hf, CommuteOrders.violated] at hr

end Tazuna.Ir
