import Tazuna.Explore.Link
import Tazuna.Semantics.CommuteOrders

/-! Reading two effects' orders back from the terms `commuteOrders` compares them by: parts of steps in progress whose
order terms are equal relate under the renaming that relates the counters each side's term renames alike
(`keyBy_read`), kept functions of unique sites through their site (`funTerm_read`), pending requests up to their wire
ids (`pendingTerm_read`) and own effects (`ownTerm_read`). Two steps in progress two own effects' orders end in,
whose order terms with no counter renamed are equal, are then the same up to renaming the wire ids the effects sent
(`orderTerm_read`), the pending requests paired by their terms and the out lines following their requests. So two
effects whose orders `commuteOrders` reads as not violated commute (`commuteOrders_sound`). -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

mutual
theorem comparable_of_data : (t : Ty) → t.isData = true → t.holdsFn = false → t.comparable = true
  | .int, _, _ | .str, _, _ | .bool, _, _ | .param _, _, _ | .point _, _, _ | .span, _, _ | .id, _, _ => rfl
  | .list t, hd, hf | .bag t, hd, hf => comparable_of_data t hd hf
  | .table k w, hd, hf => by
    simp only [Ty.isData, Ty.holdsFn, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparable, comparable_of_data k hd.1 hf.1, comparable_of_data w hd.2 hf.2, Bool.and_self]
  | .tuple ts, hd, hf => comparables_of_data ts hd hf
  | .adt _ _ vs, hd, hf => comparabless_of_data vs hd hf
  | .fn .., _, hf => by simp [Ty.holdsFn] at hf
  | .dsl k _, hd, _ => by simpa [Ty.isData, Ty.comparable] using hd
theorem comparables_of_data : (ts : List Ty) → Ty.isDatas ts = true → Ty.holdsFns ts = false → Ty.comparables ts = true
  | [], _, _ => rfl
  | t :: ts, hd, hf => by
    simp only [Ty.isDatas, Ty.holdsFns, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparables, comparable_of_data t hd.1 hf.1, comparables_of_data ts hd.2 hf.2, Bool.and_self]
theorem comparabless_of_data : (vs : List (List Ty)) → Ty.isDatass vs = true → Ty.holdsFnss vs = false →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ts :: vs, hd, hf => by
    simp only [Ty.isDatass, Ty.holdsFnss, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparabless, comparables_of_data ts hd.1 hf.1, comparabless_of_data vs hd.2 hf.2, Bool.and_self]
end

/-- A kept function's captured values are comparable: they are data and hold no function. -/
theorem Fun.comparable {t : Ty} (f : Fun t) : (Ty.tuple f.Γ).comparable = true :=
  comparable_of_data _ f.source.hΓ f.source.hF

section Lists
variable {α β γ : Type}

attribute [local instance] lexOrd in
/-- Lists whose images sort alike are related as multisets by any relation equal images of their items imply. -/
theorem sort_read {r : α → β → Prop} {f : α → ErlangTerm} {g : β → ErlangTerm} {xs : List α} {ys : List β}
    (hr : ∀ a ∈ xs, ∀ b ∈ ys, f a = g b → r a b) (h : ErlangTerm.sort (xs.map f) = ErlangTerm.sort (ys.map g)) :
    Multi r xs ys :=
  (perm_map_multi ((ErlangTerm.sort_eq_iff _ _).1 h)).imp_mem hr

end Lists

section Read
variable {σ σ' : Nat → Nat} {R : PartialBijection}

/-- Values of a comparable type whose terms are equal relate by `R`, where `R` relates the counters `σ` and `σ'`
rename alike. -/
theorem canonBy_read (hR : ∀ c c', σ c = σ' c' → R.rel c c') (hsh : R.shift = 0) {t : Ty} (hc : t.comparable = true)
    {x y : t.den0} (h : Ty.canonBy σ 0 t x = Ty.canonBy σ' 0 t y) : Ty.rel0 R t x y :=
  keyBy_read (A := fun _ => True) (B := fun _ => True) (fun c c' _ _ => hR c c') (by rw [hsh]; rfl) t hc x y
    (fun _ _ => trivial) (fun _ _ => trivial) h

/-- Kept functions of the unique sites `P` whose terms are equal relate: the site gives the source, and the captured
values read back. -/
theorem funTerm_read {P : List AnySite} (hP : SitesUnique P) (hR : ∀ c c', σ c = σ' c' → R.rel c c')
    (hsh : R.shift = 0) {t : Ty} {f g : Fun t} (hf : f.asSite ∈ P) (hg : g.asSite ∈ P)
    (h : funTerm σ f = funTerm σ' g) : Fun.Rel R f g := by
  have hcf := Fun.comparable f
  simp only [funTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h
  obtain ⟨hs, -, he⟩ := h
  have e := site_eq hP hf hg (siteTerm_inj hs)
  obtain ⟨⟨Γ, ⟨site, G, defs, hΓ, hF, body⟩, env⟩, ht⟩ := f
  obtain ⟨⟨Γ', ⟨site', G', defs', hΓ', hF', body'⟩, env'⟩, ht'⟩ := g
  simp only [Closure.asSite, AnySite.mk.injEq, true_and] at e
  obtain ⟨rfl, e⟩ := e
  simp only [heq_eq_eq] at e
  cases e
  exact DataSite.fn_rel ⟨⟨site, G, defs, hΓ, hF, body⟩, ht⟩ (canonBy_read hR hsh hcf he)

theorem wireTerm_read (hR : ∀ c c', σ c = σ' c' → R.rel c c') (hsh : R.shift = 0) {w w' : WireVal}
    (hc : w.1.comparable = true) (h : wireTerm σ w = wireTerm σ' w') : WireVal.Rel R w w' := by
  obtain ⟨t, x⟩ := w
  obtain ⟨t', x'⟩ := w'
  simp only [wireTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h
  obtain ⟨ht, hx⟩ := h
  obtain rfl := Ty.term_inj _ ht
  exact .mk (canonBy_read hR hsh hc hx)

theorem requesterTerm_read (hR : ∀ c c', σ c = σ' c' → R.rel c c') (hsh : R.shift = 0) {a b : Requester}
    (ha : ∀ n t k, a = .machine n ⟨t, k⟩ → t.comparable = true) (h : requesterTerm σ a = requesterTerm σ' b) :
    Requester.Rel R a b := by
  match a, b, h with
  | .machine n ⟨t, k⟩, .machine n' w, h =>
    simp only [requesterTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨rfl, hk⟩ := h
    exact .machine n (wireTerm_read hR hsh (ha n t k rfl) hk)
  | .reaction n, .reaction n', h =>
    simp only [requesterTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    subst h
    exact .reaction n
  | .machine .., .reaction _, h | .reaction _, .machine .., h => simp [requesterTerm] at h

/-- The term of a pending request with its wire id renamed by `τ`, as `accTerm` lists it. -/
abbrev pendTerm (σ τ : Nat → Nat) {e : Ty} (p : Pending e) : ErlangTerm :=
  .tuple [.int (τ p.id), requesterTerm σ p.requester, .bin p.external, requestTerm σ (funTerm σ) p.request]

/-- Pending requests whose terms are equal relate, but for their wire ids, which the terms rename. -/
theorem pendingTerm_read {P : List AnySite} (hP : SitesUnique P) (hR : ∀ c c', σ c = σ' c' → R.rel c c')
    (hsh : R.shift = 0) {τ τ' : Nat → Nat} {e : Ty} {p q : Pending e} (hp : PendingKeyable P p)
    (hq : PendingKeyable P q) (h : pendTerm σ τ p = pendTerm σ' τ' q) :
    τ p.id = τ' q.id ∧ Requester.Rel R p.requester q.requester ∧ p.external = q.external ∧
      RequestV.Rel R p.request q.request := by
  obtain ⟨id, snd, ext, name, input, output, rej, value, ens, onA⟩ := p
  obtain ⟨id', snd', ext', name', input', output', rej', value', ens', onA'⟩ := q
  simp only [pendTerm, requestTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.int.injEq, Int.natCast_inj,
    ErlangTerm.bin.injEq, ErlangTerm.list.injEq, and_true] at h
  obtain ⟨hid, hsnd, rfl, rfl, hin, hout, hrej, hval, hens, hon⟩ := h
  obtain rfl := Ty.term_inj _ hin
  obtain rfl := Ty.term_inj _ hout
  have hopt : ∀ a b : Option Ty, a.toList.map Ty.term = b.toList.map Ty.term → a = b := by
    intro a b h
    cases a <;> cases b <;> simp only [Option.toList_none, Option.toList_some, List.map_nil, List.map_cons,
      List.cons.injEq, and_true, reduceCtorEq] at h ⊢
    · rw [Ty.term_inj _ h]
  obtain rfl := hopt rej rej' hrej
  refine ⟨hid, requesterTerm_read hR hsh hp.requester hsnd, rfl, .mk _ _ _ _ (canonBy_read hR hsh hp.input hval) ?_
    (funTerm_read hP hR hsh hp.onAnswer.1 hq.onAnswer.1 hon)⟩
  cases ens with
  | command => cases ens' with
    | command => exact .command
  | query f => cases ens' with
    | query g =>
      simp only [Ensures.get?, Option.toList, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hens
      exact .query (funTerm_read hP hR hsh (hp.ensures f rfl).1 (hq.ensures g rfl).1 hens)

/-- Own effects of the unique sites `P` whose terms are equal relate: their inputs are comparable. -/
theorem ownTerm_read {P : List AnySite} (hP : SitesUnique P) (hR : ∀ c c', σ c = σ' c' → R.rel c c')
    (hsh : R.shift = 0) {e : Ty} {x y : OwnEffectV e} (hx : x.Reach P) (hy : y.Reach P)
    (h : ownTerm σ (funTerm σ) x = ownTerm σ' (funTerm σ') y) :
    OwnEffectV.Rel R x y := by
  match x, y, h with
  | .command n c i j v f, .command n' c' i' j' v' f', h =>
    simp only [ownTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨-, rfl, hc', hi, hj, hv, hf⟩ := h
    obtain rfl := Ty.term_inj _ hc'
    obtain rfl := Ty.term_inj _ hi
    obtain rfl := Ty.term_inj _ hj
    exact .command n c i j (canonBy_read hR hsh hx.2 hv) (funTerm_read hP hR hsh hx.1 hy.1 hf)
  | .query n c i o v f, .query n' c' i' o' v' f', h =>
    simp only [ownTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.bin.injEq, and_true] at h
    obtain ⟨-, rfl, hc', hi, ho, hv, hf⟩ := h
    obtain rfl := Ty.term_inj _ hc'
    obtain rfl := Ty.term_inj _ hi
    obtain rfl := Ty.term_inj _ ho
    exact .query n c i o (canonBy_read hR hsh hx.2 hv) (funTerm_read hP hR hsh hx.1 hy.1 hf)
  | .command .., .query .., h | .query .., .command .., h => simp [ownTerm] at h

end Read

section Pairing
variable {α β : Type}

/-- Items that two lists pair place by place, the first list's keys all distinct, pair one key with one key. -/
theorem zip_func {f : α → Nat} {g : β → Nat} : {xs : List α} → {ys : List β} → (xs.map f).Nodup →
    ∀ {x x' : α × β}, x ∈ xs.zip ys → x' ∈ xs.zip ys → f x.1 = f x'.1 → g x.2 = g x'.2
  | [], _, _, _, _, hx, _, _ => by simp at hx
  | _ :: _, [], _, _, _, hx, _, _ => by simp at hx
  | a :: xs, b :: ys, hn, x, x', hx, hx', he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.zip_cons_cons, List.mem_cons] at hx hx'
    rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
    · rfl
    · exact absurd (List.mem_map_of_mem (f := f) (List.of_mem_zip hx').1) (by simpa [he] using hn.1)
    · exact absurd (List.mem_map_of_mem (f := f) (List.of_mem_zip hx).1) (by simpa [he] using hn.1)
    · exact zip_func hn.2 hx hx' he

theorem mem_zip_swap {x : α × β} : {xs : List α} → {ys : List β} → x ∈ xs.zip ys → x.swap ∈ ys.zip xs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_zip_swap h)

theorem forall2_zip_imp {r r' : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    (∀ x ∈ xs.zip ys, r x.1 x.2 → r' x.1 x.2) → Forall2 r' xs ys
  | [], [], _, _ => trivial
  | a :: xs, b :: ys, ⟨hab, h⟩, hr => ⟨hr (a, b) (by simp) hab,
      forall2_zip_imp h fun x hx => hr x (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hx)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

end Pairing

section Core
variable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

/-- The wire ids that two lists of pending requests hold place by place from `n0` on paired, every id below `n0`
kept. -/
def pairWire {e : Ty} (n0 : Nat) (ps qs : List (Pending e)) (hp : (ps.map (·.id)).Nodup)
    (hq : (qs.map (·.id)).Nodup) : PartialBijection where
  rel i j := (i < n0 ∧ i = j) ∨ (n0 ≤ i ∧ n0 ≤ j ∧ ∃ x ∈ ps.zip qs, x.1.id = i ∧ x.2.id = j)
  func := by
    intro a b b' h h'
    rcases h with ⟨ha, rfl⟩ | ⟨ha, -, x, hx, h1, h2⟩ <;> rcases h' with ⟨ha', rfl⟩ | ⟨ha', -, x', hx', h1', h2'⟩
    · rfl
    · omega
    · omega
    · rw [← h2, ← h2']
      exact zip_func hp hx hx' (h1.trans h1'.symm)
  inj := by
    intro a a' b h h'
    rcases h with ⟨ha, rfl⟩ | ⟨-, hb, x, hx, h1, h2⟩ <;> rcases h' with ⟨ha', e⟩ | ⟨-, hb', x', hx', h1', h2'⟩
    · exact e.symm
    · omega
    · omega
    · rw [← h1, ← h1']
      exact zip_func hq (mem_zip_swap hx) (mem_zip_swap hx') (h2.trans h2'.symm)

theorem eraseNew_cases {n0 i j : Nat} (h : eraseNew n0 i = eraseNew n0 j) :
    (i < n0 → j = i) ∧ (j < n0 → i = j) ∧ (n0 ≤ i → n0 ≤ j) := by
  unfold eraseNew at h
  by_cases hi : i < n0 <;> by_cases hj : j < n0 <;> simp only [hi, hj, ite_true, ite_false] at h <;> omega

theorem line_rel {R : Renaming} {e : Ty} {p q : Pending e} (h : Pending.Rel R p q) : OutLine.Rel R p.line q.line := by
  obtain ⟨pid, psnd, pext, preq⟩ := p
  obtain ⟨qid, qsnd, qext, qreq⟩ := q
  obtain ⟨hi, -, hx, hr⟩ := h
  cases hr with
  | mk n i o j hv he ha => exact ⟨hi, hx, rfl, .mk hv⟩

theorem instTerm_read {r e : Ty} {m : MachineV r e} (hk : m.key.comparable = true) (hs : m.state.comparable = true)
    {i j : Instance m} (h : instTerm id i = instTerm id j) : Instance.Rel PartialBijection.refl i j := by
  simp only [instTerm, ErlangTerm.tuple.injEq, List.cons.injEq, and_true] at h
  exact ⟨canonBy_read (fun _ _ h => h) rfl hk h.1, canonBy_read (fun _ _ h => h) rfl hs h.2⟩

theorem machinesTerm_read {r e : Ty} : {ms : List (MachineV r e)} →
    (∀ m ∈ ms, m.key.comparable = true ∧ m.state.comparable = true) → (x y : Machines ms) →
    Machines.Rel PartialBijection.refl x x → Machines.Rel PartialBijection.refl y y →
    machinesTerm id x = machinesTerm id y → Machines.Rel PartialBijection.refl x y
  | [], _, .nil, .nil, _, _, _ => trivial
  | m :: _, hc, .cons l rest, .cons l' rest', hx, hy, h => by
    simp only [machinesTerm, List.cons.injEq, ErlangTerm.list.injEq] at h
    have hm := hc m List.mem_cons_self
    exact ⟨⟨sort_read (fun a _ b _ => instTerm_read hm.1 hm.2) h.1, hx.1.2.1, hy.1.2.1⟩,
      machinesTerm_read (fun m' h' => hc m' (List.mem_cons_of_mem _ h')) rest rest' hx.2 hy.2 h.2⟩

/-- What reading a step in progress back from its order term needs of it, run from a step in progress whose pending
requests and out lines are `base` and `outs` and whose next wire id is `n0`: it relates to itself with every counter
and every wire id below `n0` kept, its pending requests keep their invariant, its queue is of the sites `P`, and it
sent after `base` and `outs`. -/
structure ReadOk (P : List AnySite) (base : List (Pending v.event)) (outs : List OutLine) (n0 : Nat) (a : Acc v) :
    Prop where
  self : ∃ W : PartialBijection, (∀ i < n0, W.rel i i) ∧ Acc.Rel ⟨PartialBijection.refl, W⟩ a a
  inv : PendingInv P a.state
  queue : QueueOk P a
  sent : Sent base outs a
  next : n0 ≤ a.state.nextId

theorem ReadOk.withFresh {base : List (Pending v.event)} {outs : List OutLine} {n0 : Nat} {a : Acc v}
    (h : ReadOk P base outs n0 a) (k : Nat) : ReadOk P base outs n0 (a.withFresh k) :=
  ⟨h.self, h.inv.congr rfl rfl, h.queue, h.sent, h.next⟩

/-- An own step keeps what reading needs. -/
theorem ReadOk.run (chk : Checked P T v) (hv : v.Equivariant) {base : List (Pending v.event)} {outs : List OutLine}
    {n0 : Nat} {a b : Acc v} (h : ReadOk P base outs n0 a) {e : OwnEffectV v.event}
    (he : OwnEffectV.Rel PartialBijection.refl e e) (hb : runOwn T a e = .ok b) : ReadOk P base outs n0 b := by
  obtain ⟨W, hW, ha⟩ := h.self
  rcases runOwn_rel T hv ha rfl he with ⟨h1, -⟩ | ⟨b1, b2, ⟨c, W'⟩, h1, h2, hc, hr, -, -, -, hl, hx⟩
  · rw [hb] at h1; exact h1.elim
  · rw [hb] at h1 h2
    cases h1; cases h2
    obtain rfl : c = PartialBijection.refl := hc
    exact ⟨⟨W', fun i hi => hx (by have := h.next; omega) (by have := h.next; omega) (hW i hi), hr⟩,
      runOwn_inv T chk.sites chk.reach a h.inv e hb, runOwn_queue T chk.sites chk.reach a h.inv h.queue e hb,
      runOwn_sent T a e h.sent b hb, by have := h.next; omega⟩

/-- Two steps in progress, sent from one step's pending requests `base` (ids below `n0`) and out lines `outs`, whose
order terms with no counter renamed are equal, are the same up to renaming the wire ids they sent from `n0` on. -/
theorem orderTerm_read (chk : Checked P T v) {n0 f0 : Nat} {base : List (Pending v.event)} {outs : List OutLine}
    (hb : ∀ p ∈ base, p.id < n0) (houts : Multi (OutLine.Rel ⟨PartialBijection.refl, PartialBijection.refl⟩) outs outs)
    (hob : ∀ o ∈ outs, o.id < n0) {A X : Acc v} (hA : ReadOk P base outs n0 A) (hX : ReadOk P base outs n0 X)
    (h : orderTerm id n0 A = orderTerm id n0 X) : RenamedFrom f0 n0 A X := by
  have hR : ∀ c c' : Nat, id c = id c' → PartialBijection.refl.rel c c' := fun _ _ h => h
  have hP := chk.sites
  simp only [orderTerm, accTerm, ErlangTerm.tuple.injEq, List.cons.injEq, ErlangTerm.list.injEq,
    ErlangTerm.int.injEq, Int.natCast_inj, and_true] at h
  obtain ⟨hrec, hmach, hpend, hnow, hfr, hnx, hev, -, hown⟩ := h
  -- Pending requests pair by their terms; the pairing names the wire renaming.
  obtain ⟨zs, hF, hperm⟩ := perm_map_multi ((ErlangTerm.sort_eq_iff _ _).1 hpend)
  have hzn : (zs.map (·.id)).Nodup := (hperm.map _).nodup_iff.2 hX.inv.nodup
  let W := pairWire n0 A.state.pending zs hA.inv.nodup hzn
  have hW : ∀ i < n0, W.rel i i := fun i hi => .inl ⟨hi, rfl⟩
  have hF' : Forall2 (fun p q => Pending.Rel ⟨PartialBijection.refl, W⟩ p q ∧ (p.id < n0 → q.id = p.id) ∧
      (q.id < n0 → p.id = q.id)) A.state.pending zs := by
    refine forall2_zip_imp hF fun x hx he => ?_
    obtain ⟨hpm, hqm⟩ := List.of_mem_zip hx
    obtain ⟨hid, hrq, hext, hreq⟩ := pendingTerm_read hP hR rfl (keyable chk hA.inv _ hpm)
      (keyable chk hX.inv _ (hperm.mem_iff.1 hqm)) he
    obtain ⟨e1, e2, e3⟩ := eraseNew_cases hid
    have hw : W.rel x.1.id x.2.id := by
      by_cases h1 : x.1.id < n0
      · exact .inl ⟨h1, (e1 h1).symm⟩
      · exact .inr ⟨by omega, e3 (by omega), x, hx, rfl, rfl⟩
    exact ⟨⟨hw, hrq, hext, hreq⟩, e1, e2⟩
  -- New requests are those whose ids `base` does not hold; their out lines follow them.
  obtain ⟨psA, hpA, hoA⟩ := hA.sent
  obtain ⟨psX, hpX, hoX⟩ := hX.sent
  let φ : Pending v.event → Bool := fun p => decide (p.id ∉ base.map (·.id))
  have hφ : ∀ p q, (Pending.Rel ⟨PartialBijection.refl, W⟩ p q ∧ (p.id < n0 → q.id = p.id) ∧
      (q.id < n0 → p.id = q.id)) → φ p = φ q := by
    rintro p q ⟨-, h1, h2⟩
    have hlt : ∀ i ∈ base.map (·.id), i < n0 := fun i hi => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hi; exact hb p' hp'
    simp only [φ, decide_eq_decide]
    exact not_congr ⟨fun hp => (h1 (hlt _ hp)).symm ▸ hp, fun hq => (h2 (hlt _ hq)).symm ▸ hq⟩
  have hsplit : ∀ {Z : Acc v} {ps : List (Pending v.event)}, (Z.state.pending.map (·.id)).Nodup →
      Z.state.pending = base ++ ps → Z.state.pending.filter φ = ps := by
    intro Z ps hn hz
    rw [hz] at hn ⊢
    rw [List.map_append, List.nodup_append] at hn
    rw [List.filter_append, List.filter_eq_nil_iff.2 fun p hp => by simpa [φ] using ⟨p, hp, rfl⟩,
      List.filter_eq_self.2 fun p hp => by
        simp only [φ, decide_eq_true_eq]
        exact fun hm => hn.2.2 _ hm _ (List.mem_map_of_mem hp) rfl, List.nil_append]
  have hpend' : Multi (Pending.Rel ⟨PartialBijection.refl, W⟩) psA psX := by
    have := Multi.filter hφ (⟨zs, hF', hperm⟩ : Multi _ A.state.pending X.state.pending)
    rw [hsplit hA.inv.nodup hpA, hsplit hX.inv.nodup hpX] at this
    exact this.imp fun _ _ h => h.1
  have hout : Multi (OutLine.Rel ⟨PartialBijection.refl, W⟩) A.out X.out := by
    rw [hoA, hoX]
    exact (houts.imp_mem fun a ha b _ h => ⟨.inl ⟨hob a ha, h.1⟩, h.2⟩).append
      (hpend'.map fun _ _ h => line_rel h)
  have hcm := chk.machinesComparable
  obtain ⟨_, _, ⟨_, hmA, _, _, hbA, _⟩, _, _, hoA', _, _⟩ := hA.self
  obtain ⟨_, _, ⟨_, hmX, _, _, hbX, _⟩, _, _, hoX', _, _⟩ := hX.self
  have hcE : v.event.comparable = true := comparable_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.2.1.1
  refine ⟨⟨PartialBijection.refl, W⟩, rfl, ⟨⟨canonBy_read hR rfl chk.recordsComparable hrec,
    machinesTerm_read hcm _ _ hmA hmX hmach, ⟨zs, forall2_imp (fun _ _ h => h.1) hF', hperm⟩,
    by show _ = _ + 0; omega, hbA, hbX⟩,
    sort_read (fun a _ b _ => canonBy_read hR rfl hcE) hev, hout, hoA', hoX',
    sort_read (fun a ha b hb => ownTerm_read hP hR rfl (hA.queue a ha) (hX.queue b hb)) hown⟩,
    hfr, hnx, hA.next, fun _ _ => rfl, hW⟩

/-- Two own effects whose orders `commuteOrders` reads as not violated commute, from a step in progress whose names are
below its counter and whose pending requests and queue keep their invariants: a fault case gives `Commutes` outright,
and in the case `sameAsAsked` the order term `A` shares with the canonical order, or with the actual other order
(which the canonical one is with the two counters swapped, `swap_meets`), reads back as `Same` (`orderTerm_read`). -/
theorem commuteOrders_sound (chk : Checked P T v) (hv : v.Equivariant) {a0 : Acc v} (ha : BelowCounter a0)
    (hi : PendingInv P a0.state) (hq : QueueOk P a0) {e1 e2 : OwnEffectV v.event}
    (he1 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh e1)
    (he2 : Below (fun P x => OwnEffectV.Rel P x x) a0.state.fresh e2)
    (h : (commuteOrders T a0 e1 e2).violated = false) : Commutes T a0 e1 e2 := by
  have hfix : ∀ n, PartialBijection.refl.Fixes n := fun _ => ⟨rfl, fun _ _ => rfl⟩
  have hS0 := (ha _ (hfix _)).1
  have h0 : ReadOk P a0.state.pending a0.out a0.state.nextId a0 :=
    ⟨⟨_, fun _ _ => rfl, hS0⟩, hi, hq, ⟨[], by simp, by simp⟩, Nat.le_refl _⟩
  have hr1 := he1 _ (hfix _)
  have hr2 := he2 _ (hfix _)
  intro b hb
  unfold commuteOrders at h
  simp only [hb] at h
  cases h2 : runOwn T (a0.withFresh (a0.state.fresh + 1)) e2 with
  | error =>
    cases h3 : runOwn T b e2 with
    | error => exact ⟨fun c hc => (by cases hc), fun _ _ => trivial⟩
    | ok => simp [h2, h3, CommuteOrders.violated] at h
  | ok c =>
    refine ⟨fun c' _ => ?_, fun f hf => (by cases hf)⟩
    cases h3 : runOwn T b e2 with
    | error =>
      cases h4 : canonOther T a0 e1 e2 with
      | error => exact .inr ⟨trivial, trivial⟩
      | ok => simp [h2, h3, h4, CommuteOrders.violated] at h
    | ok A =>
      cases h4 : canonOther T a0 e1 e2 with
      | error => simp [h2, h3, h4, CommuteOrders.violated] at h
      | ok C =>
        refine .inl (show Same a0.state.fresh a0.state.nextId A C from ?_)
        obtain ⟨hl, hac⟩ := actual_canon T hv ha he1 he2
        rcases hl with ⟨-, hf⟩ | ⟨c1, -, -, hc1, -⟩
        · rw [h2] at hf; exact hf.elim
        have hagr := hac c1 hc1
        rw [h4] at hagr
        cases hD : runOwn T c1 e1 with
        | error =>
          rw [hD] at hagr
          rcases hagr with hl | ⟨-, hf⟩
          · exact hl.elim
          · exact hf.elim
        | ok D =>
        rw [hD] at hagr
        have hDC : Same a0.state.fresh a0.state.nextId D C := by
          rcases hagr with hl | ⟨-, hf⟩
          · exact hl
          · exact hf.elim
        simp only [h2, h3, h4, hc1, hD, bind, Except.bind] at h
        have hcond : (sameUpToSwap a0.state.fresh a0.state.nextId A C ||
            orderTerm id a0.state.nextId D == orderTerm id a0.state.nextId A) = true := by
          revert h; split
          · intro; assumption
          · simp [CommuteOrders.violated]
        simp only [sameUpToSwap, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hcond
        have hb0 : ∀ p ∈ a0.state.pending, p.id < a0.state.nextId := hi.below
        have hob : ∀ o ∈ a0.out, o.id < a0.state.nextId := hS0.2.2.2.1
        have hA := (h0.run chk hv hr1 hb).run chk hv hr2 h3
        have hDok := (h0.run chk hv hr2 hc1).run chk hv hr1 hD
        have viaD : orderTerm id a0.state.nextId D = orderTerm id a0.state.nextId A →
            Same a0.state.fresh a0.state.nextId A C := fun e =>
          .trans (.base (orderTerm_read chk hb0 hS0.2.2.1 hob hA hDok e.symm)) hDC
        rcases hcond with (e | e) | e
        · -- `C` is the canonical run's end with its wire ids renamed, which no order term sees.
          simp only [canonOther, h2, bind, Except.bind] at h4
          cases hd : runOwn T (c.withFresh a0.state.fresh) e1 with
          | error => rw [hd] at h4; cases h4
          | ok d =>
          rw [hd] at h4
          simp only [pure, Except.pure, Except.ok.injEq] at h4
          subst h4
          rw [orderTerm_mapWire (eraseNew_wireSwap _ _ _)] at e
          have hd' := (((h0.withFresh _).run chk hv hr2 h2).withFresh a0.state.fresh).run chk hv hr1 hd
          have hd'' := hd'.withFresh (a0.state.fresh + 2)
          obtain ⟨W, hW, hself⟩ := hd''.self
          have hfixw : ∀ i < a0.state.nextId, wireSwap a0.state.nextId c.state.nextId d.state.nextId i = i := by
            intro i hi; unfold wireSwap; split <;> (try split) <;> omega
          refine .trans (.base (orderTerm_read chk hb0 hS0.2.2.1 hob hA hd'' e.symm)) (.base ⟨_, rfl,
            hself.mapWire wireSwap_inj fun _ => wireSwap_lt, rfl, rfl, hd''.next, fun _ _ => rfl,
            fun i hi => ⟨i, hW i hi, (hfixw i hi).symm⟩⟩)
        · exact viaD ((swap_meets T hv ha he1 he2 hc1 hD h4).trans e)
        · exact viaD e

end Core

end Tazuna.Explore
