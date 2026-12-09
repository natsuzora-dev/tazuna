import Tazuna.Semantics.Step
import Tazuna.Semantics.Lists

namespace Tazuna.Ir

namespace Step

variable {v : ServiceV}

def Pending.line {e : Ty} (p : Pending e) : OutLine := ⟨p.id, p.external, p.request.name, ⟨p.request.input, p.request.value⟩⟩

def Writes (ds : List (String × ExternalDeclaredV)) {e : Ty} (x : (Requester × EffectV e) × Nat) (p : Pending e) : Prop :=
  ∃ r o, x.1.2 = .request r ∧ r.ownerIn ds = some o ∧ p = ⟨x.2, x.1.1, o, r⟩

theorem lt_of_append {α : Type} {f : α → Nat} {l l' : List α} {m n : Nat} (h : ∀ x ∈ l, f x < m) (hn : m ≤ n)
    (h' : ∀ x ∈ l', f x < n) : ∀ x ∈ l ++ l', f x < n := fun x hx =>
  (List.mem_append.1 hx).elim (fun hx => Nat.lt_of_lt_of_le (h x hx) hn) (h' x)

theorem lines_lt {e : Ty} {ps : List (Pending e)} {n : Nat} (h : ∀ p ∈ ps, p.id < n) :
    ∀ o ∈ ps.map Pending.line, o.id < n := by
  simpa [Pending.line] using h

def Acc.wrote (a : Acc v) (ps : List (Pending v.event)) (n : Nat) (hn : a.state.nextId ≤ n) (hps : ∀ p ∈ ps, p.id < n)
    (hge : ∀ p ∈ ps, a.state.nextId ≤ p.id) (hnd : (ps.map (·.id)).Nodup) : Acc v :=
  { a with
    state := { a.state with pending := a.state.pending ++ ps, nextId := n, pending_lt := lt_of_append a.state.pending_lt hn hps,
                            pending_nodup := nodup_of_append a.state.pending_nodup a.state.pending_lt hnd hge },
    out := a.out ++ ps.map Pending.line,
    out_lt := lt_of_append a.out_lt hn (lines_lt hps) }

theorem writes_lt {ds : List (String × ExternalDeclaredV)} {e : Ty} :
    {xs : List (Requester × EffectV e)} → {k : Nat} → {ps : List (Pending e)} →
    Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps → ∀ p ∈ ps, p.id < k + xs.length
  | [], _, [], _ => by simp
  | x :: xs, k, q :: ps, ⟨⟨_, _, _, _, hq⟩, hs⟩ => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hq]; simp
    · have := writes_lt hs p hp; simp only [List.length_cons]; omega
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

theorem writes_ge {ds : List (String × ExternalDeclaredV)} {e : Ty} :
    {xs : List (Requester × EffectV e)} → {k : Nat} → {ps : List (Pending e)} →
    Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps → ∀ p ∈ ps, k ≤ p.id
  | [], _, [], _ => by simp
  | x :: xs, k, q :: ps, ⟨⟨_, _, _, _, hq⟩, hs⟩ => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hq]; simp
    · have := writes_ge hs p hp; omega
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

theorem writes_nodup {ds : List (String × ExternalDeclaredV)} {e : Ty} :
    {xs : List (Requester × EffectV e)} → {k : Nat} → {ps : List (Pending e)} →
    Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps → (ps.map (·.id)).Nodup
  | [], _, [], _ => by simp
  | x :: xs, k, q :: ps, ⟨⟨_, _, _, _, hq⟩, hs⟩ => by
    refine List.nodup_cons.2 ⟨fun hm => ?_, writes_nodup hs⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    have := writes_ge hs p hp
    rw [hq] at e; simp only at e; omega
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

theorem writes_lt_length {ds : List (String × ExternalDeclaredV)} {e : Ty} {xs : List (Requester × EffectV e)}
    {k : Nat} {ps : List (Pending e)} (h : Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps) :
    ∀ p ∈ ps, p.id < k + ps.length := by
  have := Tazuna.Ir.forall2_length h
  simp only [List.length_zipIdx] at this
  rw [← this]; exact writes_lt h

def Acc.queued (a : Acc v) (os : List (OwnSend v)) : Acc v := { a with own := a.own ++ os }

abbrev reqsOf {e : Ty} (effs : List (Requester × EffectV e)) : List (Requester × EffectV e) := effs.filter (·.2.isRequest)

abbrev queuedOf {e : Ty} (effs : List (Requester × EffectV e)) : List (OwnEffectV e) :=
  effs.filterMap (·.2.own?)

theorem queuedOf_effect {e : Ty} : (effs : List (Requester × EffectV e)) →
    (queuedOf effs).map EffectV.own = (effs.filter (!·.2.isRequest)).map (·.2)
  | [] => rfl
  | (_, .request _) :: effs => by simpa [queuedOf, EffectV.own?, EffectV.isRequest] using queuedOf_effect effs
  | (_, .own _) :: effs => by
    simp only [queuedOf, List.filterMap_cons, EffectV.own?, List.map_cons, List.filter_cons,
      EffectV.isRequest, Bool.not_false, ↓reduceIte]
    exact congrArg _ (queuedOf_effect effs)

theorem length_queuedOf {e : Ty} (effs : List (Requester × EffectV e)) :
    (queuedOf effs).length = (effs.filter (!·.2.isRequest)).length := by
  simpa using congrArg List.length (queuedOf_effect effs)

/-- The own effects among `effs`, each with the proof that the service runs it. -/
def queuedOk : (effs : List (Requester × EffectV v.event)) → (∀ x ∈ effs, EffOk v x.2) → List (OwnSend v)
  | [], _ => []
  | (_, .request _) :: effs, h => queuedOk effs fun y hy => h y (List.mem_cons_of_mem _ hy)
  | (snd, .own o) :: effs, h =>
    ⟨o, h (snd, .own o) List.mem_cons_self⟩ :: queuedOk effs fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem queuedOk_append : (l1 l2 : List (Requester × EffectV v.event)) → (h : ∀ x ∈ l1 ++ l2, EffOk v x.2) →
    queuedOk (l1 ++ l2) h = queuedOk l1 (fun x hx => h x (List.mem_append_left _ hx)) ++
      queuedOk l2 (fun x hx => h x (List.mem_append_right _ hx))
  | [], _, _ => rfl
  | (_, .request _) :: l1, l2, _ => queuedOk_append l1 l2 _
  | (_, .own _) :: l1, l2, _ => congrArg _ (queuedOk_append l1 l2 _)

theorem queuedOk_val : (effs : List (Requester × EffectV v.event)) → (h : ∀ x ∈ effs, EffOk v x.2) →
    (queuedOk effs h).map (·.1) = queuedOf effs
  | [], _ => rfl
  | (_, .request _) :: effs, _ => queuedOk_val effs _
  | (_, .own _) :: effs, _ => congrArg _ (queuedOk_val effs _)

theorem start_requests (a : Acc v) : (effs : List (Requester × EffectV v.event)) → (h : ∀ x ∈ effs, EffOk v x.2) →
    (ps : List (Pending v.event)) →
    (hs : Tazuna.Ir.Forall2 (Writes v.declared) ((reqsOf effs).zipIdx a.state.nextId) ps) →
    start a effs h = (a.wrote ps (a.state.nextId + (reqsOf effs).length) (Nat.le_add_right _ _)
      (writes_lt hs) (writes_ge hs) (writes_nodup hs)).queued (queuedOk effs h)
  | [], _, [], _ => by
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [start, Acc.wrote, Acc.queued, queuedOk]
  | (snd, .request r) :: effs, h, p :: ps, ⟨⟨r', o, he, ho, hp⟩, hs⟩ => by
    simp only at he hp
    cases he
    subst hp
    have h1 : start a ((snd, .request r) :: effs) h =
        start (a.wrote [⟨a.state.nextId, snd, o, r⟩] (a.state.nextId + 1) (Nat.le_succ _) (by simp) (by simp) (by simp))
          effs fun y hy => h y (List.mem_cons_of_mem _ hy) := by
      obtain rfl := (Option.get_of_eq_some (h _ List.mem_cons_self) ho).symm
      rfl
    rw [h1, start_requests _ effs _ ps hs]
    have hl : (reqsOf ((snd, EffectV.request r) :: effs)).length = (reqsOf effs).length + 1 := by
      simp [reqsOf, EffectV.isRequest]
    have hq : queuedOk ((snd, EffectV.request r) :: effs) h = queuedOk effs fun y hy => h y (List.mem_cons_of_mem _ hy) :=
      rfl
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp only [hl, hq, Acc.wrote, Acc.queued, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      Pending.line]
    congr 2
    omega
  | (snd, .own o) :: effs, h, ps, hs => by
    have h1 : start a ((snd, .own o) :: effs) h =
        start (a.queued [⟨o, h _ List.mem_cons_self⟩]) effs fun y hy => h y (List.mem_cons_of_mem _ hy) := rfl
    have hr : reqsOf ((snd, EffectV.own o) :: effs) = reqsOf effs := rfl
    have hq : queuedOk ((snd, EffectV.own o) :: effs) h =
        ⟨o, h _ List.mem_cons_self⟩ :: queuedOk effs fun y hy => h y (List.mem_cons_of_mem _ hy) := rfl
    rw [hr] at hs
    rw [h1, start_requests (a.queued _) effs _ ps hs]
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [Acc.wrote, Acc.queued, hr, hq]
  | [], _, _ :: _, h => h.elim
  | (_, .request _) :: _, _, [], h => h.elim

end Step

end Tazuna.Ir
