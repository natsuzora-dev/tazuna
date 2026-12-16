import Tazuna.Semantics.Step
import Tazuna.Semantics.Lists

namespace Tazuna.Ir

variable {T : List TypeDecl}

namespace Step

variable {v : ServiceV T}

def Pending.line {e : Ty} (p : Pending T e) : OutLine T := ⟨p.id, p.external, p.request.name, ⟨p.request.payload, p.request.value⟩⟩

def Writes (ds : List (String × (ExternalDeclaredV T))) {e : Ty} (x : (Requester T × RequestV T e) × Nat) (p : Pending T e) : Prop :=
  ∃ r o, x.1.2 = .external r ∧ r.ownerIn ds = some o ∧ p = ⟨x.2, x.1.1, o, r⟩

theorem lt_of_append {α : Type} {f : α → Nat} {l l' : List α} {m n : Nat} (h : ∀ x ∈ l, f x < m) (hn : m ≤ n)
    (h' : ∀ x ∈ l', f x < n) : ∀ x ∈ l ++ l', f x < n := fun x hx =>
  (List.mem_append.1 hx).elim (fun hx => Nat.lt_of_lt_of_le (h x hx) hn) (h' x)

theorem lines_lt {e : Ty} {ps : List (Pending T e)} {n : Nat} (h : ∀ p ∈ ps, p.id < n) :
    ∀ o ∈ ps.map Pending.line, o.id < n := by
  simpa [Pending.line] using h

def Acc.wrote (a : Acc v) (ps : List (Pending T v.event)) (n : Nat) (hn : a.state.nextId ≤ n) (hps : ∀ p ∈ ps, p.id < n)
    (hge : ∀ p ∈ ps, a.state.nextId ≤ p.id) (hnd : (ps.map (·.id)).Nodup) : Acc v :=
  { a with
    state := { a.state with pending := a.state.pending ++ ps, nextId := n, pending_lt := lt_of_append a.state.pending_lt hn hps,
                            pending_nodup := nodup_of_append a.state.pending_nodup a.state.pending_lt hnd hge },
    out := a.out ++ ps.map Pending.line,
    out_lt := lt_of_append a.out_lt hn (lines_lt hps) }

theorem writes_lt {ds : List (String × (ExternalDeclaredV T))} {e : Ty} :
    {xs : List (Requester T × RequestV T e)} → {k : Nat} → {ps : List (Pending T e)} →
    Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps → ∀ p ∈ ps, p.id < k + xs.length
  | [], _, [], _ => by simp
  | x :: xs, k, q :: ps, ⟨⟨_, _, _, _, hq⟩, hs⟩ => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hq]; simp
    · have := writes_lt hs p hp; simp only [List.length_cons]; omega
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

theorem writes_ge {ds : List (String × (ExternalDeclaredV T))} {e : Ty} :
    {xs : List (Requester T × RequestV T e)} → {k : Nat} → {ps : List (Pending T e)} →
    Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps → ∀ p ∈ ps, k ≤ p.id
  | [], _, [], _ => by simp
  | x :: xs, k, q :: ps, ⟨⟨_, _, _, _, hq⟩, hs⟩ => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [hq]; simp
    · have := writes_ge hs p hp; omega
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

theorem writes_nodup {ds : List (String × (ExternalDeclaredV T))} {e : Ty} :
    {xs : List (Requester T × RequestV T e)} → {k : Nat} → {ps : List (Pending T e)} →
    Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps → (ps.map (·.id)).Nodup
  | [], _, [], _ => by simp
  | x :: xs, k, q :: ps, ⟨⟨_, _, _, _, hq⟩, hs⟩ => by
    refine List.nodup_cons.2 ⟨fun hm => ?_, writes_nodup hs⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    have := writes_ge hs p hp
    rw [hq] at e; simp only at e; omega
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim

theorem writes_lt_length {ds : List (String × (ExternalDeclaredV T))} {e : Ty} {xs : List (Requester T × RequestV T e)}
    {k : Nat} {ps : List (Pending T e)} (h : Tazuna.Ir.Forall2 (Writes ds) (xs.zipIdx k) ps) :
    ∀ p ∈ ps, p.id < k + ps.length := by
  have := Tazuna.Ir.forall2_length h
  simp only [List.length_zipIdx] at this
  rw [← this]; exact writes_lt h

def Acc.queued (a : Acc v) (os : List (OwnSend v)) : Acc v := { a with own := a.own ++ os }

abbrev externalRequests {e : Ty} (reqs : List (Requester T × RequestV T e)) : List (Requester T × RequestV T e) := reqs.filter (·.2.isExternal)

abbrev queuedOf {e : Ty} (reqs : List (Requester T × RequestV T e)) : List (OwnRequestV T e) :=
  reqs.filterMap (·.2.own?)

theorem queuedOf_request {e : Ty} : (reqs : List (Requester T × RequestV T e)) →
    (queuedOf reqs).map RequestV.own = (reqs.filter (!·.2.isExternal)).map (·.2)
  | [] => rfl
  | (_, .external _) :: reqs => by simpa [queuedOf, RequestV.own?, RequestV.isExternal] using queuedOf_request reqs
  | (_, .own _) :: reqs => by
    simp only [queuedOf, List.filterMap_cons, RequestV.own?, List.map_cons, List.filter_cons,
      RequestV.isExternal, Bool.not_false, ↓reduceIte]
    exact congrArg _ (queuedOf_request reqs)

theorem length_queuedOf {e : Ty} (reqs : List (Requester T × RequestV T e)) :
    (queuedOf reqs).length = (reqs.filter (!·.2.isExternal)).length := by
  simpa using congrArg List.length (queuedOf_request reqs)

def queuedOk : (reqs : List (Requester T × RequestV T v.event)) → (∀ x ∈ reqs, ReqOk v x.2) → List (OwnSend v)
  | [], _ => []
  | (_, .external _) :: reqs, h => queuedOk reqs fun y hy => h y (List.mem_cons_of_mem _ hy)
  | (snd, .own o) :: reqs, h =>
    ⟨o, h (snd, .own o) List.mem_cons_self⟩ :: queuedOk reqs fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem queuedOk_append : (l1 l2 : List (Requester T × RequestV T v.event)) → (h : ∀ x ∈ l1 ++ l2, ReqOk v x.2) →
    queuedOk (l1 ++ l2) h = queuedOk l1 (fun x hx => h x (List.mem_append_left _ hx)) ++
      queuedOk l2 (fun x hx => h x (List.mem_append_right _ hx))
  | [], _, _ => rfl
  | (_, .external _) :: l1, l2, _ => queuedOk_append l1 l2 _
  | (_, .own _) :: l1, l2, _ => congrArg _ (queuedOk_append l1 l2 _)

theorem queuedOk_val : (reqs : List (Requester T × RequestV T v.event)) → (h : ∀ x ∈ reqs, ReqOk v x.2) →
    (queuedOk reqs h).map (·.1) = queuedOf reqs
  | [], _ => rfl
  | (_, .external _) :: reqs, _ => queuedOk_val reqs _
  | (_, .own _) :: reqs, _ => congrArg _ (queuedOk_val reqs _)

theorem start_requests (a : Acc v) : (reqs : List (Requester T × RequestV T v.event)) → (h : ∀ x ∈ reqs, ReqOk v x.2) →
    (ps : List (Pending T v.event)) →
    (hs : Tazuna.Ir.Forall2 (Writes v.declared) ((externalRequests reqs).zipIdx a.state.nextId) ps) →
    start a reqs h = (a.wrote ps (a.state.nextId + (externalRequests reqs).length) (Nat.le_add_right _ _)
      (writes_lt hs) (writes_ge hs) (writes_nodup hs)).queued (queuedOk reqs h)
  | [], _, [], _ => by
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [start, Acc.wrote, Acc.queued, queuedOk]
  | (snd, .external r) :: reqs, h, p :: ps, ⟨⟨r', o, he, ho, hp⟩, hs⟩ => by
    simp only at he hp
    cases he
    subst hp
    have h1 : start a ((snd, .external r) :: reqs) h =
        start (a.wrote [⟨a.state.nextId, snd, o, r⟩] (a.state.nextId + 1) (Nat.le_succ _) (by simp) (by simp) (by simp))
          reqs fun y hy => h y (List.mem_cons_of_mem _ hy) := by
      obtain rfl := (Option.get_of_eq_some (h _ List.mem_cons_self) ho).symm
      rfl
    rw [h1, start_requests _ reqs _ ps hs]
    have hl : (externalRequests ((snd, RequestV.external r) :: reqs)).length = (externalRequests reqs).length + 1 := by
      simp [externalRequests, RequestV.isExternal]
    have hq : queuedOk ((snd, RequestV.external r) :: reqs) h = queuedOk reqs fun y hy => h y (List.mem_cons_of_mem _ hy) :=
      rfl
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp only [hl, hq, Acc.wrote, Acc.queued, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      Pending.line]
    congr 2
    omega
  | (snd, .own o) :: reqs, h, ps, hs => by
    have h1 : start a ((snd, .own o) :: reqs) h =
        start (a.queued [⟨o, h _ List.mem_cons_self⟩]) reqs fun y hy => h y (List.mem_cons_of_mem _ hy) := rfl
    have hr : externalRequests ((snd, RequestV.own o) :: reqs) = externalRequests reqs := rfl
    have hq : queuedOk ((snd, RequestV.own o) :: reqs) h =
        ⟨o, h _ List.mem_cons_self⟩ :: queuedOk reqs fun y hy => h y (List.mem_cons_of_mem _ hy) := rfl
    rw [hr] at hs
    rw [h1, start_requests (a.queued _) reqs _ ps hs]
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [Acc.wrote, Acc.queued, hr, hq]
  | [], _, _ :: _, h => h.elim
  | (_, .external _) :: _, _, [], h => h.elim

end Step

end Tazuna.Ir
