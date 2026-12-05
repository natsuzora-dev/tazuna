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

def Acc.queued (a : Acc v) (os : List (OwnEffectV v.event)) : Acc v := { a with own := a.own ++ os }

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

theorem start_requests (a : Acc v) : (effs : List (Requester × EffectV v.event)) → (ps : List (Pending v.event)) →
    (hs : Tazuna.Ir.Forall2 (Writes v.declared) ((reqsOf effs).zipIdx a.state.nextId) ps) →
    start a effs = .ok ((a.wrote ps (a.state.nextId + (reqsOf effs).length) (Nat.le_add_right _ _)
      (writes_lt hs) (writes_ge hs) (writes_nodup hs)).queued (queuedOf effs))
  | [], [], _ => by
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [start, pure, Except.pure, Acc.wrote, Acc.queued]
  | (snd, .request r) :: effs, p :: ps, ⟨⟨r', o, he, ho, hp⟩, hs⟩ => by
    simp only at he hp
    cases he
    subst hp
    have h1 : start a ((snd, .request r) :: effs) =
        start (a.wrote [⟨a.state.nextId, snd, o, r⟩] (a.state.nextId + 1) (Nat.le_succ _) (by simp) (by simp) (by simp))
          effs := by
      simp only [start, List.foldlM_cons, ho, bind, Except.bind]; rfl
    rw [h1, start_requests _ effs ps hs]
    have hl : (reqsOf ((snd, EffectV.request r) :: effs)).length = (reqsOf effs).length + 1 := by
      simp [reqsOf, EffectV.isRequest]
    have hq : queuedOf ((snd, EffectV.request r) :: effs) = queuedOf effs := by simp [queuedOf, EffectV.own?]
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp only [hl, hq, Acc.wrote, Acc.queued, List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      Pending.line, Except.ok.injEq]
    congr 2
    omega
  | (snd, .own o) :: effs, ps, hs => by
    have h1 : start a ((snd, .own o) :: effs) = start (a.queued [o]) effs := rfl
    have hr : reqsOf ((snd, EffectV.own o) :: effs) = reqsOf effs := rfl
    have hq : queuedOf ((snd, EffectV.own o) :: effs) = o :: queuedOf effs := rfl
    rw [hr] at hs
    rw [h1, start_requests (a.queued _) effs ps hs]
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, _, _, _⟩ := a
    simp [Acc.wrote, Acc.queued, hr, hq]
  | [], _ :: _, h => h.elim
  | (_, .request _) :: _, [], h => h.elim

end Step

end Tazuna.Ir
