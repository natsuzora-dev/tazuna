import Tazuna.Semantics.PendingInv

namespace Tazuna.Ir

variable {v : ServiceV}

namespace Step

theorem map_bind_comm {ε α β : Type} (x : Except ε α) (f : α → α) (g g' : α → Except ε β) (h : β → β)
    (hg : ∀ a, g (f a) = (g' a).map h) : (x.map f >>= g) = (x >>= g').map h := by
  cases x <;> simp [Except.map, bind, Except.bind, hg]

def Ran.map {j : Ty} (f : Acc v → Acc v) : Ran v j → Ran v j
  | .rejected a k => .rejected (f a) k
  | .accepted a => .accepted (f a)

def Acc.ownFront (xs : List (OwnSend v)) (a : Acc v) : Acc v := { a with own := xs ++ a.own }

theorem start_own (xs : List (OwnSend v)) :
    (reqs : List (Requester × RequestV v.event)) → (h : ∀ x ∈ reqs, ReqOk v x.2) → (a : Acc v) →
    start (a.ownFront xs) reqs h = (start a reqs h).ownFront xs
  | [], _, _ => rfl
  | (_, .external _) :: reqs, _, a => start_own xs reqs _ (a.request _ _ _)
  | (_, .own o) :: reqs, _, a => by
    simp only [start]
    rw [← start_own xs reqs _ _]
    simp [Acc.ownFront]

theorem applyEvents_own [Runnable v] (xs : List (OwnSend v)) :
    (events : List v.event.den0) → (a : Acc v) → applyEvents (a.ownFront xs) events = (applyEvents a events).ownFront xs
  | [], _ => rfl
  | ev :: events, a => by
    rw [applyEvents_cons, applyEvents_cons, ← applyEvents_own xs events, ← start_own]
    rfl

theorem execCommand_own [Runnable v] (xs : List (OwnSend v)) (a : Acc v)
    (x : CommandV v.records v.event v.caller) (caller : (Ty.origin v.caller).den0) (payload : x.payload.den0) :
    execCommand (a.ownFront xs) x caller payload = (execCommand a x caller payload).map (Ran.map (Acc.ownFront xs)) := by
  unfold execCommand
  rw [show ctx (a.ownFront xs).state (a.ownFront xs).state.records caller payload =
    ctx a.state a.state.records caller payload from rfl]
  simp only
  split
  · rw [show ({ a.ownFront xs with state := { (a.ownFront xs).state with fresh := (a.ownFront xs).state.fresh + 1 } }
        : Acc v) = Acc.ownFront xs { a with state := { a.state with fresh := a.state.fresh + 1 } } from rfl]
    erw [applyEvents_own xs]
    dsimp only [Acc.ownFront]
    split <;> rfl
  · rfl

theorem runCommand_own [Runnable v] (xs : List (OwnSend v)) (a : Acc v)
    (x : CommandV v.records v.event v.caller) (payload : x.payload.den0)
    (onResponse : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) :
    runCommand (a.ownFront xs) x payload onResponse =
      (runCommand a x payload onResponse).map (Acc.ownFront xs) := by
  unfold runCommand
  split
  · rfl
  rw [execCommand_own]
  refine map_bind_comm _ _ _ _ _ fun r => ?_
  cases r with
  | accepted a1 => exact congrArg Except.ok (applyEvents_own xs _ a1)
  | rejected a1 j => exact congrArg Except.ok (applyEvents_own xs _ a1)

theorem runQuery_own [Runnable v] (xs : List (OwnSend v)) (a : Acc v) (x : QueryV v.records v.caller)
    (payload : x.payload.den0) (onResponse : Fun (Ty.fn [x.result] (.list v.event))) :
    runQuery (a.ownFront xs) x payload onResponse = (runQuery a x payload onResponse).map (Acc.ownFront xs) := by
  unfold runQuery
  split
  · rfl
  · exact congrArg Except.ok (applyEvents_own xs _ { a with state := { a.state with fresh := a.state.fresh + 1 } })

theorem runOwn_own [Runnable v] (xs : List (OwnSend v)) (a : Acc v) (req : OwnSend v) :
    runOwn (a.ownFront xs) req = (runOwn a req).map (Acc.ownFront xs) := by
  obtain ⟨req, he⟩ := req
  cases req with
  | command name c i j value onResponse =>
    dsimp only [runOwn]
    generalize (ownCommand (v := v) name i j).get he.2.1 = y
    obtain ⟨x, -, hi, hj⟩ := y
    exact runCommand_own xs a x _ _
  | query name c i o value onResponse =>
    dsimp only [runOwn]
    generalize (ownQuery (v := v) name i o).get he.2.1 = y
    obtain ⟨x, -, hi, ho⟩ := y
    exact runQuery_own xs a x _ _

variable (T : List TypeDecl)

def settleFrom [Runnable v] : Nat → Nat → Acc v → Except Fault (Acc v)
  | fuel, k, a => match a.own[k]?, fuel with
    | none, _ => .ok a
    | some _, 0 => .error .cascadeLimit
    | some req, f + 1 => do settleFrom f (k + 1) (← runOwn a req)

theorem settle_from [Runnable v] : (fuel k : Nat) → (a : Acc v) →
    settle fuel { a with own := a.own.drop k } = (settleFrom fuel k a).map fun a => { a with own := [] }
  | fuel, k, a => by
    rw [settle.eq_def]
    unfold settleFrom
    cases hk : a.own[k]? with
    | none =>
      have : a.own.drop k = [] := List.drop_eq_nil_of_le (by simpa using hk)
      simp [this, Except.map]
    | some req =>
      have hlt : k < a.own.length := (List.getElem?_eq_some_iff.1 hk).1
      have hd : a.own.drop k = req :: a.own.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt, (List.getElem?_eq_some_iff.1 hk).2]
      simp only [hd]
      cases fuel with
      | zero => rfl
      | succ f =>
        simp only
        have h1 : ({ { a with own := req :: a.own.drop (k + 1) } with own := a.own.drop (k + 1) } : Acc v) =
            Acc.ownFront (a.own.drop (k + 1)) { a with own := [] } := by simp [Acc.ownFront]
        have h2 : a = Acc.ownFront a.own { a with own := [] } := by simp [Acc.ownFront]
        rw [h1, runOwn_own]
        conv => rhs; rw [h2, runOwn_own]
        cases runOwn { a with own := [] } req with
        | error e => rfl
        | ok c =>
          simp only [Except.map, bind, Except.bind]
          have ih := settle_from f (k + 1) (Acc.ownFront a.own c)
          rw [show (Acc.ownFront a.own c).own.drop (k + 1) = a.own.drop (k + 1) ++ c.own by
            simp [Acc.ownFront, List.drop_append_of_le_length (Nat.succ_le_of_lt hlt)]] at ih
          exact ih

theorem settle_eq_from [Runnable v] (fuel : Nat) (a : Acc v) :
    settle fuel a = (settleFrom fuel 0 a).map fun a => { a with own := [] } := by
  simpa using settle_from fuel 0 a

end Step

end Tazuna.Ir
