import Tazuna.Smt.Machines
import Tazuna.Smt.Command
import Tazuna.Smt.Query
import Tazuna.Smt.ServiceCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure CommandEnv (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) where
  code : CommandCode L x
  callers : List (Term (L.sort v.caller))

def CommandEnv.of (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) (hp : x.payload.termCoded = true) :
    Except EncodeGaps (CommandEnv L v x × Term .bool) := do
  let (cc, cx) ← CommandCode.of L x hp
  let ks ← need (.unencodable (.slots v.caller)) (callerTerms (T := T) L x.caller_isStructureFree x.callers)
  pure (⟨cc, ks⟩, cx)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem CommandEnv.of_ok {x : CommandV T v.data v.event v.caller} {hp : x.payload.termCoded = true} {cc : CommandCode L x} {ks : List (Term (L.sort v.caller))} {c : Term .bool}
    (h : CommandEnv.of L v x hp = .ok (⟨cc, ks⟩, c)) :
    CommandCode.of L x hp = .ok (cc, c) ∧ callerTerms (T := T) L x.caller_isStructureFree x.callers = some ks := by
  obtain ⟨⟨cc', cx⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks', h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, need_ok.1 h2⟩

theorem commandEnv_exact {M : SolverModel} {x : CommandV T v.data v.event v.caller} {hp : x.payload.termCoded = true}
    {ce : CommandEnv L v x} {c : Term .bool} (h : CommandEnv.of L v x hp = .ok (ce, c)) :
    Holds M c ↔ RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures := by
  obtain ⟨cc, ks⟩ := ce
  exact commandCode_exact (CommandEnv.of_ok h).1

end


structure TermTys (v : ServiceV T) : Prop where
  data : v.data.termCoded = true
  event : v.event.termCoded = true
  caller : v.caller.termCoded = true
  keys : ∀ m ∈ v.machines, m.key.termCoded = true
  commands : ∀ x ∈ v.commands, x.payload.termCoded = true
  queries : ∀ q ∈ v.queries, q.payload.termCoded = true ∧ q.result.termCoded = true
  ownCommands : ∀ x ∈ v.ownCommands, x.payload.termCoded = true
  ownQueries : ∀ q ∈ v.ownQueries, q.payload.termCoded = true ∧ q.result.termCoded = true
  subscriptions : ∀ s ∈ v.subscriptions, s.event.termCoded = true
  shapes : ∀ sh ∈ shapes v, sh.payload.termCoded = true ∧ sh.result.termCoded = true

/-- A deadline's functions, each defined once. -/
structure DeadlineCode (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true)
    (deadline : DeadlineV T Nat d e) where
  after : Defined (deadline.after.define L (by simp [he]) rfl)
  then_ : Defined (deadline.then_.define L (by simp [he]) rfl)
  at_ : Defined (deadline.at_.define L (by simp [hd, he]) rfl)

def DeadlineCode.of (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true)
    (deadline : DeadlineV T Nat d e) : Except (List EncodeGaps) (DeadlineCode L hd he deadline) :=
  (fun ((a, t), x) => ⟨a, t, x⟩) <$> both (both (Defined.of (deadline.after.define L (by simp [he]) rfl))
    (Defined.of (deadline.then_.define L (by simp [he]) rfl))) (Defined.of (deadline.at_.define L (by simp [hd, he]) rfl))

/-- A deadline's functions have one definition each, so its codes are one. -/
theorem DeadlineCode.eq {L : Layout} {d e : Ty} {hd : d.termCoded = true} {he : e.termCoded = true}
    {deadline : DeadlineV T Nat d e} (a b : DeadlineCode L hd he deadline) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  rw [Defined.eq a1 b1, Defined.eq a2 b2, Defined.eq a3 b3]

/-- The service's handlers outside its machines, each defined once from its closure: a question reads their codes here,
so a service's question set encodes each handler once. -/
structure HandlerCodes (L : Layout) (v : ServiceV T) (tys : TermTys v) where
  service : Defined (ServiceCode.of L v tys.data tys.event)
  commands : PerItem (fun x => Σ' h : x.payload.termCoded = true, Defined (CommandEnv.of L v x h)) v.commands
  queries : PerItem (fun q => Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, Defined (QueryEnv.of L q h))
    v.queries
  ownCommands : PerItem (fun x => Σ' h : x.payload.termCoded = true, Defined (CommandCode.of L x h)) v.ownCommands
  ownQueries : PerItem (fun q => Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, Defined (QueryCode.of L q h))
    v.ownQueries
  wraps : PerItem (fun s => Σ' h : s.event.termCoded = true, Defined (s.wrap.define L (by simp [h]) tys.event)) v.subscriptions
  reactions : PerItem (ReactionDef L tys.event) v.reactions
  deadlines : PerItem (DeadlineCode L tys.data tys.event) v.deadlines

/-- Each handler defined, or the gap of each one whose body has no terms, in the order the service lists them: check's
lines, whether or not a question calls the handler. -/
def HandlerCodes.of (L : Layout) (v : ServiceV T) (tys : TermTys v) : Except (List EncodeGaps) (HandlerCodes L v tys) :=
  (fun (((((((s, cs), qs), ocs), oqs), ws), rs), ds) => ⟨s, cs, qs, ocs, oqs, ws, rs, ds⟩) <$>
    both (both (both (both (both (both (both (Defined.of (ServiceCode.of L v tys.data tys.event))
      (PerItem.ofMemAll fun x h => (⟨tys.commands x h, ·⟩) <$> Defined.of (CommandEnv.of L v x (tys.commands x h))))
      (PerItem.ofMemAll fun q h => (⟨tys.queries q h, ·⟩) <$> Defined.of (QueryEnv.of L q (tys.queries q h))))
      (PerItem.ofMemAll fun x h => (⟨tys.ownCommands x h, ·⟩) <$> Defined.of (CommandCode.of L x (tys.ownCommands x h))))
      (PerItem.ofMemAll fun q h => (⟨tys.ownQueries q h, ·⟩) <$> Defined.of (QueryCode.of L q (tys.ownQueries q h))))
      (PerItem.ofMemAll fun s h => (⟨tys.subscriptions s h, ·⟩) <$>
        Defined.of (s.wrap.define L (by simp [tys.subscriptions s h]) tys.event)))
      (PerItem.ofMemAll fun x _ => Defined.of _))
      (PerItem.ofMemAll fun deadline _ => DeadlineCode.of L tys.data tys.event deadline)

end Tazuna.Smt
