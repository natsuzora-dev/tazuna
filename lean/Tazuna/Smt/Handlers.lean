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
    Except EncodeGap (CommandEnv L v x × Term .bool) := do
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
  after : Memo (deadline.after.define L (by simp [he]) rfl)
  then_ : Memo (deadline.then_.define L (by simp [he]) rfl)
  at_ : Memo (deadline.at_.define L (by simp [hd, he]) rfl)

def DeadlineCode.of (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true)
    (deadline : DeadlineV T Nat d e) : DeadlineCode L hd he deadline :=
  ⟨.of _, .of _, .of _⟩

/-- A deadline has one kept code: what a question states with `DeadlineCode.of` holds of any. -/
theorem DeadlineCode.eq_of {L : Layout} {d e : Ty} {hd : d.termCoded = true} {he : e.termCoded = true}
    {deadline : DeadlineV T Nat d e} (dc : DeadlineCode L hd he deadline) : dc = .of L hd he deadline := by
  obtain ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩⟩ := dc
  subst ha hb hc
  rfl

/-- The service's handlers outside its machines, each encoded once from its closure, or the gap its body has: a
question reads their codes here, so a service's question set encodes each handler once. -/
structure HandlerCodes (L : Layout) (v : ServiceV T) (tys : TermTys v) where
  service : Memo (ServiceCode.of L v tys.data tys.event)
  commands : PerItem (fun x => Σ' h : x.payload.termCoded = true, Memo (CommandEnv.of L v x h)) v.commands
  queries : PerItem (fun q => Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, Memo (QueryEnv.of L q h)) v.queries
  ownCommands : PerItem (fun x => Σ' h : x.payload.termCoded = true, Memo (CommandCode.of L x h)) v.ownCommands
  ownQueries : PerItem (fun q => Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, Memo (QueryCode.of L q h))
    v.ownQueries
  wraps : PerItem (fun s => Σ' h : s.event.termCoded = true, Memo (s.wrap.define L (by simp [h]) tys.event)) v.subscriptions
  reactions : PerItem (ReactionDef L tys.event) v.reactions
  deadlines : PerItem (DeadlineCode L tys.data tys.event) v.deadlines

def HandlerCodes.of (L : Layout) (v : ServiceV T) (tys : TermTys v) : HandlerCodes L v tys :=
  ⟨.of _, .ofMem fun x h => ⟨tys.commands x h, .of _⟩, .ofMem fun q h => ⟨tys.queries q h, .of _⟩,
    .ofMem fun x h => ⟨tys.ownCommands x h, .of _⟩, .ofMem fun q h => ⟨tys.ownQueries q h, .of _⟩,
    .ofMem fun s h => ⟨tys.subscriptions s h, .of _⟩, .ofFn (fun _ => .of _) _, .ofFn (DeadlineCode.of L tys.data tys.event) _⟩

/-- The gap of each handler whose body has no terms, in the order the service lists them: check's lines, whether or
not a question calls the handler. -/
def HandlerCodes.failures {L : Layout} {v : ServiceV T} {tys : TermTys v} (hc : HandlerCodes L v tys) : List EncodeGap :=
  gapOf hc.service.1 ++ hc.commands.toSigma.flatMap (gapOf ·.2.2.1) ++ hc.queries.toSigma.flatMap (gapOf ·.2.2.1) ++
    hc.ownCommands.toSigma.flatMap (gapOf ·.2.2.1) ++ hc.ownQueries.toSigma.flatMap (gapOf ·.2.2.1) ++
    hc.wraps.toSigma.flatMap (gapOf ·.2.2.1) ++ hc.reactions.toSigma.flatMap (gapOf ·.2.1) ++
    hc.deadlines.toSigma.flatMap fun d => gapOf d.2.after.1 ++ gapOf d.2.then_.1 ++ gapOf d.2.at_.1

end Tazuna.Smt
