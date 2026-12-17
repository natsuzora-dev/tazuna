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

def CommandEnv.of (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) :
    Except EncodeGap (CommandEnv L v x × Term .bool) := do
  let (cc, cx) ← CommandCode.of L x
  let ks ← need (.unencodable (.slots v.caller)) (callerTerms (T := T) L x.caller_isStructureFree x.callers)
  pure (⟨cc, ks⟩, cx)

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem CommandEnv.of_ok {x : CommandV T v.data v.event v.caller} {cc : CommandCode L x} {ks : List (Term (L.sort v.caller))} {c : Term .bool}
    (h : CommandEnv.of L v x = .ok (⟨cc, ks⟩, c)) :
    CommandCode.of L x = .ok (cc, c) ∧ callerTerms (T := T) L x.caller_isStructureFree x.callers = some ks := by
  obtain ⟨⟨cc', cx⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks', h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, need_ok.1 h2⟩

theorem commandEnv_exact {M : SolverModel} {x : CommandV T v.data v.event v.caller} {ce : CommandEnv L v x} {c : Term .bool}
    (h : CommandEnv.of L v x = .ok (ce, c)) :
    Holds M c ↔ RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures := by
  obtain ⟨cc, ks⟩ := ce
  exact commandCode_exact (CommandEnv.of_ok h).1

end


/-- A deadline's functions, each encoded once. -/
structure DeadlineCode (L : Layout) {d e : Ty} (deadline : DeadlineV T Nat d e) where
  after : Memo (deadline.after.code L)
  then_ : Memo (deadline.then_.code L)
  at_ : Memo (deadline.at_.code L)

def DeadlineCode.of (L : Layout) {d e : Ty} (deadline : DeadlineV T Nat d e) : DeadlineCode L deadline :=
  ⟨.of _, .of _, .of _⟩

/-- A deadline has one kept code: what a question states with `DeadlineCode.of` holds of any. -/
theorem DeadlineCode.eq_of {L : Layout} {d e : Ty} {deadline : DeadlineV T Nat d e} (dc : DeadlineCode L deadline) :
    dc = .of L deadline := by
  obtain ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩⟩ := dc
  subst ha hb hc
  rfl

/-- The service's handlers outside its machines, each encoded once from its closure, or the gap its body has: a
question reads their codes here, so a service's question set encodes each handler once. -/
structure HandlerCodes (L : Layout) (v : ServiceV T) where
  service : Memo (ServiceCode.of L v)
  commands : PerItem (fun x => Memo (CommandEnv.of L v x)) v.commands
  queries : PerItem (fun q => Memo (QueryEnv.of L q)) v.queries
  ownCommands : PerItem (fun x => Memo (CommandCode.of L x)) v.ownCommands
  ownQueries : PerItem (fun q => Memo (QueryCode.of L q)) v.ownQueries
  wraps : PerItem (fun s : SubscriptionV T String v.event => Memo (s.wrap.code L)) v.subscriptions
  reactions : PerItem (fun x : ReactionV T v.data v.event => Memo (x.react.code L)) v.reactions
  deadlines : PerItem (DeadlineCode L) v.deadlines

def HandlerCodes.of (L : Layout) (v : ServiceV T) : HandlerCodes L v :=
  ⟨.of _, .ofFn (fun _ => .of _) _, .ofFn (fun _ => .of _) _, .ofFn (fun _ => .of _) _, .ofFn (fun _ => .of _) _,
    .ofFn (fun _ => .of _) _, .ofFn (fun _ => .of _) _, .ofFn (DeadlineCode.of L) _⟩

/-- The gap of each handler whose body has no terms, in the order the service lists them: check's lines, whether or
not a question calls the handler. -/
def HandlerCodes.failures {L : Layout} {v : ServiceV T} (hc : HandlerCodes L v) : List EncodeGap :=
  gapOf hc.service.1 ++ hc.commands.toSigma.flatMap (gapOf ·.2.1) ++ hc.queries.toSigma.flatMap (gapOf ·.2.1) ++
    hc.ownCommands.toSigma.flatMap (gapOf ·.2.1) ++ hc.ownQueries.toSigma.flatMap (gapOf ·.2.1) ++
    hc.wraps.toSigma.flatMap (gapOf ·.2.1) ++ hc.reactions.toSigma.flatMap (gapOf ·.2.1) ++
    hc.deadlines.toSigma.flatMap fun d => gapOf d.2.after.1 ++ gapOf d.2.then_.1 ++ gapOf d.2.at_.1

end Tazuna.Smt
