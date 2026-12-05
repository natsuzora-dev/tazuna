import Tazuna.Smt.PendingEntry

/-! What every step encoding of a service reads from the layout, looked up once: the effect datatype of its event
type, the pending entry of its pending shapes, the pending table, the effect value free slots hold, and the entry free
pending slots hold, the rules' list and the `Option(Int)` of deadlines, each with the lookup that found it. The layout holds all of them for
every service, with an effect datatype of no variant for a service without
effects (`Layout.datatype?`). A service's environment adds each machine's (`ServiceEnv`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The layout's indices of the effect datatype, the pending entry at `shs`, the pending table at `shs` with its slot
count and its slots' datatype, the effect free slots hold, the pending entry free pending
slots hold, the rules' list, and the `Option(Int)` of deadlines. -/
structure StepEnv (L : Layout) {e : Ty} (shs : List (PendingShape e)) where
  dE : Nat
  nE : Nat
  hE : L.find? (.dsl .effect [e]) = some (dE, nE)
  dP : Nat
  nP : Nat
  hPE : L.find? (pendingEntry shs) = some (dP, nP)
  dT : Nat
  nT : Nat
  dtT : Nat
  hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs] = .ok (dT, nT, dtT)
  dflt : Term (L.sort (.dsl .effect [e]))
  hdflt : effectDefault L e = some dflt
  pdflt : Term (L.sort (pendingEntry shs))
  hpdflt : defaultT L (pendingEntry shs) = some pdflt
  rules : RulesLayout L
  optMs : Found L (Ty.option (.point .ms))

/-- The step environment of the layout at the pending shapes `shs`. -/
def StepEnv.of (L : Layout) {e : Ty} (shs : List (PendingShape e)) : Except EncodeGap (StepEnv L shs) :=
  match hE : L.find? (.dsl .effect [e]), hPE : L.find? (pendingEntry shs),
    hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs], hdflt : effectDefault L e,
    hpdflt : defaultT L (pendingEntry shs) with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT), some dflt, some pdflt => do
    pure ⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt, hdflt, pdflt, hpdflt, ← RulesLayout.of L, ← Found.of L (Ty.option (.point .ms))⟩
  | none, _, _, _, _ => .error (lacks (.dsl .effect [e]))
  | _, none, _, _, _ => .error (lacks (pendingEntry shs))
  | _, _, .error r, _, _ => .error r
  | _, _, _, none, _ => .error (lacks (.dsl .effect [e]))
  | _, _, _, _, none => .error (lacks (pendingEntry shs))

/-- Each machine's environment in the layout, machines in order. -/
def machineEnvs (L : Layout) {r e : Ty} : (ms : List (MachineV r e)) → (∀ m ∈ ms, m.key.termCoded = true) →
    Except EncodeGap (PerMachine (MachineEnv L) ms)
  | [], _ => pure .nil
  | m :: ms, hk => do
    pure (.cons (← MachineEnv.of L m (hk m (by simp))) (← machineEnvs L ms fun m' h => hk m' (by simp [h])))

/-- The types whose values a step of the service codes by terms: its state's, and those that cross the wire. Check's
stateType and wireType rules give them (`Checked.termTys`), so no step's code of such a value is a function. -/
structure TermTys (v : ServiceV) : Prop where
  records : v.records.termCoded = true
  event : v.event.termCoded = true
  caller : v.caller.termCoded = true
  keys : ∀ m ∈ v.machines, m.key.termCoded = true
  commands : ∀ x ∈ v.commands, x.input.termCoded = true
  queries : ∀ q ∈ v.queries, q.input.termCoded = true ∧ q.output.termCoded = true
  subscriptions : ∀ s ∈ v.subscriptions, s.event.termCoded = true
  shapes : ∀ sh ∈ shapes v, sh.input.termCoded = true ∧ sh.output.termCoded = true

/-- What every step encoding of the service `v` reads from the layout: the step environment at the pending shapes
`shs`, the types it codes by terms, each machine's environment, the origin type, the events' list, each command's
context and result types, each query's context type, the types each own kind's internal step builds values of
(`OwnKey.stepTys`), and each pending shape's tuples of captured values for `on_answer` and `ensures`. -/
structure ServiceEnv (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) extends StepEnv L shs where
  tys : TermTys v
  machines : PerMachine (MachineEnv L) v.machines
  origin : Found L (Ty.origin v.caller)
  events : FoundColl L (.list v.event) [v.event]
  commandContexts : ∀ x ∈ v.commands, Found L (Ty.commandContext v.records v.caller x.input)
  commandResults : ∀ x ∈ v.commands, Found L (Ty.result (.list v.event) x.rejection)
  queryContexts : ∀ q ∈ v.queries, Found L (Ty.queryContext v.records v.caller q.input)
  ownTys : ∀ t ∈ (L.ownsOf v.event).flatMap OwnKey.stepTys, Found L t
  answerΓs : ∀ sh ∈ shs, Found L (.tuple sh.answerΓ)
  ensuresΓs : ∀ sh ∈ shs, Found L (.tuple sh.ensuresΓ)

/-- The service's environment in the layout at the pending shapes `shs`. -/
def ServiceEnv.of (L : Layout) (v : ServiceV) (tys : TermTys v) (shs : List (PendingShape v.event)) :
    Except EncodeGap (ServiceEnv L v shs) := do
  let s ← StepEnv.of L shs
  let ms ← machineEnvs L v.machines tys.keys
  let o ← Found.of L (Ty.origin v.caller)
  let es ← FoundColl.of L (.list v.event) [v.event]
  let cs ← Found.all L (fun x => Ty.commandContext v.records v.caller x.input) v.commands
  let rs ← Found.all L (fun x => Ty.result (.list v.event) x.rejection) v.commands
  let qs ← Found.all L (fun q => Ty.queryContext v.records v.caller q.input) v.queries
  let os ← Found.all L id ((L.ownsOf v.event).flatMap OwnKey.stepTys)
  let as ← Found.all L (fun sh => .tuple sh.answerΓ) shs
  let ns ← Found.all L (fun sh => .tuple sh.ensuresΓ) shs
  pure ⟨s, tys, ms, o, es, cs, rs, qs, os, as, ns⟩

/-- The lookup of a type the own kind `key` of the service builds values of. -/
def ServiceEnv.own {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (senv : ServiceEnv L v shs)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ key.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨key, hk, ht⟩)

end Tazuna.Smt
