import Tazuna.Smt.PendingEntry

namespace Tazuna.Smt

open Tazuna.Ir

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
  optMs : Found L (Ty.option (.point .ms))

def StepEnv.of (L : Layout) {e : Ty} (shs : List (PendingShape e)) : Except EncodeGap (StepEnv L shs) :=
  match hE : L.find? (.dsl .effect [e]), hPE : L.find? (pendingEntry shs),
    hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs], hdflt : effectDefault L e,
    hpdflt : defaultT L (pendingEntry shs) with
  | some (dE, nE), some (dP, nP), .ok (dT, nT, dtT), some dflt, some pdflt => do
    pure ⟨dE, nE, hE, dP, nP, hPE, dT, nT, dtT, hT, dflt, hdflt, pdflt, hpdflt, ← Found.of L (Ty.option (.point .ms))⟩
  | none, _, _, _, _ => .error (lacks (.dsl .effect [e]))
  | _, none, _, _, _ => .error (lacks (pendingEntry shs))
  | _, _, .error r, _, _ => .error r
  | _, _, _, none, _ => .error (lacks (.dsl .effect [e]))
  | _, _, _, _, none => .error (lacks (pendingEntry shs))

def machineEnvs (L : Layout) {r e : Ty} : (ms : List (MachineV r e)) → (∀ m ∈ ms, m.key.termCoded = true) →
    Except EncodeGap (PerMachine (MachineEnv L) ms)
  | [], _ => pure .nil
  | m :: ms, hk => do
    pure (.cons (← MachineEnv.of L m (hk m (by simp))) (← machineEnvs L ms fun m' h => hk m' (by simp [h])))

structure TermTys (v : ServiceV) : Prop where
  records : v.records.termCoded = true
  event : v.event.termCoded = true
  caller : v.caller.termCoded = true
  keys : ∀ m ∈ v.machines, m.key.termCoded = true
  commands : ∀ x ∈ v.commands, x.input.termCoded = true
  queries : ∀ q ∈ v.queries, q.input.termCoded = true ∧ q.output.termCoded = true
  subscriptions : ∀ s ∈ v.subscriptions, s.event.termCoded = true
  shapes : ∀ sh ∈ shapes v, sh.input.termCoded = true ∧ sh.output.termCoded = true

structure ServiceEnv (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) extends StepEnv L shs where
  tys : TermTys v
  machines : PerMachine (MachineEnv L) v.machines
  origin : Found L (Ty.origin v.caller)
  events : FoundColl L (.list v.event) [v.event]
  commandContexts : ∀ x ∈ v.commands, Found L (Ty.commandContext v.records v.caller x.input)
  afters : ∀ x ∈ v.commands, Found L (Ty.after v.records v.caller x.input)
  commandResults : ∀ x ∈ v.commands, Found L (Ty.result (.list v.event) x.rejection)
  queryContexts : ∀ q ∈ v.queries, Found L (Ty.queryContext v.records v.caller q.input)
  ownTys : ∀ t ∈ (L.ownsOf v.event).flatMap OwnKey.stepTys, Found L t
  answerΓs : ∀ sh ∈ shs, Found L (.tuple sh.answerΓ)
  ensuresΓs : ∀ sh ∈ shs, Found L (.tuple sh.ensuresΓ)
  datatypes : List Datatype
  hdatatypes : L.datatypes? = some datatypes
  owners : Owners L v.event v.declared

def ServiceEnv.of (L : Layout) (v : ServiceV) (tys : TermTys v) (shs : List (PendingShape v.event)) :
    Except EncodeGap (ServiceEnv L v shs) := do
  let s ← StepEnv.of L shs
  let ms ← machineEnvs L v.machines tys.keys
  let o ← Found.of L (Ty.origin v.caller)
  let es ← FoundColl.of L (.list v.event) [v.event]
  let cs ← Found.all L (fun x => Ty.commandContext v.records v.caller x.input) v.commands
  let afs ← Found.all L (fun x => Ty.after v.records v.caller x.input) v.commands
  let rs ← Found.all L (fun x => Ty.result (.list v.event) x.rejection) v.commands
  let qs ← Found.all L (fun q => Ty.queryContext v.records v.caller q.input) v.queries
  let os ← Found.all L id ((L.ownsOf v.event).flatMap OwnKey.stepTys)
  let as ← Found.all L (fun sh => .tuple sh.answerΓ) shs
  let ns ← Found.all L (fun sh => .tuple sh.ensuresΓ) shs
  match hd : L.datatypes? with
  | some dts => pure ⟨s, tys, ms, o, es, cs, afs, rs, qs, os, as, ns, dts, hd, ← Owners.of L v.event v.declared⟩
  | none => .error (.layout (.type v.records))

def ServiceEnv.own {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (senv : ServiceEnv L v shs)
    {key : OwnKey} (hk : key ∈ L.ownsOf v.event) {t : Ty} (ht : t ∈ key.stepTys) : Found L t :=
  senv.ownTys t (List.mem_flatMap.2 ⟨key, hk, ht⟩)

end Tazuna.Smt
