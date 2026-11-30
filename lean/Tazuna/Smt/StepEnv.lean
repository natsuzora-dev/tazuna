import Tazuna.Smt.PendingWrite

/-! What every step encoding of a service reads from the layout, looked up once: the effect datatype of its event
type, the pending entry of its pending shapes, the option of an effect, the pending table, the effect value free
slots hold, and the entry free pending slots hold, each with the lookup that found it. The layout holds all six for
every service, with an effect datatype of no variant for a service without
effects (`Layout.datatype?`). A service's environment adds each machine's (`ServiceEnv`). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The layout's indices of the effect datatype, the pending entry at `shs`, the effect option, the pending table
at `shs` with its slot count and its slots' datatype, the effect free slots hold, and the pending entry free pending
slots hold. -/
structure StepEnv (L : Layout) {e : Ty} (shs : List (PendingShape e)) where
  dE : Nat
  nE : Nat
  hE : L.find? (.dsl .effect [e]) = some (dE, nE)
  dP : Nat
  nP : Nat
  hPE : L.find? (pendingEntry shs) = some (dP, nP)
  dopt : Nat
  nopt : Nat
  hopt : L.find? (Ty.option (.dsl .effect [e])) = some (dopt, nopt)
  dT : Nat
  nT : Nat
  dtT : Nat
  hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs] = .ok (dT, nT, dtT)
  dflt : Term
  hdflt : effectDefault L e = some dflt
  pdflt : Term
  hpdflt : defaultT L (pendingEntry shs) = some pdflt

/-- The step environment of the layout at the pending shapes `shs`. -/
def StepEnv.of (L : Layout) {e : Ty} (shs : List (PendingShape e)) : Except Refusal (StepEnv L shs) :=
  match hE : L.find? (.dsl .effect [e]), hPE : L.find? (pendingEntry shs), hopt : L.find? (Ty.option (.dsl .effect [e])),
    hT : collD L (pendingTable shs) [.dsl .fresh [], pendingEntry shs], hdflt : effectDefault L e,
    hpdflt : defaultT L (pendingEntry shs) with
  | some (dE, nE), some (dP, nP), some (dopt, nopt), .ok (dT, nT, dtT), some dflt, some pdflt =>
    .ok ⟨dE, nE, hE, dP, nP, hPE, dopt, nopt, hopt, dT, nT, dtT, hT, dflt, hdflt, pdflt, hpdflt⟩
  | none, _, _, _, _, _ => .error (lacks (.dsl .effect [e]))
  | _, none, _, _, _, _ => .error (lacks (pendingEntry shs))
  | _, _, none, _, _, _ => .error (lacks (Ty.option (.dsl .effect [e])))
  | _, _, _, .error r, _, _ => .error r
  | _, _, _, _, none, _ => .error (lacks (.dsl .effect [e]))
  | _, _, _, _, _, none => .error (lacks (pendingEntry shs))

/-- Each machine's environment in the layout, machines in order. -/
def machineEnvs (L : Layout) {r e : Ty} : (ms : List (MachineV r e)) → Except Refusal (PerMachine (MachineEnv L) ms)
  | [] => pure .nil
  | m :: ms => do pure (.cons (← MachineEnv.of L m) (← machineEnvs L ms))

/-- What every step encoding of the service `v` reads from the layout: the step environment at the pending shapes
`shs` and each machine's environment. -/
structure ServiceEnv (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) extends StepEnv L shs where
  machines : PerMachine (MachineEnv L) v.machines

/-- The service's environment in the layout at the pending shapes `shs`. -/
def ServiceEnv.of (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) :
    Except Refusal (ServiceEnv L v shs) := do
  pure { toStepEnv := ← StepEnv.of L shs, machines := ← machineEnvs L v.machines }

end Tazuna.Smt
