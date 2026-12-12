import Tazuna.Semantics.Structure

namespace Tazuna.Ir

inductive PerMachine {d e : Ty} (β : MachineV d e → Type) : List (MachineV d e) → Type where
  | nil : PerMachine β []
  | cons {m : MachineV d e} {ms : List (MachineV d e)} (x : β m) (xs : PerMachine β ms) : PerMachine β (m :: ms)

namespace PerMachine
variable {d e : Ty}

def ofFn {β : MachineV d e → Type} (f : (m : MachineV d e) → β m) : (ms : List (MachineV d e)) → PerMachine β ms
  | [] => .nil
  | _ :: ms => .cons (f _) (ofFn f ms)

def toSigma {β : MachineV d e → Type} : {ms : List (MachineV d e)} → PerMachine β ms → List ((m : MachineV d e) × β m)
  | _, .nil => []
  | _, .cons x xs => ⟨_, x⟩ :: xs.toSigma

@[simp] theorem toSigma_nil {β : MachineV d e → Type} : (PerMachine.nil : PerMachine β []).toSigma = [] := rfl

@[simp] theorem toSigma_cons {β : MachineV d e → Type} {m : MachineV d e} {ms : List (MachineV d e)} (x : β m)
    (xs : PerMachine β ms) : (PerMachine.cons x xs).toSigma = ⟨m, x⟩ :: xs.toSigma := rfl

@[simp] theorem toSigma_fst {β : MachineV d e → Type} : {ms : List (MachineV d e)} → (xs : PerMachine β ms) →
    xs.toSigma.map (·.1) = ms
  | _, .nil => rfl
  | _, .cons _ xs => by simp [toSigma_fst xs]

@[simp] theorem toSigma_ofFn {β : MachineV d e → Type} (f : (m : MachineV d e) → β m) :
    (ms : List (MachineV d e)) → (ofFn f ms).toSigma = ms.map fun m => ⟨m, f m⟩
  | [] => rfl
  | _ :: ms => by simp [ofFn, toSigma_ofFn f ms]

theorem fst_mem {β : MachineV d e → Type} {ms : List (MachineV d e)} {xs : PerMachine β ms}
    {x : (m : MachineV d e) × β m} (h : x ∈ xs.toSigma) : x.1 ∈ ms :=
  toSigma_fst xs ▸ List.mem_map_of_mem h

variable {β γ δ : Type}

def toList : {ms : List (MachineV d e)} → PerMachine (fun _ => β) ms → List β
  | _, .nil => []
  | _, .cons x xs => x :: xs.toList

def map {β γ : MachineV d e → Type} (f : {m : MachineV d e} → β m → γ m) :
    {ms : List (MachineV d e)} → PerMachine β ms → PerMachine γ ms
  | _, .nil => .nil
  | _, .cons x xs => .cons (f x) (xs.map f)

def zipWith {β γ δ : MachineV d e → Type} (f : {m : MachineV d e} → β m → γ m → δ m) :
    {ms : List (MachineV d e)} → PerMachine β ms → PerMachine γ ms → PerMachine δ ms
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons y ys => .cons (f x y) (zipWith f xs ys)

@[simp] theorem toList_nil : (PerMachine.nil : PerMachine (fun _ => β) ([] : List (MachineV d e))).toList = [] := rfl

@[simp] theorem toList_cons {m : MachineV d e} {ms : List (MachineV d e)} (x : β) (xs : PerMachine (fun _ => β) ms) :
    (PerMachine.cons (m := m) x xs).toList = x :: xs.toList := rfl


end PerMachine

end Tazuna.Ir
