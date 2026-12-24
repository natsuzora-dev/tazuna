import Tazuna.Semantics.Structure

namespace Tazuna.Ir

variable {T : Signatures}

inductive PerMachine {d e : Ty} (β : MachineV T d e → Type) : List (MachineV T d e) → Type where
  | nil : PerMachine β []
  | cons {m : MachineV T d e} {ms : List (MachineV T d e)} (x : β m) (xs : PerMachine β ms) : PerMachine β (m :: ms)

namespace PerMachine
variable {d e : Ty}

def ofFn {β : MachineV T d e → Type} (f : (m : MachineV T d e) → β m) : (ms : List (MachineV T d e)) → PerMachine β ms
  | [] => .nil
  | _ :: ms => .cons (f _) (ofFn f ms)

def toSigma {β : MachineV T d e → Type} : {ms : List (MachineV T d e)} → PerMachine β ms → List ((m : MachineV T d e) × β m)
  | _, .nil => []
  | _, .cons x xs => ⟨_, x⟩ :: xs.toSigma

@[simp] theorem toSigma_nil {β : MachineV T d e → Type} : (PerMachine.nil : PerMachine β []).toSigma = [] := rfl

@[simp] theorem toSigma_cons {β : MachineV T d e → Type} {m : MachineV T d e} {ms : List (MachineV T d e)} (x : β m)
    (xs : PerMachine β ms) : (PerMachine.cons x xs).toSigma = ⟨m, x⟩ :: xs.toSigma := rfl

@[simp] theorem toSigma_fst {β : MachineV T d e → Type} : {ms : List (MachineV T d e)} → (xs : PerMachine β ms) →
    xs.toSigma.map (·.1) = ms
  | _, .nil => rfl
  | _, .cons _ xs => by simp [toSigma_fst xs]

theorem mem_toSigma {β : MachineV T d e → Type} {ms : List (MachineV T d e)} (xs : PerMachine β ms)
    {x : (m : MachineV T d e) × β m} (h : x ∈ xs.toSigma) : x.1 ∈ ms := by
  have := List.mem_map_of_mem (f := (·.1)) h
  rwa [toSigma_fst] at this

@[simp] theorem toSigma_ofFn {β : MachineV T d e → Type} (f : (m : MachineV T d e) → β m) :
    (ms : List (MachineV T d e)) → (ofFn f ms).toSigma = ms.map fun m => ⟨m, f m⟩
  | [] => rfl
  | _ :: ms => by simp [ofFn, toSigma_ofFn f ms]

theorem fst_mem {β : MachineV T d e → Type} {ms : List (MachineV T d e)} {xs : PerMachine β ms}
    {x : (m : MachineV T d e) × β m} (h : x ∈ xs.toSigma) : x.1 ∈ ms :=
  toSigma_fst xs ▸ List.mem_map_of_mem h

variable {β γ δ : Type}

def toList : {ms : List (MachineV T d e)} → PerMachine (fun _ => β) ms → List β
  | _, .nil => []
  | _, .cons x xs => x :: xs.toList

theorem toList_of_toSigma : {ms : List (MachineV T d e)} → (xs : PerMachine (fun _ => β) ms) →
    {p : (_ : MachineV T d e) × β} → p ∈ xs.toSigma → p.2 ∈ xs.toList
  | _, .cons _ xs, _, h => (List.mem_cons.1 h).elim (fun e => e ▸ List.mem_cons_self)
      fun h => List.mem_cons_of_mem _ (xs.toList_of_toSigma h)

def map {β γ : MachineV T d e → Type} (f : {m : MachineV T d e} → β m → γ m) :
    {ms : List (MachineV T d e)} → PerMachine β ms → PerMachine γ ms
  | _, .nil => .nil
  | _, .cons x xs => .cons (f x) (xs.map f)

@[simp] theorem toSigma_map {β γ : MachineV T d e → Type} (f : {m : MachineV T d e} → β m → γ m) :
    {ms : List (MachineV T d e)} → (xs : PerMachine β ms) → (xs.map f).toSigma = xs.toSigma.map fun p => ⟨p.1, f p.2⟩
  | _, .nil => rfl
  | _, .cons _ xs => by simp [map, toSigma_map f xs]

def zipWith {β γ δ : MachineV T d e → Type} (f : {m : MachineV T d e} → β m → γ m → δ m) :
    {ms : List (MachineV T d e)} → PerMachine β ms → PerMachine γ ms → PerMachine δ ms
  | _, .nil, .nil => .nil
  | _, .cons x xs, .cons y ys => .cons (f x y) (zipWith f xs ys)

def zipWithM {m' : Type → Type} [Monad m'] {β γ δ : MachineV T d e → Type}
    (f : {m : MachineV T d e} → β m → γ m → m' (δ m)) :
    {ms : List (MachineV T d e)} → PerMachine β ms → PerMachine γ ms → m' (PerMachine δ ms)
  | _, .nil, .nil => pure .nil
  | _, .cons x xs, .cons y ys => do pure (.cons (← f x y) (← zipWithM f xs ys))

@[simp] theorem toList_nil : (PerMachine.nil : PerMachine (fun _ => β) ([] : List (MachineV T d e))).toList = [] := rfl

@[simp] theorem toList_cons {m : MachineV T d e} {ms : List (MachineV T d e)} (x : β) (xs : PerMachine (fun _ => β) ms) :
    (PerMachine.cons (m := m) x xs).toList = x :: xs.toList := rfl


end PerMachine

end Tazuna.Ir
