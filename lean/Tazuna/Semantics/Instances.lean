import Tazuna.Semantics.Step

namespace Tazuna.Ir

variable {T : List TypeDecl}

section
variable {d e : Ty}

def instOf (m : MachineV T d e) (k : m.key.den0 T) (x : m.state.den0 T) : Step.Instance m := ⟨k, x⟩

def MachineV.tableOf (m : MachineV T d e) (insts : Step.Instances m) : m.table.den0 T := ⟨instEntries m insts.1, insts.2⟩

def keyLE (m : MachineV T d e) (a b : Step.Instance m) : Bool := (Ty.cmp m.key a.key b.key).isLE

def instancesOf (m : MachineV T d e) (tbl : m.table.den0 T) : List (Step.Instance m) :=
  (tbl.1.map fun (k, x) => instOf m k x).mergeSort (keyLE m)

theorem instancesOf_unique (m : MachineV T d e) (tbl : m.table.den0 T) :
    KeysUnique (Ty.semWith Dsl.base T m.key).2 (instEntries m (instancesOf m tbl)) := by
  have hp : (instEntries m (instancesOf m tbl)).Perm tbl.1 := by
    have := (List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE m)).map fun i => (i.key, i.state)
    simpa [instEntries, instancesOf, List.map_map, Function.comp_def, instOf] using this
  exact tbl.2.perm hp.symm fun h => ⟨h.2, h.1⟩

def instancesIn (m : MachineV T d e) (tbl : m.table.den0 T) : Step.Instances m := ⟨instancesOf m tbl, instancesOf_unique m tbl⟩

@[simp] theorem instancesIn_val (m : MachineV T d e) (tbl : m.table.den0 T) : (instancesIn m tbl).1 = instancesOf m tbl :=
  rfl

def InstancesOk (m : MachineV T d e) (insts : List (Step.Instance m)) : Prop :=
  insts.Pairwise fun a b => keyLE m a b = true

theorem instOf_entries (m : MachineV T d e) (insts : List (Step.Instance m)) :
    (instEntries m insts).map (fun (k, x) => instOf m k x) = insts := by
  induction insts with
  | nil => rfl
  | cons i is ih =>
    simp only [instEntries, List.map_cons] at ih ⊢
    rw [ih]; simp only [instOf]

theorem instancesOf_entries (m : MachineV T d e) (insts : Step.Instances m) (h : InstancesOk m insts.1) :
    instancesIn m (m.tableOf insts) = insts := by
  apply Subtype.ext
  simp only [instancesIn, instancesOf, MachineV.tableOf]
  rw [instOf_entries]
  exact List.mergeSort_of_pairwise h

end

end Tazuna.Ir
