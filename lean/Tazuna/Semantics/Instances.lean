import Tazuna.Semantics.Step

namespace Tazuna.Ir

section
variable {r e : Ty}

def instOf (m : MachineV r e) (k : m.key.den0) (x : m.state.den0) : Step.Instance m := ⟨k, x⟩

def MachineV.tableOf (m : MachineV r e) (insts : Step.Instances m) : m.table.den0 := ⟨instEntries m insts.1, insts.2⟩

variable (T : List TypeDecl)

def keyLE (m : MachineV r e) (a b : Step.Instance m) : Bool := (Ty.cmp T m.key a.key b.key).isLE

def instancesOf (m : MachineV r e) (tbl : m.table.den0) : List (Step.Instance m) :=
  (tbl.1.map fun (k, x) => instOf m k x).mergeSort (keyLE T m)

theorem instancesOf_unique (m : MachineV r e) (tbl : m.table.den0) :
    KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m (instancesOf T m tbl)) := by
  have hp : (instEntries m (instancesOf T m tbl)).Perm tbl.1 := by
    have := (List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE T m)).map fun i => (i.key, i.state)
    simpa [instEntries, instancesOf, List.map_map, Function.comp_def, instOf] using this
  exact tbl.2.perm hp.symm fun h => ⟨h.2, h.1⟩

def instancesIn (m : MachineV r e) (tbl : m.table.den0) : Step.Instances m := ⟨instancesOf T m tbl, instancesOf_unique T m tbl⟩

@[simp] theorem instancesIn_val (m : MachineV r e) (tbl : m.table.den0) : (instancesIn T m tbl).1 = instancesOf T m tbl :=
  rfl

def InstancesOk (m : MachineV r e) (insts : List (Step.Instance m)) : Prop :=
  insts.Pairwise fun a b => keyLE T m a b = true

theorem instOf_entries (m : MachineV r e) (insts : List (Step.Instance m)) :
    (instEntries m insts).map (fun (k, x) => instOf m k x) = insts := by
  induction insts with
  | nil => rfl
  | cons i is ih =>
    simp only [instEntries, List.map_cons] at ih ⊢
    rw [ih]; simp only [instOf]

theorem instancesOf_entries (m : MachineV r e) (insts : Step.Instances m) (h : InstancesOk T m insts.1) :
    instancesIn T m (m.tableOf insts) = insts := by
  apply Subtype.ext
  simp only [instancesIn, instancesOf, MachineV.tableOf]
  rw [instOf_entries]
  exact List.mergeSort_of_pairwise h

end

end Tazuna.Ir
