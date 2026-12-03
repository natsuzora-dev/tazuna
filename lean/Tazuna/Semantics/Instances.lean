import Tazuna.Semantics.Step

/-! A machine's live instances as data: a table from each key to its state. Instances, like a table's entries, have no
key twice by their type; the step keeps them in the canonical order of their keys, and a table has no order, so the
instances a table holds are its entries sorted by key (`instancesOf`), and every list of instances in that order is
some table's (`instancesOf_entries`). -/

namespace Tazuna.Ir

section
variable {r e : Ty}

/-- The instance an entry codes. -/
def instOf (m : MachineV r e) (k : m.key.den0) (x : m.state.den0) : Step.Instance m := ⟨k, x⟩

/-- The machine's instances as a value of its table type. -/
def MachineV.tableOf (m : MachineV r e) (insts : Step.Instances m) : m.table.den0 := ⟨instEntries m insts.1, insts.2⟩

variable (T : List TypeDecl)

/-- Whether `a`'s key comes no later than `b`'s in the canonical order. -/
def keyLE (m : MachineV r e) (a b : Step.Instance m) : Bool := (Ty.cmp T m.key a.key b.key).isLE

/-- The instances a table holds, in the canonical order of their keys. -/
def instancesOf (m : MachineV r e) (tbl : m.table.den0) : List (Step.Instance m) :=
  (tbl.1.map fun (k, x) => instOf m k x).mergeSort (keyLE T m)

/-- The instances a table holds have no key twice. -/
theorem instancesOf_unique (m : MachineV r e) (tbl : m.table.den0) :
    KeysUnique (Ty.semWith Dsl.base m.key).2 (instEntries m (instancesOf T m tbl)) := by
  have hp : (instEntries m (instancesOf T m tbl)).Perm tbl.1 := by
    have := (List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE T m)).map fun i => (i.key, i.state)
    simpa [instEntries, instancesOf, List.map_map, Function.comp_def, instOf] using this
  exact tbl.2.perm hp.symm fun h => ⟨h.2, h.1⟩

/-- The instances a table holds, in the canonical order of their keys, as a machine's instances. -/
def instancesIn (m : MachineV r e) (tbl : m.table.den0) : Step.Instances m := ⟨instancesOf T m tbl, instancesOf_unique T m tbl⟩

@[simp] theorem instancesIn_val (m : MachineV r e) (tbl : m.table.den0) : (instancesIn T m tbl).1 = instancesOf T m tbl :=
  rfl

/-- The order the step keeps instances in: the canonical order of their keys. -/
def InstancesOk (m : MachineV r e) (insts : List (Step.Instance m)) : Prop :=
  insts.Pairwise fun a b => keyLE T m a b = true

theorem instOf_entries (m : MachineV r e) (insts : List (Step.Instance m)) :
    (instEntries m insts).map (fun (k, x) => instOf m k x) = insts := by
  induction insts with
  | nil => rfl
  | cons i is ih =>
    simp only [instEntries, List.map_cons] at ih ⊢
    rw [ih]; simp only [instOf]

/-- Instances in the step's order are the instances of the table of their entries. -/
theorem instancesOf_entries (m : MachineV r e) (insts : Step.Instances m) (h : InstancesOk T m insts.1) :
    instancesIn T m (m.tableOf insts) = insts := by
  apply Subtype.ext
  simp only [instancesIn, instancesOf, MachineV.tableOf]
  rw [instOf_entries]
  exact List.mergeSort_of_pairwise h

end

end Tazuna.Ir
