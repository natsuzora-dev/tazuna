import Tazuna.Trace.Pool

/-! The bindings verify still holds possible: a pool of ids and id names and a pool of wire ids and wire names, so a
binding verify holds possible names ids by id names and wire ids by wire names by its type (`Binding`). Read on keys
and names, the two pools are one (`view`): the window's trees, labels and choices read the view, and each narrowing
changes the pool of its space. -/

namespace Tazuna.Trace

open Tazuna.Ir

/-- A binding of the spec's ids and wire ids to the trace's names: ids to id names, wire ids to wire names. -/
structure Binding where
  ids : IdV → String
  wires : Nat → String
deriving Inhabited

def Binding.name (β : Binding) : Key → Name
  | .id x => .id (β.ids x)
  | .wire n => .wire (β.wires n)

def Key.id? : Key → Option IdV
  | .id x => some x
  | .wire _ => none

def Key.wire? : Key → Option Nat
  | .wire n => some n
  | .id _ => none

def Name.id? : Name → Option String
  | .id s => some s
  | .wire _ => none

def Name.wire? : Name → Option String
  | .wire s => some s
  | .id _ => none

/-- A block of keys and names, as the two pools read together hold it. -/
abbrev Block := List Key × List Name

/-- The bindings verify still holds possible, one pool per space. -/
structure Cands where
  ids : Pool IdV String := {}
  wires : Pool Nat String := {}

namespace Cands

/-- The two pools as one pool of keys and names. -/
def view (C : Cands) : Pool Key Name := ⟨(C.ids.map Key.id Name.id).blocks ++ (C.wires.map Key.wire Name.wire).blocks⟩

abbrev blocks (C : Cands) : List (List Key × List Name) := C.view.blocks
abbrev keys (C : Cands) : List Key := C.view.keys
abbrev names (C : Cands) : List Name := C.view.names
abbrev Ok (C : Cands) : Prop := C.view.Ok
abbrev Has (β : Binding) (C : Cands) : Prop := C.view.Has β.name
abbrev lab (C : Cands) : Key → Option Key := C.view.lab
abbrev labName (C : Cands) : Name → Option Key := C.view.labName
abbrev undecided (C : Cands) : Option Key → Bool := C.view.undecided
abbrev blockOf (C : Cands) : Key → Option (List Key × List Name) := C.view.blockOf
abbrev blockOfName (C : Cands) : Name → Option (List Key × List Name) := C.view.blockOfName
abbrev weight (C : Cands) : Nat := C.view.weight

/-- The blocks with key `k` bound to name `s`, in the pool of their space. A key and a name of different spaces lie in
no one block, and verify narrows only by a key and a name of one block. -/
def narrow (C : Cands) : Key → Name → Cands
  | .id x, .id s => { C with ids := C.ids.narrow x s }
  | .wire n, .wire s => { C with wires := C.wires.narrow n s }
  | _, _ => C

/-- The blocks narrowed by one window fact, each pool by the fact's keys and names of its space. -/
def refine1 (C : Cands) (c : List Key × List Name) : Option Cands := do
  let ids ← C.ids.refine1 (c.1.filterMap Key.id?, c.2.filterMap Name.id?)
  let wires ← C.wires.refine1 (c.1.filterMap Key.wire?, c.2.filterMap Name.wire?)
  pure ⟨ids, wires⟩

def refineBy (C : Cands) (cs : Cons) : Option Cands := cs.foldlM refine1 C

/-- Each pool with a block of the window's new keys and names of its space. -/
def addNew (C : Cands) (ks : List Key) (ns : List Name) : Option Cands := do
  let ids ← C.ids.addNew (ks.filterMap Key.id?) (ns.filterMap Name.id?)
  let wires ← C.wires.addNew (ks.filterMap Key.wire?) (ns.filterMap Name.wire?)
  pure ⟨ids, wires⟩

section
variable {C : Cands} {β : Binding}

theorem keys_eq (C : Cands) : C.keys = C.ids.keys.map Key.id ++ C.wires.keys.map Key.wire := by
  simp only [keys, view, Pool.keys_append, Pool.eta, Pool.keys_map]

theorem names_eq (C : Cands) : C.names = C.ids.names.map Name.id ++ C.wires.names.map Name.wire := by
  simp only [names, view, Pool.names_append, Pool.eta, Pool.names_map]

theorem mem_keys_id {x : IdV} : Key.id x ∈ C.keys ↔ x ∈ C.ids.keys := by simp [keys_eq]

theorem mem_keys_wire {n : Nat} : Key.wire n ∈ C.keys ↔ n ∈ C.wires.keys := by simp [keys_eq]

theorem mem_names_id {s : String} : Name.id s ∈ C.names ↔ s ∈ C.ids.names := by simp [names_eq]

theorem mem_names_wire {s : String} : Name.wire s ∈ C.names ↔ s ∈ C.wires.names := by simp [names_eq]

theorem ok_iff : C.Ok ↔ C.ids.Ok ∧ C.wires.Ok := by
  simp only [Ok, view]
  rw [Pool.ok_append (fun k hk hk' => by
      rw [Pool.keys_map] at hk hk'; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hk; simp at hk')
    (fun s hs hs' => by
      rw [Pool.names_map] at hs hs'; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs; simp at hs'),
    show (⟨(C.ids.map Key.id Name.id).blocks⟩ : Pool Key Name) = C.ids.map Key.id Name.id from rfl,
    show (⟨(C.wires.map Key.wire Name.wire).blocks⟩ : Pool Key Name) = C.wires.map Key.wire Name.wire from rfl,
    Pool.ok_map (fun _ _ h => Key.id.inj h) (fun _ _ h => Name.id.inj h),
    Pool.ok_map (fun _ _ h => Key.wire.inj h) (fun _ _ h => Name.wire.inj h)]

theorem has_iff : C.Has β ↔ C.ids.Has β.ids ∧ C.wires.Has β.wires := by
  simp only [Has, view]
  rw [Pool.has_append,
    show (⟨(C.ids.map Key.id Name.id).blocks⟩ : Pool Key Name) = C.ids.map Key.id Name.id from rfl,
    show (⟨(C.wires.map Key.wire Name.wire).blocks⟩ : Pool Key Name) = C.wires.map Key.wire Name.wire from rfl,
    Pool.has_map (β' := β.name) (β := β.ids) (fun _ _ h => Name.id.inj h) (fun _ => rfl),
    Pool.has_map (β' := β.name) (β := β.wires) (fun _ _ h => Name.wire.inj h) (fun _ => rfl)]

/-- A block of the view is a block of one pool, its keys and names of that pool's space. -/
theorem mem_blocks {b : List Key × List Name} (hb : b ∈ C.blocks) :
    (∃ b0 ∈ C.ids.blocks, b = (b0.1.map Key.id, b0.2.map Name.id)) ∨
      ∃ b0 ∈ C.wires.blocks, b = (b0.1.map Key.wire, b0.2.map Name.wire) := by
  simp only [blocks, view, Pool.map, List.mem_append, List.mem_map] at hb
  rcases hb with ⟨b0, h, rfl⟩ | ⟨b0, h, rfl⟩
  · exact .inl ⟨b0, h, rfl⟩
  · exact .inr ⟨b0, h, rfl⟩

theorem view_narrow {b : List Key × List Name} (hb : b ∈ C.blocks) {k : Key} {s : Name} (hk : k ∈ b.1)
    (hs : s ∈ b.2) : (C.narrow k s).view = C.view.narrow k s := by
  have hid := fun a b (h : Key.id a = Key.id b) => Key.id.inj h
  have hidn := fun a b (h : Name.id a = Name.id b) => Name.id.inj h
  have hw := fun a b (h : Key.wire a = Key.wire b) => Key.wire.inj h
  have hwn := fun a b (h : Name.wire a = Name.wire b) => Name.wire.inj h
  rcases mem_blocks hb with ⟨b0, -, rfl⟩ | ⟨b0, -, rfl⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hk
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    simp only [view, narrow]
    rw [Pool.narrow_append, ← Pool.narrow_map hid hidn,
      Pool.narrow_none (P := ⟨(C.wires.map Key.wire Name.wire).blocks⟩) (fun b hb => by
        simp only [Pool.map, List.mem_map] at hb; obtain ⟨_, -, rfl⟩ := hb; simp)]
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hk
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    simp only [view, narrow]
    rw [Pool.narrow_append, ← Pool.narrow_map hw hwn,
      Pool.narrow_none (P := ⟨(C.ids.map Key.id Name.id).blocks⟩) (fun b hb => by
        simp only [Pool.map, List.mem_map] at hb; obtain ⟨_, -, rfl⟩ := hb; simp)]

theorem contains_id (K : List Key) (x : IdV) : (K.filterMap Key.id?).contains x = K.contains (.id x) := by
  simp only [List.contains_eq_mem, List.mem_filterMap, decide_eq_decide]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Key.id?], fun h => ⟨_, h, rfl⟩⟩

theorem contains_wire (K : List Key) (n : Nat) : (K.filterMap Key.wire?).contains n = K.contains (.wire n) := by
  simp only [List.contains_eq_mem, List.mem_filterMap, decide_eq_decide]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Key.wire?], fun h => ⟨_, h, rfl⟩⟩

theorem contains_idName (N : List Name) (s : String) : (N.filterMap Name.id?).contains s = N.contains (.id s) := by
  simp only [List.contains_eq_mem, List.mem_filterMap, decide_eq_decide]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Name.id?], fun h => ⟨_, h, rfl⟩⟩

theorem contains_wireName (N : List Name) (s : String) :
    (N.filterMap Name.wire?).contains s = N.contains (.wire s) := by
  simp only [List.contains_eq_mem, List.mem_filterMap, decide_eq_decide]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Name.wire?], fun h => ⟨_, h, rfl⟩⟩

theorem view_refine1 (C : Cands) (c : List Key × List Name) : (C.refine1 c).map view = C.view.refine1 c := by
  simp only [view]
  rw [Pool.refine1_append,
    show (⟨(C.ids.map Key.id Name.id).blocks⟩ : Pool Key Name) = C.ids.map Key.id Name.id from rfl,
    show (⟨(C.wires.map Key.wire Name.wire).blocks⟩ : Pool Key Name) = C.wires.map Key.wire Name.wire from rfl,
    show c = (c.1, c.2) from rfl,
    Pool.refine1_map _ (contains_id c.1) (contains_idName c.2),
    Pool.refine1_map _ (contains_wire c.1) (contains_wireName c.2)]
  simp only [refine1]
  cases C.ids.refine1 (c.1.filterMap Key.id?, c.2.filterMap Name.id?) <;>
    cases C.wires.refine1 (c.1.filterMap Key.wire?, c.2.filterMap Name.wire?) <;> rfl

theorem view_refineBy : (cs : Cons) → (C : Cands) → (C.refineBy cs).map view = C.view.refineBy cs
  | [], C => rfl
  | c :: cs, C => by
    have h := view_refine1 C c
    simp only [refineBy, Pool.refineBy, List.foldlM_cons] at h ⊢
    cases e : C.refine1 c with
    | none => rw [e] at h; simp only [Option.map_none] at h; rw [← h]; rfl
    | some C1 =>
      rw [e] at h; simp only [Option.map_some] at h; rw [← h]
      exact view_refineBy cs C1

end

section
variable {C : Cands} {β : Binding}

theorem mem_filterMap_id {ks : List Key} {x : IdV} : x ∈ ks.filterMap Key.id? ↔ Key.id x ∈ ks := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Key.id?], fun h => ⟨_, h, rfl⟩⟩

theorem mem_filterMap_wire {ks : List Key} {n : Nat} : n ∈ ks.filterMap Key.wire? ↔ Key.wire n ∈ ks := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Key.wire?], fun h => ⟨_, h, rfl⟩⟩

theorem mem_filterMap_idName {ns : List Name} {s : String} : s ∈ ns.filterMap Name.id? ↔ Name.id s ∈ ns := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Name.id?], fun h => ⟨_, h, rfl⟩⟩

theorem mem_filterMap_wireName {ns : List Name} {s : String} : s ∈ ns.filterMap Name.wire? ↔ Name.wire s ∈ ns := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨k, hk, e⟩ => by cases k <;> simp_all [Name.wire?], fun h => ⟨_, h, rfl⟩⟩

theorem id_mem_blocks {b0 : List IdV × List String} (h : b0 ∈ C.ids.blocks) :
    (b0.1.map Key.id, b0.2.map Name.id) ∈ C.blocks := by
  simp only [blocks, view, Pool.map]; exact List.mem_append_left _ (List.mem_map_of_mem h)

theorem wire_mem_blocks {b0 : List Nat × List String} (h : b0 ∈ C.wires.blocks) :
    (b0.1.map Key.wire, b0.2.map Name.wire) ∈ C.blocks := by
  simp only [blocks, view, Pool.map]; exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- Binding a key to one of its block's names keeps the bindings that bind it so, and only those. -/
theorem narrow_has (hC : C.Ok) {b : List Key × List Name} (hb : b ∈ C.blocks) {k : Key} {s : Name} (hk : k ∈ b.1)
    (hs : s ∈ b.2) : (C.narrow k s).Has β ↔ C.Has β ∧ β.name k = s := by
  unfold Has; rw [view_narrow hb hk hs]; exact Pool.narrow_has hC hb hk hs

/-- Deciding a key keeps the keys and names, and the blocks' form. -/
theorem narrow_ok (hC : C.Ok) {b : List Key × List Name} (hb : b ∈ C.blocks) {k : Key} {s : Name} (hk : k ∈ b.1)
    (hs : s ∈ b.2) : (C.narrow k s).Ok ∧ (C.narrow k s).keys.Perm C.keys ∧ (C.narrow k s).names.Perm C.names := by
  unfold Ok keys names; rw [view_narrow hb hk hs]; exact Pool.narrow_ok hC hb hk hs

/-- Deciding a key of an undecided block lowers the weight. -/
theorem narrow_lt {b : List Key × List Name} (hb : b ∈ C.blocks) {k : Key} {s : Name} (hk : k ∈ b.1) (hs : s ∈ b.2)
    (h2 : 2 ≤ b.1.length) : (C.narrow k s).weight < C.weight := by
  unfold weight; rw [view_narrow hb hk hs]; exact Pool.narrow_lt hb hk h2

/-- Every fact of a window narrows the blocks exactly. -/
theorem refineBy_has (cs : Cons) (hC : C.Ok)
    (hcs : ∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys ∧ c.1.length = c.2.length) {C' : Cands}
    (h : C.refineBy cs = some C') : C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧
      (C'.Has β ↔ C.Has β ∧ ∀ c ∈ cs, (c.1.map β.name).Perm c.2) := by
  have hv := view_refineBy cs C
  rw [h] at hv
  exact Pool.refineBy_has cs hC hcs hv.symm

/-- Where some binding the blocks hold possible meets every fact, narrowing by them succeeds. -/
theorem refineBy_some (cs : Cons) (hC : C.Ok)
    (hcs : ∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys ∧ c.1.length = c.2.length) (h : C.Has β)
    (hp : ∀ c ∈ cs, (c.1.map β.name).Perm c.2) : ∃ C', C.refineBy cs = some C' := by
  obtain ⟨P, hP⟩ := Pool.refineBy_some cs hC hcs h hp
  have hv := view_refineBy cs C
  rw [hP] at hv
  cases e : C.refineBy cs with
  | none => rw [e] at hv; cases hv
  | some C' => exact ⟨C', rfl⟩

/-- A binding the blocks hold possible respects them, as `pairs_iff` needs. -/
theorem resp (hC : C.Ok) (h : C.Has β) : Resp C.lab C.labName C.undecided β.name (· ∈ C.keys) (· ∈ C.names) :=
  ⟨fun _ hk => Pool.labName_of_has hC h hk, fun _ _ hk hs hl hu => Pool.eq_of_decided hC h hk hs hl hu⟩

theorem addNew_ok (hC : C.Ok) {ks : List Key} {ns : List Name} {C' : Cands} (h : C.addNew ks ns = some C') :
    C'.Ok ∧ (∀ k, k ∈ C'.keys ↔ k ∈ C.keys ∨ k ∈ ks) ∧ (∀ s, s ∈ C'.names ↔ s ∈ C.names ∨ s ∈ ns) ∧
      (C'.Has β → C.Has β) := by
  simp only [addNew, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨i, hi, w, hw, rfl⟩ := h
  obtain ⟨ho1, ho2⟩ := ok_iff.1 hC
  obtain ⟨a1, -, a3, a4, a5⟩ := Pool.addNew_ok (β := β.ids) ho1 hi
  obtain ⟨b1, -, b3, b4, b5⟩ := Pool.addNew_ok (β := β.wires) ho2 hw
  refine ⟨ok_iff.2 ⟨a1, b1⟩, fun k => ?_, fun s => ?_, fun h' => ?_⟩
  · cases k with
    | id x => rw [mem_keys_id, mem_keys_id]; simp only [a3, mem_filterMap_id]
    | wire n => rw [mem_keys_wire, mem_keys_wire]; simp only [b3, mem_filterMap_wire]
  · cases s with
    | id x => rw [mem_names_id, mem_names_id]; simp only [a4, mem_filterMap_idName]
    | wire n => rw [mem_names_wire, mem_names_wire]; simp only [b4, mem_filterMap_wireName]
  · have := has_iff.1 h'; exact has_iff.2 ⟨a5 this.1, b5 this.2⟩

/-- Where a binding the blocks hold possible binds the window's new keys one to one onto its new names, the new blocks
hold it possible. -/
theorem addNew_complete (h : C.Has β) {ks : List Key} {ns : List Name}
    (hinj : ∀ a ∈ C.keys ++ ks, ∀ b ∈ C.keys ++ ks, β.name a = β.name b → a = b) (hks : ∀ k ∈ ks, β.name k ∈ ns)
    (hns : ∀ s ∈ ns, ∃ k ∈ C.keys ++ ks, β.name k = s) :
    ∃ C', C.addNew ks ns = some C' ∧ C'.Has β := by
  obtain ⟨h1, h2⟩ := has_iff.1 h
  have memI : ∀ {a}, a ∈ C.ids.keys ++ ks.filterMap Key.id? → Key.id a ∈ C.keys ++ ks := fun ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (mem_keys_id.2 ha)
    · exact List.mem_append_right _ (mem_filterMap_id.1 ha)
  have memW : ∀ {a}, a ∈ C.wires.keys ++ ks.filterMap Key.wire? → Key.wire a ∈ C.keys ++ ks := fun ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (mem_keys_wire.2 ha)
    · exact List.mem_append_right _ (mem_filterMap_wire.1 ha)
  obtain ⟨i, hi, hi'⟩ := Pool.addNew_complete h1 (ks := ks.filterMap Key.id?) (ns := ns.filterMap Name.id?)
    (fun a ha b hb e => Key.id.inj (hinj _ (memI ha) _ (memI hb) (by simp [Binding.name, e])))
    (fun x hx => mem_filterMap_idName.2 (hks _ (mem_filterMap_id.1 hx)))
    (fun s hs => by
      obtain ⟨k, hk, he⟩ := hns _ (mem_filterMap_idName.1 hs)
      cases k with
      | id x =>
        refine ⟨x, ?_, by simpa [Binding.name] using he⟩
        rcases List.mem_append.1 hk with hk | hk
        · exact List.mem_append_left _ (mem_keys_id.1 hk)
        · exact List.mem_append_right _ (mem_filterMap_id.2 hk)
      | wire n => simp [Binding.name] at he)
  obtain ⟨w, hw, hw'⟩ := Pool.addNew_complete h2 (ks := ks.filterMap Key.wire?) (ns := ns.filterMap Name.wire?)
    (fun a ha b hb e => Key.wire.inj (hinj _ (memW ha) _ (memW hb) (by simp [Binding.name, e])))
    (fun x hx => mem_filterMap_wireName.2 (hks _ (mem_filterMap_wire.1 hx)))
    (fun s hs => by
      obtain ⟨k, hk, he⟩ := hns _ (mem_filterMap_wireName.1 hs)
      cases k with
      | wire x =>
        refine ⟨x, ?_, by simpa [Binding.name] using he⟩
        rcases List.mem_append.1 hk with hk | hk
        · exact List.mem_append_left _ (mem_keys_wire.1 hk)
        · exact List.mem_append_right _ (mem_filterMap_wire.2 hk)
      | id n => simp [Binding.name] at he)
  exact ⟨⟨i, w⟩, by simp [addNew, hi, hw], has_iff.2 ⟨hi', hw'⟩⟩

/-- Blocks in form hold some binding possible. -/
theorem Ok.exists_has (hC : C.Ok) : ∃ β : Binding, C.Has β := by
  obtain ⟨h1, h2⟩ := ok_iff.1 hC
  obtain ⟨f, hf⟩ := h1.exists_has
  obtain ⟨g, hg⟩ := h2.exists_has
  exact ⟨⟨f, g⟩, has_iff.2 ⟨hf, hg⟩⟩

/-- What a window's trees do to the blocks. -/
inductive Narrowed where
  | done (C' : Cands)
  | differs
  /-- Items of the window tie undecided keys: decide `k` first, by each name of its block `b`. -/
  | decide (k : Key) (b : List Key × List Name)

/-- The blocks narrowed by a window, whose spec trees are `es` and trace trees `ws`, all their keys and names in the
blocks. -/
def window (C : Cands) (es : List (Tree Key)) (ws : List (Tree Name)) : Narrowed :=
  if Tree.Same ((Tree.bag es).map C.lab) ((Tree.bag ws).map C.labName) then
    match pairs C.lab C.labName C.undecided (.bag es) (.bag ws) with
    | some cs => match C.refineBy cs with
      | some C' => .done C'
      | none => .differs
    | none => match (Tree.leavess es).find? (fun k => C.undecided (C.lab k)) with
      | some k => match C.blockOf k with
        | some b => if 2 ≤ b.1.length then .decide k b else .differs
        | none => .differs
      | none => .differs
  else .differs

theorem pairs_cons {es : List (Tree Key)} {ws : List (Tree Name)} {cs : Cons} (hes : ∀ k ∈ Tree.leavess es, k ∈ C.keys)
    (h : pairs C.lab C.labName C.undecided (.bag es) (.bag ws) = some cs) :
    ∀ c ∈ cs, c.1.Nodup ∧ c.2.Nodup ∧ c.1 ⊆ C.keys ∧ c.1.length = c.2.length := fun c hc => by
  obtain ⟨a, -, d, e, f⟩ := pairs_ok _ _ _ h c hc
  exact ⟨d, e, fun k hk => hes k (by simpa [Tree.leaves] using a hk), f⟩

/-- A window narrows the blocks exactly: the bindings left are those the blocks held possible under which the window's
trees are the trace's. -/
theorem window_done (hC : C.Ok) {es : List (Tree Key)} {ws : List (Tree Name)} (hes : ∀ k ∈ Tree.leavess es, k ∈ C.keys)
    (hws : ∀ s ∈ Tree.leavess ws, s ∈ C.names) {C' : Cands} (h : C.window es ws = .done C') :
    C'.Ok ∧ C'.keys.Perm C.keys ∧ C'.names.Perm C.names ∧
      (C'.Has β ↔ C.Has β ∧ Tree.Same ((Tree.bag es).map β.name) (Tree.bag ws)) := by
  unfold window at h
  split at h
  · rename_i hsk
    split at h
    · rename_i cs hcs
      split at h
      · rename_i C'' hC''
        cases h
        have hok := pairs_cons hes hcs
        obtain ⟨a, b, c, d⟩ := refineBy_has (β := β) cs hC hok hC''
        refine ⟨a, b, c, d.trans ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩⟩
        · exact (pairs_iff (resp hC h1) _ _ _ (by simpa [Tree.leaves] using hes) (by simpa [Tree.leaves] using hws)
            hsk hcs).2 h2
        · exact (pairs_iff (resp hC h1) _ _ _ (by simpa [Tree.leaves] using hes) (by simpa [Tree.leaves] using hws)
            hsk hcs).1 h2
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
  · cases h

/-- Where the blocks hold possible a binding under which the window's trees are the trace's, the window narrows to
blocks that keep it, or asks to decide a key of an undecided block. -/
theorem window_complete (hC : C.Ok) {es : List (Tree Key)} {ws : List (Tree Name)}
    (hes : ∀ k ∈ Tree.leavess es, k ∈ C.keys) (hws : ∀ s ∈ Tree.leavess ws, s ∈ C.names) (h : C.Has β)
    (hs : Tree.Same ((Tree.bag es).map β.name) (Tree.bag ws)) :
    (∃ C', C.window es ws = .done C' ∧ C'.Has β) ∨
      ∃ k b, C.window es ws = .decide k b ∧ b ∈ C.blocks ∧ k ∈ b.1 := by
  have hR := resp hC h
  have hsk := skel_of_same hR (x := .bag es) (by simpa [Tree.leaves] using hes) hs
  unfold window
  simp only [hsk, ↓reduceIte]
  split
  · rename_i cs hcs
    have hok := pairs_cons hes hcs
    have hp := (pairs_iff hR _ _ _ (by simpa [Tree.leaves] using hes) (by simpa [Tree.leaves] using hws) hsk hcs).1 hs
    obtain ⟨C', hC'⟩ := refineBy_some cs hC hok h hp
    rw [hC']
    exact .inl ⟨C', rfl, ((refineBy_has (β := β) cs hC hok hC').2.2.2).2 ⟨h, hp⟩⟩
  · rename_i hnone
    split
    · rename_i k hk
      have hku := List.find?_some hk
      have hkm := List.mem_of_find?_eq_some hk
      obtain ⟨b, hb, hkb⟩ := List.mem_flatMap.1 (hes k hkm)
      rw [show C.blockOf k = some b from Pool.blockOf_eq hC hb hkb]
      have h2 : 2 ≤ b.1.length := by
        obtain ⟨k0, hk0⟩ : ∃ k0, b.1.head? = some k0 := by
          cases e : b.1.head? with
          | none => simp at e; rw [e] at hkb; simp at hkb
          | some k0 => exact ⟨k0, rfl⟩
        simp only [lab, Pool.lab, Pool.blockOf_eq hC hb hkb, Option.bind_some, hk0, undecided, Pool.undecided,
          Pool.blockOf_eq hC hb (List.mem_of_mem_head? hk0)] at hku
        simpa using hku
      simp only [h2, ↓reduceIte]
      exact .inr ⟨k, b, rfl, hb, hkb⟩
    · rename_i hfind
      exfalso
      obtain ⟨cs, hcs⟩ := pairs_some (und := C.undecided) (.bag es) (.bag ws) hsk fun k hk => by
        have := List.find?_eq_none.1 hfind k (by simpa [Tree.leaves] using hk)
        simpa using this
      rw [hcs] at hnone; cases hnone

theorem window_decide {es : List (Tree Key)} {ws : List (Tree Name)} {k : Key} {b : List Key × List Name}
    (h : C.window es ws = .decide k b) : b ∈ C.blocks ∧ k ∈ b.1 ∧ 2 ≤ b.1.length := by
  unfold window at h
  split at h
  · split at h
    · split at h <;> cases h
    · split at h
      · split at h
        · rename_i b' hb
          split at h
          · rename_i h2
            cases h
            exact ⟨List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb, h2⟩
          · cases h
        · cases h
      · cases h
  · cases h

end

end Cands

end Tazuna.Trace
