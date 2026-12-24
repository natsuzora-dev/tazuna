import Tazuna.Ir.ProgramImage
import Tazuna.Semantics.ValueImage
import Tazuna.Semantics.Cut
import Tazuna.Semantics.Checked

/-! A service written so that no two over one program are written the same, and its cut written as it is. -/

namespace Tazuna.Ir

open Tazuna.Trace CanonicalWire

/-- What a value of the structure is written as, each place in it as `ρ` writes it. Only a value with `Ground` is read back from it: its types hold no function. -/
class Printed (α : Type) where
  write : (NodeRef → CanonicalWire) → α → CanonicalWire
  Ground : α → Prop
  inj : ∀ {ρ : NodeRef → CanonicalWire}, (∀ r r', ρ r = ρ r' → r = r') → ∀ {a b : α}, Ground a → write ρ a = write ρ b → a = b

namespace Printed

/-- What a value written through another needs: the other determines it. -/
@[reducible] def by_ {α β : Type} [Printed β] (f : α → β) (h : ∀ a b, f a = f b → a = b) : Printed α :=
  ⟨fun ρ a => write ρ (f a), fun a => Ground (f a), fun {_} hr {_ _} g e => h _ _ (inj hr g e)⟩

instance (priority := low) {α : Type} [Image α] : Printed α := ⟨fun _ => image, fun _ => True, fun {_} _ {_ _} _ => Image.inj⟩

instance (priority := high) : Printed NodeRef := ⟨fun ρ => ρ, fun _ => True, fun {_} hr {_ _} _ => hr _ _⟩

theorem map_inj {α : Type} [Printed α] {ρ : NodeRef → CanonicalWire} (hr : ∀ r r', ρ r = ρ r' → r = r') : {xs ys : List α} → (∀ x ∈ xs, Ground x) →
    xs.map (write ρ) = ys.map (write ρ) → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, e => by
    have e := List.cons.inj e
    rw [inj hr (h _ List.mem_cons_self) e.1, map_inj hr (fun x hx => h x (List.mem_cons_of_mem _ hx)) e.2]

instance {α : Type} [Printed α] : Printed (List α) :=
  ⟨fun ρ xs => arr (xs.map (write ρ)), fun xs => ∀ x ∈ xs, Ground x, fun {_} hr {_ _} h e => map_inj hr h (arr_inj e)⟩

instance {α : Type} [Printed α] : Printed (Option α) := by_ Option.toList fun a b h => by cases a <;> cases b <;> simp_all

/-- A pair whose second part's type its first part gives. -/
instance {α : Type} {F : α → Type} [Printed α] [∀ a, Printed (F a)] : Printed ((a : α) × F a) :=
  ⟨fun ρ x => arr [write ρ x.1, write ρ x.2], fun x => Ground x.1 ∧ Ground x.2, fun {_} hr {x y} g h => by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    have h := arr_inj h
    simp only [List.cons.injEq, and_true] at h
    obtain rfl := inj hr g.1 h.1
    exact congrArg (Sigma.mk a) (inj hr g.2 h.2)⟩

instance {α β : Type} [Printed α] [Printed β] : Printed (α × β) := by_ (fun x => (⟨x.1, x.2⟩ : (_ : α) × β)) fun x y h => by
  cases x; cases y; cases h; rfl

end Printed

open Printed

section
variable {T : Signatures} {d e c : Ty}

/-- A value of the type, as the type gives what it holds. -/
@[reducible] def valuePrinted (T : TypeTable) (t : Ty) : Printed (t.den0 T) := ⟨fun _ => t.valueImage, fun _ => t.holdsFn T = false, fun {_} _ {_ _} g => t.valueImage_inj g _ _⟩

/-- By its name, which gives the types of what it captures. -/
instance {t : Ty} : Printed (Closure T t) where
  write _ f := node 0 [image f.site.name, (Ty.tuple f.Γ).valueImage f.env]
  Ground _ := True
  inj {ρ} _ a b _ h := by
    obtain ⟨Γ, ⟨n, hn⟩, x⟩ := a
    obtain ⟨Δ, ⟨m, hm⟩, y⟩ := b
    simp only [node_inj, List.cons.injEq, and_true, true_and] at h
    obtain rfl := Image.inj h.1
    cases hn.eq hm rfl
    rw [Ty.valueImage_inj _ (T.captures _ hn.mem).noFn _ _ h.2]

instance {t : Ty} : Printed (Fun T t) := by_ (·.toClosure) fun a b h => by cases a; cases b; cases h; rfl
instance {ps : List Ty} {r : Ty} : Printed (RequestFun T ps r) := by_ (·.toClosure) fun a b h => by cases a; cases b; cases h; rfl
instance {t : Ty} : Printed (RuleV T t) := by_ (fun r => (r.name, r.holds, r.ref)) fun a b h => by cases a; cases b; cases h; rfl

instance : (s : Side) → Printed (s.Callers T)
  | .outside c => letI := valuePrinted T c; by_ (·.1) fun _ _ => Subtype.ext
  | .own => inferInstanceAs (Printed Unit)

instance {s : Side} : Printed (CommandEntry T d e s) :=
  by_ (fun x => (⟨(x.handle, x.payload, x.rejection), x.callers, x.validates, x.decide, x.ensures, x.ref⟩ :
    (p : HandleName × Ty × Ty) × s.Callers T × List (RuleV T p.2.1) × Fun T (Ty.fn [s.commandContext d p.2.1] (Ty.result (.list e) p.2.2)) ×
      List (RuleV T (s.after d p.2.1)) × NodeRef)) fun a b h => by cases a; cases b; cases h; rfl

instance {s : Side} : Printed (QueryEntry T d s) :=
  by_ (fun x => (⟨(x.handle, x.payload, x.result), x.callers, x.validates, x.resolve, x.ref⟩ :
    (p : HandleName × Ty × Ty) × s.Callers T × List (RuleV T p.2.1) × Fun T (Ty.fn [s.queryContext d p.2.1] p.2.2) × NodeRef))
    fun a b h => by cases a; cases b; cases h; rfl

instance : Printed LatenessV :=
  by_ (fun | .lateByAtMost b r => some (b, r) | .unbounded => none) fun a b h => by cases a <;> cases b <;> cases h <;> rfl

instance {k s : Ty} : Printed (TimersV T k s d) := by_ (fun t => (t.due, t.lateness)) fun a b h => by cases a; cases b; cases h; rfl

instance : Printed (MachineV T d e) :=
  letI := valuePrinted T
  by_ (fun m => (⟨(m.key, m.state), m.name, m.instances, m.initial, m.on, m.timers, m.entry, m.invariants, m.ref⟩ :
    (p : Ty × Ty) × String × Fun T (Ty.fn [d] (.bag p.1)) × p.2.den0 T × Fun T (Ty.fn [Ty.machineContext d p.1 p.2, e] (Ty.next p.2)) ×
      Option (TimersV T p.1 p.2 d) × RequestFun T [Ty.machineContext d p.1 p.2] (.list (.dsl .request [e])) ×
      List (RuleV T (Ty.machineContext d p.1 p.2)) × NodeRef)) fun a b h => by
    obtain ⟨⟨_, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩ := a; obtain ⟨⟨_, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩ := b; cases h; rfl

instance : Printed (ReactionV T d e) := by_ (fun x => (x.name, x.react, x.ref)) fun a b h => by cases a; cases b; cases h; rfl
instance : Printed (DeadlineV T Nat d e) :=
  by_ (fun x => (x.name, x.after, x.then_, x.within, x.at_, x.ref)) fun a b h => by cases a; cases b; cases h; rfl

instance : Printed (SubscriptionV T String e) :=
  by_ (fun x => (⟨x.event, x.handle, x.wrap, x.ref, x.declaredBy⟩ : (t : Ty) × HandleName × Fun T (Ty.fn [t] e) × NodeRef × String))
    fun a b h => by obtain ⟨⟨_, _, _, _⟩, _⟩ := a; obtain ⟨⟨_, _, _, _⟩, _⟩ := b; cases h; rfl

end

/-- A declaration of an external or a topic stands for nothing a step reads, so a service cut to a kind of step has none. -/
instance {d e c : Ty} {T : Signatures} : Printed (DeclaredV T d e c) where
  write ρ
    | .command x => node 0 [write ρ x]
    | .query x => node 1 [write ρ x]
    | .ownCommand x => node 2 [write ρ x]
    | .ownQuery x => node 3 [write ρ x]
    | .externalCommand n i o j r => node 4 [image n, image i, image o, image j, ρ r]
    | .externalQuery n i o f r => node 5 [write ρ (⟨(i, o), f⟩ : (p : Ty × Ty) × Fun T (Ty.fn [p.1, p.2] .bool)), image n, ρ r]
    | .topic n t r => node 6 [image n, image t, ρ r]
  Ground
    | .command x => Printed.Ground x
    | .query x => Printed.Ground x
    | .ownCommand x => Printed.Ground x
    | .ownQuery x => Printed.Ground x
    | .externalCommand .. | .externalQuery .. | .topic .. => True
  inj {ρ} hr {a b} g h := by
    cases a <;> cases b <;> simp only [node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and] at h
    case command.command | query.query | ownCommand.ownCommand | ownQuery.ownQuery => rw [Printed.inj hr g h]
    case externalCommand.externalCommand => rw [Image.inj h.1, Image.inj h.2.1, Image.inj h.2.2.1, Image.inj h.2.2.2.1, hr _ _ h.2.2.2.2]
    case externalQuery.externalQuery =>
      cases Printed.inj (α := (p : Ty × Ty) × Fun T (Ty.fn [p.1, p.2] .bool)) hr (by exact ⟨⟨trivial, trivial⟩, trivial⟩) h.1
      rw [Image.inj h.2.1, hr _ _ h.2.2]
    case topic.topic => rw [Image.inj h.1, Image.inj h.2.1, hr _ _ h.2.2]

instance : Image ExternalHandle := .by_ (fun x => (x.handle, x.payload, x.result, x.rejection)) fun a b h => by cases a; cases b; cases h; rfl

/-- What a service holds of its types, as what is written of it. -/
def ServiceV.printed {T : Signatures} (v : ServiceV T) (ρ : NodeRef → CanonicalWire) : CanonicalWire :=
  arr [image (v.data, v.event, v.caller), image v.name, v.data.valueImage v.initial, write ρ v.apply, write ρ v.declarations, write ρ v.subscriptions,
    write ρ v.machines, write ρ v.reactions, write ρ v.invariants, write ρ v.deadlines, image v.cascadeLimit, ρ v.ref, image v.declared]

theorem ServiceV.printed_inj {T : Signatures} {ρ : NodeRef → CanonicalWire} (hr : ∀ r r', ρ r = ρ r' → r = r') {v w : ServiceV T}
    (hd : v.data.holdsFn T = false) (hds : Printed.Ground v.declarations) (hm : Printed.Ground v.machines) (h : v.printed ρ = w.printed ρ) : v = w := by
  obtain ⟨⟨⟨d, e, c⟩, b⟩, l⟩ := v
  obtain ⟨⟨⟨d', e', c'⟩, b'⟩, l'⟩ := w
  have h := arr_inj h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  cases Image.inj h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := b'
  cases Image.inj h2
  cases Ty.valueImage_inj d hd _ _ h3
  cases Printed.inj hr trivial h4
  cases Printed.inj hr hds h5
  cases Printed.inj hr (fun _ _ => by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) h6
  cases Printed.inj hr hm h7
  cases Printed.inj hr (by intro _ _; exact ⟨trivial, trivial, trivial⟩) h8
  cases Printed.inj hr (by intro _ _; exact ⟨trivial, trivial, trivial⟩) h9
  cases Printed.inj hr (by intro _ _; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩) h10
  cases Image.inj h11
  cases hr _ _ h12
  cases Image.inj h13
  rfl

theorem Checked.callerPlain {T : Program} {v : ServiceV T} (chk : Checked v) : v.caller.holdsFn T = false :=
  have h := List.all_eq_true.1 chk.wire _ (ServiceIn.wire_of_line (what := "caller") (by simp [ServiceIn.lineTypes]))
  (Ty.isStructureFree_of_isPlain _ (Ty.isPlain_of_encodes _ (Bool.and_eq_true_iff.1 h).1)).2

theorem Checked.dataPlain {T : Program} {v : ServiceV T} (chk : Checked v) : v.data.holdsFn T = false :=
  (Ty.isStructureFree_of_isPlain _ chk.stored.1).2

theorem Checked.declarationsGround {T : Program} {v : ServiceV T} (chk : Checked v) : Printed.Ground v.declarations := by
  intro x _
  cases x with
  | command x => exact ⟨⟨trivial, trivial, trivial⟩, fun _ _ => chk.callerPlain, fun _ _ => ⟨trivial, trivial, trivial⟩, trivial,
      fun _ _ => ⟨trivial, trivial, trivial⟩, trivial⟩
  | query x => exact ⟨⟨trivial, trivial, trivial⟩, fun _ _ => chk.callerPlain, fun _ _ => ⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  | ownCommand x => exact ⟨⟨trivial, trivial, trivial⟩, trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, trivial,
      fun _ _ => ⟨trivial, trivial, trivial⟩, trivial⟩
  | ownQuery x => exact ⟨⟨trivial, trivial, trivial⟩, trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  | externalCommand | externalQuery | topic => trivial

theorem Checked.machinesGround {T : Program} {v : ServiceV T} (chk : Checked v) : Printed.Ground v.machines := fun m hm =>
  ⟨⟨trivial, trivial⟩, trivial, trivial, (Ty.isStructureFree_of_isPlain _ (chk.stored.2 m hm)).2, trivial, fun _ _ => ⟨trivial, by cases ‹TimersV ..› with | mk _ l => cases l <;> intro _ h <;> trivial⟩,
    trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, trivial⟩

section
variable {T : Program} {K : Closed T} {ρ : NodeRef → CanonicalWire} {d e : Ty}

/-- Every place written as the one a cut has. -/
abbrev unplaced (ρ : NodeRef → CanonicalWire) : NodeRef → CanonicalWire := fun _ => ρ default

theorem write_pmap {α β : Type} [Printed α] [Printed β] {ρ' : NodeRef → CanonicalWire} {p : α → Prop} {f : (a : α) → p a → β}
    (hf : ∀ a h, write ρ (f a h) = write ρ' a) : {xs : List α} → (h : ∀ a ∈ xs, p a) → write ρ (xs.pmap f h) = write ρ' xs := fun {xs} h => by
  show arr _ = arr _
  rw [List.map_pmap, ← List.pmap_eq_map (p := p) (H := h)]
  simp only [hf]

theorem Closure.write_cut {ρ' : NodeRef → CanonicalWire} {t : Ty} (f : Closure T t) (h : K.Keeps f.any) : write ρ (f.cut h) = write ρ' f :=
  congrArg (fun w => node 0 [image f.site.name, w]) (Ty.valueImage_push K.le h.within.1 f.env)

theorem Fun.write_cut {t : Ty} (f : Fun T t) (h : K.Keeps f.any) : write ρ (f.cut h) = write (unplaced ρ) f :=
  Closure.write_cut (ρ := ρ) (ρ' := unplaced ρ) _ h

theorem RequestFun.write_cut {ps : List Ty} {r : Ty} (f : RequestFun T ps r) (h : K.Keeps f.any) : write ρ (f.cut h) = write (unplaced ρ) f :=
  Closure.write_cut (ρ := ρ) (ρ' := unplaced ρ) _ h


theorem two {a a' b b' : CanonicalWire} (ha : a = a') (hb : b = b') : arr [a, b] = arr [a', b'] := by rw [ha, hb]

theorem RuleV.write_cut {t : Ty} (x : RuleV T t) (h : K.Keeps x.holds.any) : write ρ (x.cut h) = write (unplaced ρ) x :=
  two rfl (two (Fun.write_cut _ h) rfl)

theorem Side.Callers.write_cut : (s : Side) → (x : s.Callers T) → (h : ∀ c, s = .outside c → c.within K.types.has = true) →
    write ρ (Side.Callers.cut K s x h) = write (unplaced ρ) x
  | .outside c, _, h => congrArg arr ((List.map_map ..).trans (List.map_congr_left fun y _ => Ty.valueImage_push K.le (h c rfl) y))
  | .own, _, _ => rfl

theorem CommandEntry.write_cut {s : Side} (x : CommandEntry T d e s) (h : x.KeptBy K) : write ρ (x.cut h) = write (unplaced ρ) x :=
  two rfl (two (Side.Callers.write_cut _ _ _) (two (write_pmap RuleV.write_cut _) (two (Fun.write_cut _ _) (two (write_pmap RuleV.write_cut _) rfl))))

theorem QueryEntry.write_cut {s : Side} (x : QueryEntry T d s) (h : x.KeptBy K) : write ρ (x.cut h) = write (unplaced ρ) x :=
  two rfl (two (Side.Callers.write_cut _ _ _) (two (write_pmap RuleV.write_cut _) (two (Fun.write_cut _ _) rfl)))

theorem _root_.Tazuna.Ir.LatenessV.write_unplaced (x : LatenessV) : write ρ x.unplaced = write (Tazuna.Ir.unplaced ρ) x := by cases x <;> rfl

theorem TimersV.write_cut {k s : Ty} {ts : Option (TimersV T k s d)} (h : ∀ t ∈ ts, K.Keeps t.due.any) :
    write ρ (ts.pmap (fun t ht => (⟨t.due.cut ht, t.lateness.unplaced⟩ : TimersV K.program k s d)) h) = write (unplaced ρ) ts := by
  cases ts with
  | none => rfl
  | some t => exact congrArg (fun w => arr [w]) (two (Fun.write_cut _ (h t rfl)) t.lateness.write_unplaced)

theorem MachineV.write_cut (m : MachineV T d e) (h : m.KeptBy K) : write ρ (m.cut h) = write (unplaced ρ) m :=
  two rfl (two rfl (two (Fun.write_cut _ h.instances) (two (Ty.valueImage_push K.le h.tys.2 _) (two (Fun.write_cut _ h.on)
    (two (TimersV.write_cut h.due) (two (RequestFun.write_cut _ h.entry) (two (write_pmap RuleV.write_cut h.invariants) rfl)))))))

theorem ReactionV.write_cut (x : ReactionV T d e) (h : K.Keeps x.react.any) : write ρ (x.cut h) = write (unplaced ρ) x :=
  two rfl (two (RequestFun.write_cut _ h) rfl)

theorem DeadlineV.write_cut (r : DeadlineV T Nat d e) (h : r.KeptBy K) : write ρ (r.cut h) = write (unplaced ρ) r :=
  two rfl (two (Fun.write_cut _ h.after) (two (Fun.write_cut _ h.then_) (two rfl (two (Fun.write_cut _ h.at_) rfl))))

theorem SubscriptionV.write_cut (x : SubscriptionV T String e) (h : K.Keeps x.wrap.any) : write ρ (x.cut h) = write (unplaced ρ) x :=
  two rfl (two rfl (two (Fun.write_cut _ h) rfl))

/-- The service with its declarations as a cut orders them. -/
def ServiceV.ordered (v : ServiceV T) : ServiceV T :=
  { v with declarations := v.commands.map .command ++ v.queries.map .query ++ v.ownCommands.map .ownCommand ++ v.ownQueries.map .ownQuery }

/-- A cut service is written as the service is with no places, so the cut need not be made to be written. -/
theorem ServiceV.printed_cut (v : ServiceV T) (h : v.KeptBy K) : (v.cut h).printed ρ = v.ordered.printed (unplaced ρ) := by
  have key {α : Type} [Printed α] {β : Type} [Printed β] {ρ' : NodeRef → CanonicalWire} {p : α → Prop} {f : (a : α) → p a → β}
      (hf : ∀ a h, write ρ (f a h) = write ρ' a) {k : Nat} {xs : List α} (h : ∀ a ∈ xs, p a) :
      (xs.pmap f h).map (fun x => node k [write ρ x]) = xs.map fun x => node k [write ρ' x] := by
    rw [List.map_pmap, ← List.pmap_eq_map (p := p) (H := h)]
    simp only [hf]
  have hd : write ρ (v.cut h).declarations = write (unplaced ρ) v.ordered.declarations := by
    show arr _ = arr _
    refine congrArg arr ?_
    simp only [ServiceV.cut, ServiceV.ordered, List.map_append, List.map_map]
    exact congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (key CommandEntry.write_cut _)) (key QueryEntry.write_cut _)))
      (key CommandEntry.write_cut _))) (key QueryEntry.write_cut _)
  have h1 := Ty.valueImage_push K.le h.tys.decl.data v.initial
  have h2 := Fun.write_cut (ρ := ρ) v.apply (h.funs _ root_apply)
  have h3 := write_pmap (ρ := ρ) SubscriptionV.write_cut fun _ hx => h.funs _ (root_subscribe hx)
  have h4 := write_pmap (ρ := ρ) MachineV.write_cut fun _ => h.machine
  have h5 := write_pmap (ρ := ρ) ReactionV.write_cut fun _ hx => h.funs _ (root_reaction hx)
  have h6 := write_pmap (ρ := ρ) RuleV.write_cut fun r hr => h.funs _ (root_invariants r hr)
  have h7 := write_pmap (ρ := ρ) DeadlineV.write_cut fun _ => h.deadline
  unfold ServiceV.printed
  congr 1
  exact congr (congrArg _ rfl) (congr (congrArg _ rfl) (congr (congrArg _ h1) (congr (congrArg _ h2) (congr (congrArg _ hd) (congr (congrArg _ h3)
    (congr (congrArg _ h4) (congr (congrArg _ h5) (congr (congrArg _ h6) (congr (congrArg _ h7) rfl)))))))))

end

end Tazuna.Ir
