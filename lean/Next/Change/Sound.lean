import Next.Change.Look

/-! What `Look` says of a value before and after is true. `look_sound` is the one statement of all this
that others use: a term whose arguments are as their looks say gives answers that are as its look says. -/

namespace Tazuna.Change

open Tazuna.Core

variable {x : Val}

namespace Which

@[simp] theorem has_all : Which.all.has x = true := rfl
@[simp] theorem has_nobody : nobody.has x = false := rfl

@[simp] theorem has_or {a b : Which} : (a.or b).has x = (a.has x || b.has x) := by
  cases a <;> cases b <;> simp [or, has]

theorem has_and {a b : Which} (ha : a.has x = true) (hb : b.has x = true) : (a.and b).has x = true := by
  cases a <;> cases b <;> simp only [and] <;> first | assumption | (split <;> assumption)

theorem has_ors {l : List Which} : (ors l).has x = l.any (·.has x) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, ← ih]; exact has_or

end Which

mutual

/-- `before` and `after` are as this look says, where `x` is this value. -/
def Is (x : Val) : Look → (before after : Val) → Prop
  | .val v, o, n => o = v ∧ n = v
  | .part p, o, n => o = part p x ∧ n = part p x
  | .con k fields, o, n => ∃ os ns, o = .con k os ∧ n = .con k ns ∧ AllAre x fields os ns
  | .truth c yes no, o, n => c.has x = false →
      o = n ∧ (n.toBool = true → yes.has x = true) ∧ (n.toBool = false → no.has x = true)
  | .bag c added, o, n => c.has x = false → ∃ os ns, o = .bag os ∧ n = .bag ns ∧ ns.Perm (added ++ os)
  | .table c rows, o, n => c.has x = false → ∃ os ns, o = .tbl os ∧ n = .tbl ns ∧
      ∀ keep : Val × Val → Bool, (∀ r, r ∈ rows → keep r = false) → os.filter keep = ns.filter keep
  | .any c, o, n => c.has x = false → o = n

def AllAre (x : Val) : List Look → (before after : List Val) → Prop
  | [], [], [] => True
  | l :: ls, o :: os, n :: ns => Is x l o n ∧ AllAre x ls os ns
  | _, _, _ => False

end

variable {l : Look} {o n : Val}

mutual

theorem Is.same : ∀ {l : Look} {o n : Val}, Is x l o n → l.changes.has x = false → o = n
  | .val _, _, _, h, _ => h.1.trans h.2.symm
  | .part _, _, _, h, _ => h.1.trans h.2.symm
  | .con _ _, _, _, h, hc => by
      obtain ⟨os, ns, rfl, rfl, h⟩ := h
      rw [AllAre.same h hc]
  | .truth .., _, _, h, hc => (h hc).1
  | .any _, _, _, h, hc => h hc
  | .bag .., _, _, _, hc => by simp [Look.changes] at hc
  | .table .., _, _, _, hc => by simp [Look.changes] at hc

theorem AllAre.same : ∀ {ls : List Look} {os ns : List Val}, AllAre x ls os ns →
    (Look.changesAll ls).has x = false → os = ns
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, hc => by
      simp only [Look.changesAll, Which.has_or, Bool.or_eq_false_iff] at hc
      rw [Is.same h.1 hc.1, AllAre.same h.2 hc.2]
  | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => by
      simp [AllAre] at h

end

theorem Is.any_nobody (v : Val) : Is x (.any .nobody) v v := fun _ => rfl

theorem Is.yes (h : Is x l o n) (hc : l.changes.has x = false) (ht : n.toBool = true) : l.yes.has x = true := by
  cases l with
  | val v => simp [Look.yes, ← h.2, ht]
  | truth => exact (h hc).2.1 ht
  | _ => rfl

theorem Is.no (h : Is x l o n) (hc : l.changes.has x = false) (ht : n.toBool = false) : l.no.has x = true := by
  cases l with
  | val v => simp [Look.no, ← h.2, ht]
  | truth => exact (h hc).2.2 ht
  | _ => rfl

theorem Is.asAny (h : Is x l o n) {c : Which} (hc : c.has x = false → l.changes.has x = false) :
    Is x (.any c) o n := fun h' => h.same (hc h')

/-! ## Constructors and their fields -/

/-- The value after is as the look says. -/
def Now (x : Val) (l : Look) (n : Val) : Prop := ∃ o, Is x l o n

theorem AllAre.get : ∀ {ls : List Look} {os ns : List Val}, AllAre x ls os ns → ∀ i : Nat,
    Is x (nth (.val default) ls i) (nth default os i) (nth default ns i)
  | [], [], [], _, _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h, 0 => h.1
  | _ :: _, _ :: _, _ :: _, h, i + 1 => AllAre.get h.2 i
  | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => by
      simp [AllAre] at h

theorem Is.field {k : Nat} {os ns : List Val} (h : Is x l (.con k os) (.con k ns)) (i : Nat) :
    Is x (l.field k i) (nth default os i) (nth default ns i) := by
  cases l with
  | val v =>
    obtain ⟨rfl, h⟩ := h
    cases h; exact ⟨rfl, rfl⟩
  | part p => exact ⟨by simp [part, ← h.1], by simp [part, ← h.2]⟩
  | con j fields =>
    obtain ⟨_, _, h1, h2, h⟩ := h
    cases h1; cases h2; exact h.get i
  | _ => exact fun hc => by have := Is.same h hc; cases this; rfl

theorem Now.field {k : Nat} {ns : List Val} (h : Now x l (.con k ns)) (i : Nat) :
    Now x (l.field k i) (nth default ns i) := by
  obtain ⟨o, h⟩ := h
  cases l with
  | val v => cases h.1.trans h.2.symm; exact ⟨_, h.field i⟩
  | part p => cases h.1.trans h.2.symm; exact ⟨_, h.field i⟩
  | con j fields =>
    obtain ⟨os, _, rfl, h2, h⟩ := h
    cases h2; exact ⟨_, h.get i⟩
  | _ => exact ⟨_, fun _ => rfl⟩

theorem Is.ctor {k : Nat} (h : Is x l o n) (hk : l.ctor = some k) :
    ∃ os ns, o = .con k os ∧ n = .con k ns := by
  cases l with
  | val v =>
    obtain ⟨h1, h2⟩ := h
    cases v <;> simp [Look.ctor] at hk
    subst hk; exact ⟨_, _, h1, h2⟩
  | con j fields =>
    obtain ⟨_, _, rfl, rfl, _⟩ := h
    simp only [Look.ctor, Option.some.injEq] at hk
    subst hk; exact ⟨_, _, rfl, rfl⟩
  | _ => simp [Look.ctor] at hk

private theorem eqv_con {name : String} {cs : Ctors} {v w : Val} (h : Val.eqvAt (.data name cs) v w = true) :
    ∃ k xs ys, v = .con k xs ∧ w = .con k ys ∧ Val.eqvCtors cs k xs ys = true := by
  cases v <;> cases w <;> simp only [Val.eqvAt, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨_, _, _, rfl, rfl, h⟩

mutual

/-- Where the two are equal after, `x` is one of those for which they may be. -/
theorem meet_sound (t : Ty) {a b : Look} {na nb : Val} (ha : Now x a na) (hb : Now x b nb)
    (h : Val.eqvAt t na nb = true) : (Look.meet t a b).has x = true := by
  obtain ⟨_, ia⟩ := ha
  obtain ⟨_, ib⟩ := hb
  unfold Look.meet
  split
  · rw [ia.2, ib.2] at h; simp [h]
  · rw [ia.2, ib.2] at h; simpa [Which.has, Need.meets] using h
  · rw [ia.2, ib.2] at h; simpa [Which.has, Need.meets] using h
  · rename_i cs _ _ _
    obtain ⟨k, xs, ys, rfl, rfl, he⟩ := eqv_con h
    have hs : (Look.meetCtor cs k k a b).has x = true :=
      meetCtor_sound cs (Now.field ⟨_, ia⟩) (Now.field ⟨_, ib⟩) he
    have ca : ∀ i, a.ctor = some i → i = k := fun i hi => by
      obtain ⟨_, _, _, h1⟩ := ia.ctor hi; cases h1; rfl
    have cb : ∀ i, b.ctor = some i → i = k := fun i hi => by
      obtain ⟨_, _, _, h1⟩ := ib.ctor hi; cases h1; rfl
    split
    · rename_i i j hi hj
      rw [ca i hi, cb j hj]; simpa using hs
    · rename_i i hi _
      rw [ca i hi]; exact hs
    · rename_i i _ hi
      rw [cb i hi]; exact hs
    · rfl
  · rfl
termination_by sizeOf t

theorem meetCtor_sound (cs : Ctors) {a b : Look} {k m : Nat} {xs ys : List Val}
    (ha : ∀ i, Now x (a.field k i) (nth default xs i)) (hb : ∀ i, Now x (b.field k i) (nth default ys i))
    (h : Val.eqvCtors cs m xs ys = true) : (Look.meetCtor cs k m a b).has x = true := by
  match cs, m with
  | .nil, _ => simp [Look.meetCtor]
  | .cons _ fs _, 0 =>
    simp only [Look.meetCtor]
    simp only [Val.eqvCtors] at h
    exact meetFields_sound fs (fun i => by simpa using ha i) (fun i => by simpa using hb i) h
  | .cons _ _ r, m + 1 =>
    simp only [Look.meetCtor]
    simp only [Val.eqvCtors] at h
    exact meetCtor_sound r ha hb h
termination_by sizeOf cs

theorem meetFields_sound (fs : Fields) {a b : Look} {k j : Nat} {xs ys : List Val}
    (ha : ∀ i, Now x (a.field k (j + i)) (nth default xs i))
    (hb : ∀ i, Now x (b.field k (j + i)) (nth default ys i))
    (h : Val.eqvFields fs xs ys = true) : (Look.meetFields fs k j a b).has x = true := by
  match fs, xs, ys with
  | .nil, _, _ => simp [Look.meetFields]
  | .cons _ t r, v :: xs, w :: ys =>
    simp only [Look.meetFields]
    simp only [Val.eqvFields, Bool.and_eq_true] at h
    exact Which.has_and (meet_sound t (a := a.field k j) (b := b.field k j) (ha 0) (hb 0) h.1) (meetFields_sound r
      (fun i => by have := ha (i + 1); rwa [← Nat.add_assoc, Nat.add_right_comm] at this)
      (fun i => by have := hb (i + 1); rwa [← Nat.add_assoc, Nat.add_right_comm] at this) h.2)
  | .cons _ _ _, [], _ => simp [Val.eqvFields] at h
  | .cons _ _ _, _ :: _, [] => simp [Val.eqvFields] at h
termination_by sizeOf fs

end

/-! ## Environments and functions -/

def EnvIs (x : Val) : {ts : List Ty} → Env Looks ts → (before after : Env Run ts) → Prop
  | [], _, _, _ => True
  | _ :: _, l, o, n => Is x l.1 o.1 n.1 ∧ EnvIs x l.2 o.2 n.2

def FunsAre (x : Val) : {as : List Arg} → Funs Unit Looks as → (before after : Funs Unit Run as) → Prop
  | [], _, _, _ => True
  | _ :: _, l, o, n => (∀ {ls os ns}, EnvIs x ls os ns → Is x (l.1 () ls) (o.1 () os) (n.1 () ns)) ∧
      FunsAre x l.2 o.2 n.2

theorem EnvIs.lookup : ∀ {ctx : List Ty} {t : Ty} (v : Var ctx t) {l : Env Looks ctx} {o n : Env Run ctx},
    EnvIs x l o n → Is x (Env.lookup v l) (Env.lookup v o) (Env.lookup v n)
  | _, _, .here, _, _, _, h => h.1
  | _, _, .there v, _, _, _, h => EnvIs.lookup v h.2

theorem EnvIs.append : ∀ {bs ctx : List Ty} {l : Env Looks bs} {o n : Env Run bs} {l' : Env Looks ctx}
    {o' n' : Env Run ctx}, EnvIs x l o n → EnvIs x l' o' n' →
    EnvIs x (Env.append l l') (Env.append o o') (Env.append n n')
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, _, _, h, h' => ⟨h.1, EnvIs.append h.2 h'⟩

theorem EnvIs.unknown : ∀ {ts : List Ty} (e : Env Run ts), EnvIs x (unknown ts) e e
  | [], _ => trivial
  | _ :: _, _ => ⟨fun _ => rfl, EnvIs.unknown _⟩

theorem EnvIs.same : ∀ {ts : List Ty} {l : Env Looks ts} {o n : Env Run ts}, EnvIs x l o n →
    (changesEnv l).has x = false → o = n
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, h, hc => by
      simp only [changesEnv, Which.has_or, Bool.or_eq_false_iff] at hc
      exact Prod.ext (h.1.same hc.1) (EnvIs.same h.2 hc.2)

theorem FunsAre.same : ∀ {as : List Arg} {l : Funs Unit Looks as} {o n : Funs Unit Run as}, FunsAre x l o n →
    (changesFns l).has x = false → o = n
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, h, hc => by
      simp only [changesFns, Which.has_or, Bool.or_eq_false_iff] at hc
      exact Prod.ext (funext fun _ => funext fun e => (h.1 (EnvIs.unknown e)).same hc.1) (FunsAre.same h.2 hc.2)

theorem EnvIs.known : ∀ {ts : List Ty} {l : Env Looks ts} {o n v : Env Run ts}, EnvIs x l o n →
    known l = some v → o = v ∧ n = v
  | [], _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | _ :: _, (l, _), _, _, _, h, hk => by
      cases l <;> simp only [Change.known, reduceCtorEq] at hk
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hk
      have := EnvIs.known h.2 hw
      exact ⟨Prod.ext h.1.1 this.1, Prod.ext h.1.2 this.2⟩

theorem AllAre.list : ∀ {fs : Fields} {l : Env Looks fs.tys} {o n : Env Run fs.tys}, EnvIs x l o n →
    AllAre x (Looks.list fs l) (Run.list fs o) (Run.list fs n)
  | .nil, _, _, _, _ => trivial
  | .cons _ _ _, _, _, _, h => ⟨h.1, AllAre.list h.2⟩

private theorem fill_nth : ∀ (fs : Fields) (l : Look) (k j : Nat) {os ns : List Val},
    (∀ i, Is x (l.field k (j + i)) (nth default os i) (nth default ns i)) →
    EnvIs x (Looks.fill l k fs j) (Run.fill fs os) (Run.fill fs ns)
  | .nil, _, _, _, _, _, _ => trivial
  | .cons _ _ r, l, k, j, os, ns, h => by
      have h0 := h 0
      have hr : ∀ i, Is x (l.field k (j + 1 + i)) (nth default os.tail i) (nth default ns.tail i) := fun i => by
        have := h (i + 1)
        rw [← Nat.add_assoc, Nat.add_right_comm] at this
        cases os <;> cases ns <;> exact this
      have := fill_nth r l k (j + 1) hr
      cases os <;> cases ns <;> exact ⟨h0, this⟩

theorem EnvIs.fill {k : Nat} {os ns : List Val} (fs : Fields) (h : Is x l (.con k os) (.con k ns)) :
    EnvIs x (Looks.fill l k fs 0) (Run.fill fs os) (Run.fill fs ns) :=
  fill_nth fs l k 0 fun i => by simpa using h.field i

theorem EnvIs.appendFields {fs : Fields} {ctx : List Ty} {l : Env Looks fs.tys} {o n : Env Run fs.tys}
    {l' : Env Looks ctx} {o' n' : Env Run ctx} (h : EnvIs x l o n) (h' : EnvIs x l' o' n') :
    EnvIs x (Env.appendFields fs l l') (Env.appendFields fs o o') (Env.appendFields fs n n') := by
  simp only [Env.appendFields_eq]; exact h.append h'

/-! ## The built-ins -/

section
variable {ins : List Ty} {fns : List Arg} {out : Ty}

theorem general_sound (f : Bi ins fns out) {l : Env Looks ins} {o n : Env Run ins} {g : Funs Unit Looks fns}
    {p q : Funs Unit Run fns} (h : EnvIs x l o n) (hf : FunsAre x g p q) :
    Is x (general f l g) (Run.bi f o p) (Run.bi f n q) := by
  cases fns with
  | nil =>
    simp only [general]
    split
    · rename_i vs hv
      obtain ⟨rfl, rfl⟩ := h.known hv
      exact ⟨rfl, rfl⟩
    · intro hc; rw [h.same hc]; rfl
  | cons =>
    intro hc
    simp only [Which.has_or, Bool.or_eq_false_iff] at hc
    rw [h.same hc.1, hf.same hc.2]

/-- What `touched` asks: of the new items none gives the answer that counts. -/
private theorem touched_none {α : Type} {c g : Which} {side : Look → Which} {f : α → Look} {xs : List α}
    (hc : (c.or (g.or (.ors ((xs.map f).map fun r => r.changes.or (side r))))).has x = false) :
    c.has x = false ∧ g.has x = false ∧
      ∀ e, e ∈ xs → (f e).changes.has x = false ∧ (side (f e)).has x = false := by
  simp only [Which.has_or, Which.has_ors, Bool.or_eq_false_iff, List.any_eq_false, List.mem_map,
    Bool.not_eq_true] at hc
  refine ⟨hc.1, hc.2.1, fun e he => ?_⟩
  have := hc.2.2 _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  simpa only [Which.has_or, Bool.or_eq_false_iff] using this

private theorem any_congr_of {α : Type} {p q : α → Bool} {xs : List α} (h : ∀ e, e ∈ xs → p e = q e) :
    xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [List.any_cons]; rw [h y (by simp), ih fun e he => h e (by simp [he])]

private theorem any_filter_self {α : Type} (p : α → Bool) (xs : List α) : (xs.filter p).any p = xs.any p := by
  induction xs with
  | nil => rfl
  | cons y ys ih => by_cases h : p y <;> simp [h, ih]

private theorem all_filter_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter fun r => !p r).all p = xs.all p := by
  induction xs with
  | nil => rfl
  | cons y ys ih => by_cases h : p y <;> simp [h, ih]

private theorem perm_any {α : Type} {p : α → Bool} {xs ys : List α} (h : xs.Perm ys) : xs.any p = ys.any p := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.any_cons, Bool.or_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem perm_all {α : Type} {p : α → Bool} {xs ys : List α} (h : xs.Perm ys) : xs.all p = ys.all p := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.all_cons, Bool.and_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- A function of one item, before and after, where it may give something else for none of them. -/
private theorem fun_same {ts : List Ty} {g : Unit → Env Looks ts → Look} {p q : Unit → Env Run ts → Val}
    (h : ∀ {ls os ns}, EnvIs x ls os ns → Is x (g () ls) (p () os) (q () ns))
    (hc : (g () (unknown ts)).changes.has x = false) : p = q :=
  funext fun _ => funext fun e => (h (EnvIs.unknown e)).same hc

private theorem get_filter {eqK : Val → Val → Bool} {key : Val} : ∀ (rows : List (Val × Val)),
    Table.get eqK key (rows.filter fun r => eqK key r.1) = Table.get eqK key rows
  | [] => rfl
  | r :: rows => by
      by_cases h : eqK key r.1 <;> simp [Table.get, h, get_filter rows]

/-- **Of every built-in what is said is true.** -/
theorem bi_sound (f : Bi ins fns out) {l : Env Looks ins} {o n : Env Run ins} {g : Funs Unit Looks fns}
    {p q : Funs Unit Run fns} (h : EnvIs x l o n) (hf : FunsAre x g p q) :
    Is x (Looks.bi f l g) (Run.bi f o p) (Run.bi f n q) := by
  cases f
  case eq t =>
    obtain ⟨ha, hb, _⟩ := h
    change Is x (Look.same t l.1 l.2.1) (.b (Val.eqvAt t o.1 o.2.1)) (.b (Val.eqvAt t n.1 n.2.1))
    unfold Look.same
    split
    · rename_i h1 h2
      rw [h1] at ha; rw [h2] at hb
      rw [ha.1, ha.2, hb.1, hb.2]; exact ⟨rfl, rfl⟩
    · intro hc
      simp only [Which.has_or, Bool.or_eq_false_iff] at hc
      exact ⟨by rw [ha.same hc.1, hb.same hc.2], fun ht => meet_sound t ⟨_, ha⟩ ⟨_, hb⟩ ht, fun _ => rfl⟩
  case not =>
    obtain ⟨ha, _⟩ := h
    change Is x (Look.not l.1) (.b (!o.1.toBool)) (.b (!n.1.toBool))
    unfold Look.not
    split
    · rename_i h1
      rw [h1] at ha
      rw [ha.1, ha.2]; exact ⟨rfl, rfl⟩
    · intro hc
      exact ⟨by rw [ha.same hc], fun ht => ha.no hc (by simpa [Val.toBool] using ht),
        fun ht => ha.yes hc (by simpa [Val.toBool] using ht)⟩
  case bagAny =>
    -- `bag.any`
    unfold Looks.bi; dsimp only; split
    · rename_i c added hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      obtain ⟨hc, hg, he⟩ := touched_none hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc
      have same := fun_same hf.1 hg
      have new : ∀ e, e ∈ added → (q.1 () (e, PUnit.unit)).toBool = false := fun e hm => by
        have hi := hf.1 (ls := (.val e, PUnit.unit)) (os := (e, PUnit.unit)) (ns := (e, PUnit.unit)) ⟨⟨rfl, rfl⟩, trivial⟩
        exact Bool.eq_false_iff.2 fun ht => by simpa [(he e hm).2] using hi.yes (he e hm).1 ht
      simp only [Run.bi, h1, h2, Val.items, same, perm_any hp, List.any_append]
      rw [show added.any _ = false from List.any_eq_false.2 fun e hm => by simp [new e hm]]; rfl
    · exact general_sound _ h hf
  case bagAll =>
    -- `bag.all`
    unfold Looks.bi; dsimp only; split
    · rename_i c added hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      obtain ⟨hc, hg, he⟩ := touched_none hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc
      have same := fun_same hf.1 hg
      have new : ∀ e, e ∈ added → (q.1 () (e, PUnit.unit)).toBool = true := fun e hm => by
        have hi := hf.1 (ls := (.val e, PUnit.unit)) (os := (e, PUnit.unit)) (ns := (e, PUnit.unit)) ⟨⟨rfl, rfl⟩, trivial⟩
        exact Bool.not_eq_false _ ▸ fun ht => by simpa [(he e hm).2] using hi.no (he e hm).1 ht
      simp only [Run.bi, h1, h2, Val.items, same, perm_all hp, List.all_append]
      rw [show added.all _ = true from List.all_eq_true.2 new]; rfl
    · exact general_sound _ h hf
  case bagCount =>
    -- `bag.count`
    unfold Looks.bi; dsimp only; split
    · rename_i c added hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      obtain ⟨hc, hg, he⟩ := touched_none hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc
      have same := fun_same hf.1 hg
      have new : ∀ e, e ∈ added → (q.1 () (e, PUnit.unit)).toBool = false := fun e hm => by
        have hi := hf.1 (ls := (.val e, PUnit.unit)) (os := (e, PUnit.unit)) (ns := (e, PUnit.unit)) ⟨⟨rfl, rfl⟩, trivial⟩
        exact Bool.eq_false_iff.2 fun ht => by simpa [(he e hm).2] using hi.yes (he e hm).1 ht
      simp only [Run.bi, h1, h2, Val.items, same, (hp.filter _).length_eq, List.filter_append]
      rw [show added.filter _ = [] from List.filter_eq_nil_iff.2 fun e hm => by simp [new e hm]]; rfl
    · exact general_sound _ h hf
  case bagContains t =>
    -- `bag.contains`
    unfold Looks.bi; dsimp only; split
    · rename_i c added hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      simp only [Which.has_or, Which.has_ors, Bool.or_eq_false_iff, List.any_eq_false, List.mem_map] at hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc.1
      have new : ∀ e, e ∈ added → Val.eqvAt t n.2.1 e = false := fun e hm => Bool.eq_false_iff.2 fun ht =>
        hc.2.2 _ ⟨e, hm, rfl⟩ (meet_sound t ⟨_, h.2.1⟩ (b := .val e) ⟨e, rfl, rfl⟩ ht)
      simp only [Run.bi, h1, h2, Val.items, h.2.1.same hc.2.1, perm_any hp, List.any_append]
      rw [show added.any _ = false from List.any_eq_false.2 fun e hm => by simp [new e hm]]; rfl
    · exact general_sound _ h hf
  case tableGet k _ _ =>
    -- `table.get`
    unfold Looks.bi; dsimp only; split
    · rename_i c rows hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      simp only [Which.has_or, Which.has_ors, Bool.or_eq_false_iff, List.any_eq_false, List.mem_map] at hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc.1
      have hk := hp (fun r => Val.eqvAt k n.2.1 r.1) fun r hm => Bool.eq_false_iff.2 fun ht =>
        hc.2.2 _ ⟨r, hm, rfl⟩ (meet_sound k ⟨_, h.2.1⟩ (b := .val r.1) ⟨r.1, rfl, rfl⟩ ht)
      simp only [Run.bi, h1, h2, Val.rows, h.2.1.same hc.2.1]
      rw [← get_filter os, hk, get_filter ns]
    · exact general_sound _ h hf
  case tableAny =>
    -- `table.any`
    unfold Looks.bi; dsimp only; split
    · rename_i c rows hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      obtain ⟨hc, hg, he⟩ := touched_none hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc
      have same := fun_same hf.1 hg
      have := hp (fun r => (q.1 () (r.1, r.2, PUnit.unit)).toBool) fun r hm => by
        have hi := hf.1 (ls := (.val r.1, .val r.2, PUnit.unit)) (os := (r.1, r.2, PUnit.unit))
          (ns := (r.1, r.2, PUnit.unit)) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
        exact Bool.eq_false_iff.2 fun ht => by simpa [(he r hm).2] using hi.yes (he r hm).1 ht
      simp only [Run.bi, h1, h2, Val.rows, same]
      rw [← any_filter_self _ os, this, any_filter_self]
    · exact general_sound _ h hf
  case tableAll =>
    -- `table.all`
    unfold Looks.bi; dsimp only; split
    · rename_i c rows hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      obtain ⟨hc, hg, he⟩ := touched_none hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc
      have same := fun_same hf.1 hg
      have := hp (fun r => !(q.1 () (r.1, r.2, PUnit.unit)).toBool) fun r hm => by
        have hi := hf.1 (ls := (.val r.1, .val r.2, PUnit.unit)) (os := (r.1, r.2, PUnit.unit))
          (ns := (r.1, r.2, PUnit.unit)) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
        rw [Bool.not_eq_false']
        exact Bool.not_eq_false _ ▸ fun ht => by simpa [(he r hm).2] using hi.no (he r hm).1 ht
      simp only [Run.bi, h1, h2, Val.rows, same]
      rw [← all_filter_not _ os, this, all_filter_not]
    · exact general_sound _ h hf
  case tableCount =>
    -- `table.count`
    unfold Looks.bi; dsimp only; split
    · rename_i c rows hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      obtain ⟨hc, hg, he⟩ := touched_none hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc
      have same := fun_same hf.1 hg
      have := hp (fun r => (q.1 () (r.1, r.2, PUnit.unit)).toBool) fun r hm => by
        have hi := hf.1 (ls := (.val r.1, .val r.2, PUnit.unit)) (os := (r.1, r.2, PUnit.unit))
          (ns := (r.1, r.2, PUnit.unit)) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩
        exact Bool.eq_false_iff.2 fun ht => by simpa [(he r hm).2] using hi.yes (he r hm).1 ht
      simp only [Run.bi, h1, h2, Val.rows, same, this]
    · exact general_sound _ h hf
  case tableFilter =>
    -- `table.filter`
    unfold Looks.bi; dsimp only; split
    · rename_i c rows hl
      have h0 := h.1
      rw [hl] at h0
      intro hc
      simp only [Which.has_or, Bool.or_eq_false_iff] at hc
      obtain ⟨os, ns, h1, h2, hp⟩ := h0 hc.1
      have same := fun_same hf.1 hc.2
      simp only [Run.bi, h1, h2, Val.rows, same]
      exact ⟨_, _, rfl, rfl, fun keep hk => by
        rw [List.filter_filter, List.filter_filter]
        exact hp _ fun r hm => by simp [hk r hm]⟩
    · exact general_sound _ h hf
  all_goals exact general_sound _ h hf

end

/-! ## The whole of a term -/

private theorem changes_join {a b : Look} : (a.join b).changes.has x = (a.changes.has x || b.changes.has x) :=
  Which.has_or

private theorem arm_eq {cs : Ctors} {t : Ty} {bs : Arms Looks cs t} {k : Nat} {fs : Fields} (h : cs.at? k = some fs) :
    Looks.arm l bs k = bs k h (Looks.fill l k fs 0) := by
  unfold Looks.arm
  split
  · rename_i hq
    cases hq.symm.trans h; rfl
  · rename_i hq; rw [h] at hq; cases hq

/-- The arm that is taken is among them. -/
private theorem arms_sound {cs : Ctors} {t : Ty} {bs : Arms Looks cs t} {k : Nat} : ∀ {m : Nat}, k < m →
    (Looks.arms l bs m).changes.has x = false →
    (Looks.arm l bs k).changes.has x = false ∧
      ((Looks.arm l bs k).yes.has x = true → (Looks.arms l bs m).yes.has x = true)
  | m + 1, hk, hc => by
      simp only [Looks.arms, changes_join, Bool.or_eq_false_iff] at hc
      simp only [Looks.arms, Look.join, Look.yes, Which.has_or, Bool.or_eq_true]
      by_cases hkm : k = m
      · subst hkm; exact ⟨hc.1, .inl⟩
      · have hlt : k < m := by omega
        have := arms_sound hlt hc.2
        exact ⟨this.1, fun hy => .inr (this.2 hy)⟩

private theorem part_within {p : Path} (h : ∀ xs, part p x ≠ .con 0 xs) : ∀ {q : Path}, Look.within p q = true →
    part q x = default
  | (k, i) :: q, hq => by
      simp only [Look.within, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
      unfold part
      rcases hq with ⟨rfl, rfl⟩ | hq
      · split
        · rename_i j xs hj
          split
          · rename_i e; rw [beq_iff_eq] at e; subst e; exact absurd hj (h xs)
          · rfl
        · rfl
      · rw [part_within h hq]; rfl

private theorem odd_has {p : Path} : (Which.oneOf [.odd p]).has x = true ↔ ∀ xs, part p x ≠ .con 0 xs := by
  simp only [Which.has, List.any_cons, List.any_nil, Bool.or_false, Need.meets]
  split
  · rename_i xs h; simp only [Bool.false_eq_true, false_iff]; exact fun hn => hn xs h
  · rename_i h; simp only [true_iff]; exact h

/-- The guard adds only the `x` that are odd there, and for those the `case` gives the junk that a part has. -/
private theorem guard_sound {p : Path} (h : (∃ xs, part p x = .con 0 xs) → Is x l o n)
    (junk : (∀ xs, part p x ≠ .con 0 xs) → o = default ∧ n = default) : Is x (l.guard p) o n := by
  by_cases hp : ∃ xs, part p x = .con 0 xs
  · have hi := h hp
    unfold Look.guard
    dsimp only
    split
    · split
      · exact hi
      · intro _; rw [hi.1, hi.2]
    · intro hx
      rw [Which.has_or, Bool.or_eq_false_iff] at hx
      exact hi hx.1
    · exact hi.asAny fun hx => by rw [Which.has_or, Bool.or_eq_false_iff] at hx; exact hx.1
  · have hn : ∀ xs, part p x ≠ .con 0 xs := fun xs e => hp ⟨xs, e⟩
    obtain ⟨rfl, rfl⟩ := junk hn
    have hodd := odd_has.2 hn
    unfold Look.guard
    dsimp only
    split
    · split
      · rename_i hw; exact ⟨(part_within hn hw).symm, (part_within hn hw).symm⟩
      · intro _; rfl
    · intro hx; rw [Which.has_or, hodd, Bool.or_true] at hx; cases hx
    · exact fun _ => rfl

mutual

/-- **What a look says of a term is true**: where it says that `x` can change nothing, the term gives after
what it gave before. -/
theorem look_sound : ∀ {ctx : List Ty} {t : Ty} (e : Term ctx t) {l : Env Looks ctx} {o n : Env Run ctx},
    EnvIs x l o n → Is x (eval e () l) (run e o) (run e n)
  | _, _, .var v, _, _, _, h => h.lookup v
  | _, _, .int _, _, _, _, _ | _, _, .bool _, _, _, _, _ | _, _, .str _, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, .bi f args fs, _, _, _, h => bi_sound f (args_sound args h) (lams_sound fs h)
  | _, _, .con _ _ args, _, _, _, h => ⟨_, _, rfl, rfl, AllAre.list (args_sound args h)⟩
  | _, _, .let_ e body, _, _, _, h => look_sound body ⟨look_sound e h, h⟩
  | _, _, .ite c a b, l, o, n, h => by
      have hc := look_sound c h
      have ha := look_sound a h
      have hb := look_sound b h
      have before : run (.ite c a b) o = if (run c o).toBool then run a o else run b o := rfl
      have after : run (.ite c a b) n = if (run c n).toBool then run a n else run b n := rfl
      rw [before, after]
      change Is x (Domain.ite (V := Looks) (eval c () l) (fun _ => eval a () l) (fun _ => eval b () l)) _ _
      revert hc
      generalize eval c () l = lc
      intro hc
      simp only [Domain.ite]
      split
      · rename_i v
        rw [hc.1, hc.2]; split <;> assumption
      · intro hx
        simp only [Which.has_or, Bool.or_eq_false_iff] at hx
        have hs := hc.same hx.1
        rw [hs]
        by_cases ht : (run c n).toBool = true
        · have hy := hc.yes hx.1 ht
          have ha' : (eval a () l).changes.has x = false := Bool.eq_false_iff.2 fun hq => by
            have := Which.has_and hy hq; rw [hx.2.1] at this; cases this
          simp only [ht, ↓reduceIte]
          exact ⟨ha.same ha', fun hv => by simp [Which.has_and hy (ha.yes ha' hv)],
            fun hv => by simp [Which.has_and hy (ha.no ha' hv)]⟩
        · have ht : (run c n).toBool = false := by simpa using ht
          have hy := hc.no hx.1 ht
          have hb' : (eval b () l).changes.has x = false := Bool.eq_false_iff.2 fun hq => by
            have := Which.has_and hy hq; rw [hx.2.2] at this; cases this
          simp only [ht, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hb.same hb', fun hv => by simp [Which.has_and hy (hb.yes hb' hv)],
            fun hv => by simp [Which.has_and hy (hb.no hb' hv)]⟩
  | _, _, .case (name := nm) (cs := cs) scr bs, l, o, n, h => by
      have hs := look_sound scr h
      change Is x (Domain.case (name := nm) (V := Looks) (eval scr () l) fun k _ hk xs => evalArm bs () l k hk xs)
        (Domain.case (name := nm) (V := Run) (run scr o) fun k _ hk xs => evalArm bs () o k hk xs)
        (Domain.case (name := nm) (V := Run) (run scr n) fun k _ hk xs => evalArm bs () n k hk xs)
      revert hs
      generalize eval scr () l = ls, run scr o = vo, run scr n = vn
      intro hs
      -- one arm, where both are of its constructor
      have one : ∀ {k : Nat} {os ns : List Val}, vo = .con k os → vn = .con k ns → ∀ {fs : Fields} (hk : cs.at? k = some fs),
          Is x (Looks.arm ls (fun k _ hk xs => evalArm bs () l k hk xs) k)
            (Domain.case (name := nm) (V := Run) vo fun k _ hk xs => evalArm bs () o k hk xs)
            (Domain.case (name := nm) (V := Run) vn fun k _ hk xs => evalArm bs () n k hk xs) := by
        rintro k os ns rfl rfl fs hk
        rw [arm_eq hk, run_case hk, run_case hk]
        exact arm_sound bs h hk (.fill fs hs)
      have none_ : ∀ {k : Nat} {xs : List Val} {e : Env Run _}, cs.at? k = none →
          Domain.case (name := nm) (V := Run) (.con k xs) (fun k _ hk xs => evalArm bs () e k hk xs) = (default : Val) := by
        intro k xs e hk
        simp only [Domain.case]
        split
        · rename_i hq; rw [hk] at hq; cases hq
        · rfl
      let bsl : Arms Looks cs _ := fun k _ hk xs => evalArm bs () l k hk xs
      change Is x (match ls.ctor with
        | some k => Looks.arm ls bsl k
        | none => match (generalizing := false) ls, cs.count with
          | .part p, 1 => (Looks.arm ls bsl 0).guard p
          | _, _ => .truth (ls.changes.or (Looks.arms ls bsl cs.count).changes) (Looks.arms ls bsl cs.count).yes .all) _ _
      split
      · rename_i k hk
        obtain ⟨os, ns, h1, h2⟩ := hs.ctor hk
        cases hat : cs.at? k with
        | some fs => exact one h1 h2 hat
        | none =>
          subst h1 h2
          rw [none_ hat, none_ hat]
          unfold Looks.arm
          split
          · rename_i hq; rw [hat] at hq; cases hq
          · exact ⟨rfl, rfl⟩
      · split
        · rename_i p hcount _
          obtain ⟨rfl, rfl⟩ := hs
          refine guard_sound (fun ⟨xs, hxs⟩ => ?_) fun hn => ?_
          · cases hat : cs.at? 0 with
            | some fs => exact one hxs hxs hat
            | none =>
              cases cs with
              | nil => cases hcount
              | cons => cases hat
          · generalize part p x = v at hn
            cases v with
            | con k xs =>
              have hat : cs.at? k = none := by
                cases hq : cs.at? k with
                | none => rfl
                | some fs =>
                  have := Ctors.at?_lt hq
                  have : k = 0 := by omega
                  subst this; exact absurd rfl (hn xs)
              exact ⟨none_ hat, none_ hat⟩
            | _ => exact ⟨rfl, rfl⟩
        intro hx
        simp only [Which.has_or, Bool.or_eq_false_iff] at hx
        have := hs.same hx.1
        subst this
        cases vo with
        | con k xs =>
          cases hat : cs.at? k with
          | some fs =>
            have ha := one rfl rfl hat
            have := arms_sound (Ctors.at?_lt hat) hx.2
            exact ⟨ha.same this.1, fun ht => this.2 (ha.yes this.1 ht), fun _ => rfl⟩
          | none => rw [none_ hat, none_ hat]; exact ⟨rfl, nofun, fun _ => rfl⟩
        | _ => exact ⟨rfl, nofun, fun _ => rfl⟩

theorem args_sound : ∀ {ctx ts : List Ty} (xs : Terms ctx ts) {l : Env Looks ctx} {o n : Env Run ctx},
    EnvIs x l o n → EnvIs x (evalArgs xs () l) (evalArgs xs () o) (evalArgs xs () n)
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .cons e es, _, _, _, h => ⟨look_sound e h, args_sound es h⟩

theorem arm_sound : ∀ {ctx : List Ty} {cs : Ctors} {t : Ty} (bs : Branches ctx cs t) {l : Env Looks ctx}
    {o n : Env Run ctx}, EnvIs x l o n → ∀ {k : Nat} {fs : Fields} (hk : cs.at? k = some fs)
    {l' : Env Looks fs.tys} {o' n' : Env Run fs.tys}, EnvIs x l' o' n' →
    Is x (evalArm bs () l k hk l') (evalArm bs () o k hk o') (evalArm bs () n k hk n')
  | _, _, _, .cons b _, _, _, _, h, 0, _, rfl, _, _, _, h' => look_sound b (h'.appendFields h)
  | _, _, _, .cons _ bs, _, _, _, h, k + 1, _, hk, _, _, _, h' => arm_sound bs h (k := k) hk h'

theorem lams_sound : ∀ {ctx : List Ty} {as : List Arg} (fs : Lams ctx as) {l : Env Looks ctx}
    {o n : Env Run ctx}, EnvIs x l o n → FunsAre x (evalLams fs l) (evalLams fs o) (evalLams fs n)
  | _, _, .nil, _, _, _, _ => trivial
  | _, _, .cons f fs, _, _, _, h => ⟨fun h' => look_sound f (h'.append h), lams_sound fs h⟩

end

end Tazuna.Change
