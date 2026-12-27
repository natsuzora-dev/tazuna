import Tazuna.Smt.Build
import Tazuna.Smt.EncodeRelThm

/-! Reading a question's terms in places. A place is one value of the state or the input that is no record: a variable, or a field
of a record that is one, and a record is read as its fields. `Reads.look` gives any term of the question as a term over places: a
function's body is read where it is called, and a field of a built value is the value built there. What it gives has the term's
value in every model of the question, so a fact read in places may stand for its assertion, and an example found in places is an
example of the question. -/

namespace Tazuna.Smt

/-- Field `j` of constructor `k` of datatype `d`. -/
structure Field where
  d : Nat
  k : Nat
  j : Nat
deriving DecidableEq

/-- The datatypes a question declares and the variables its terms are read in: one for what each field reads as where
another constructor built the value, then the question's own. -/
structure Sorts where
  dts : Array Datatype
  others : Array Field
  vars : Array SmtSort

namespace Sorts
variable (σ : Sorts)

abbrev Has (s : SmtSort) (v : Val) : Prop := Val.InSort σ.dts.toList s v

structure Fits (N : SolverModel) : Prop where
  sorted : WellSorted σ.dts.toList σ.vars.toList N
  other : ∀ i f, σ.others[i]? = some f → N.vars i = N.selOther f.d f.k f.j

/-- The question's model that `N` is, where a body's parameters are `ps`. -/
def source (N : SolverModel) (ps : Nat → Val) : SolverModel :=
  { N with vars := fun n => N.vars (n + σ.others.size), params := ps }

def fields? (d k : Nat) : Option (List SmtSort) := σ.dts[d]?.bind (·.ctors[k]?)

/-- The fields of a datatype with one constructor. -/
def record? (d : Nat) : Option (List SmtSort) := match σ.dts[d]? with
  | some ⟨[fs]⟩ => some fs
  | _ => none

variable {σ}

theorem record?_fields {d : Nat} {fs : List SmtSort} (h : σ.record? d = some fs) : σ.fields? d 0 = some fs := by
  unfold record? at h
  split at h
  · rename_i e; cases h; simp [fields?, e]
  · cases h

theorem has_dt {d : Nat} {v : Val} (h : σ.Has (.dt d) v) :
    ∃ k fs vs, v = .ctor d k vs ∧ σ.fields? d k = some fs ∧ Val.InSorts σ.dts.toList fs vs := by
  cases v with
  | ctor e k vs => obtain ⟨rfl, fs, hf, hv⟩ := h; exact ⟨k, fs, vs, rfl, by simpa [fields?] using hf, hv⟩
  | _ => exact h.elim

theorem has_ctor {d k : Nat} {fs : List SmtSort} {vs : List Val} (hf : σ.fields? d k = some fs)
    (h : Val.InSorts σ.dts.toList fs vs) : σ.Has (.dt d) (.ctor d k vs) :=
  ⟨rfl, fs, by simpa [fields?] using hf, h⟩

theorem has_record {d : Nat} {fs : List SmtSort} (hr : σ.record? d = some fs) {v : Val} (h : σ.Has (.dt d) v) :
    ∃ vs, v = .ctor d 0 vs ∧ Val.InSorts σ.dts.toList fs vs := by
  obtain ⟨k, fs', vs, rfl, hf, hv⟩ := has_dt h
  unfold record? at hr
  split at hr
  · rename_i e
    cases hr
    simp only [fields?, e, Option.bind_some] at hf
    match k, hf with
    | 0, hf => cases hf; exact ⟨vs, rfl, hv⟩
    | k + 1, hf => simp at hf
  · cases hr

theorem has_bool {v : Val} (h : σ.Has .bool v) : ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | _ => exact h.elim

theorem inSorts_length : {fs : List SmtSort} → {vs : List Val} → Val.InSorts σ.dts.toList fs vs → fs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (inSorts_length h.2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem inSorts_get : {fs : List SmtSort} → {vs : List Val} → Val.InSorts σ.dts.toList fs vs → {j : Nat} → {s : SmtSort} →
    fs[j]? = some s → ∃ v, vs[j]? = some v ∧ σ.Has s v
  | _ :: _, v :: _, h, 0, s, hj => by cases hj; exact ⟨v, rfl, h.1⟩
  | _ :: _, _ :: _, h, j + 1, s, hj => inSorts_get h.2 (j := j) (by simpa using hj)
  | [], _, _, _, _, hj => by simp at hj
  | _ :: _, [], h, _, _, _ => h.elim

theorem has_sel {N : SolverModel} {d k j : Nat} {fs : List SmtSort} {s : SmtSort}
    (hf : σ.fields? d k = some fs) (hj : fs[j]? = some s) {v : Val} (h : σ.Has (.dt d) v) (ho : σ.Has s (N.selOther d k j)) :
    σ.Has s (N.sel d k j v) := by
  obtain ⟨k', fs', vs, rfl, hf', hv⟩ := has_dt h
  by_cases hk : k' = k
  · subst hk
    cases hf.symm.trans hf'
    obtain ⟨w, hw, hs⟩ := inSorts_get hv hj
    rw [SolverModel.sel_ctor, hw]; exact hs
  · simp only [SolverModel.sel]
    rw [dite_eq_right fun h => hk h.2.1]; exact ho

/-- A record has the fields of its one constructor. -/
theorem record?_only {d k : Nat} {fs gs : List SmtSort} (h : σ.record? d = some gs) (hf : σ.fields? d k = some fs) :
    k = 0 ∧ fs = gs := by
  unfold record? at h
  split at h
  · rename_i e; cases h
    match k, hf with
    | 0, hf => simp [fields?, e] at hf; exact ⟨rfl, hf.symm⟩
    | k + 1, hf => simp [fields?, e] at hf
  · cases h

theorem Fits.var {N : SolverModel} (hN : σ.Fits N) {n : Nat} {s : SmtSort} (h : σ.vars[n]? = some s) : σ.Has s (N.vars n) :=
  hN.sorted.1 n s (by simpa using h)

end Sorts

mutual
/-- A value of the sort `s`, where one is found by constructors at most `n` deep, those with fewer fields first. -/
def Val.some? (dts : List Datatype) : (n : Nat) → (s : SmtSort) → Option {v // Val.InSort dts s v}
  | _, .int => some ⟨.int 0, trivial⟩
  | _, .bool => some ⟨.bool false, trivial⟩
  | _, .str => some ⟨.str default, trivial⟩
  | 0, .dt _ => none
  | n + 1, .dt d => match h : dts[d]? with
    | none => none
    | some t => ((List.finRange t.ctors.length).mergeSort fun a b => t.ctors[a].length ≤ t.ctors[b].length).findSome? fun (k : Fin _) =>
      (Val.somes? dts n t.ctors[k]).map fun vs => ⟨.ctor d k vs.1, rfl, t.ctors[k], by simp [h], vs.2⟩
termination_by n => (n, 0)
def Val.somes? (dts : List Datatype) (n : Nat) : (fs : List SmtSort) → Option {vs // Val.InSorts dts fs vs}
  | [] => some ⟨[], trivial⟩
  | s :: fs => match Val.some? dts n s, Val.somes? dts n fs with
    | some v, some vs => some ⟨v.1 :: vs.1, v.2, vs.2⟩
    | _, _ => none
termination_by fs => (n, fs.length + 1)
end

/-- The fields of the datatypes `dts` that a value may not have, where their sorts have values. -/
def otherFields (dts : List Datatype) :
    List {p : Field × SmtSort // fieldSort? dts p.1.d p.1.k p.1.j = some p.2 ∧ ∃ v, Val.InSort dts p.2 v} :=
  dts.zipIdx.flatMap fun (t, d) => match t.ctors with
    | [_] => []
    | cs => cs.zipIdx.flatMap fun (fs, k) => fs.zipIdx.filterMap fun (s, j) =>
      if h : fieldSort? dts d k j = some s then (Val.some? dts (dts.length + 1) s).map fun v => ⟨(⟨d, k, j⟩, s), h, v.1, v.2⟩ else none

/-- The sorts of the terms of a question that declares `dts` and `vars`. -/
def Sorts.of (dts : List Datatype) (vars : List SmtSort) : Sorts :=
  let others := otherFields dts
  ⟨dts.toArray, (others.map (·.1.1)).toArray, (others.map (·.1.2) ++ vars).toArray⟩

/-- The model that reads the terms of a question over `Sorts.of` as `M` reads the question. -/
def Sorts.lift (σ : Sorts) (M : SolverModel) : SolverModel :=
  { M with vars := fun n => match σ.others[n]? with
      | some f => M.selOther f.d f.k f.j
      | none => M.vars (n - σ.others.size) }

theorem Sorts.source_lift (σ : Sorts) (M : SolverModel) : σ.source (σ.lift M) M.params = M := by
  simp only [Sorts.source, Sorts.lift]
  congr
  funext n
  simp

theorem Sorts.of_fits {dts : List Datatype} {vars : List SmtSort} {M : SolverModel} (h : WellSorted dts vars M) :
    (Sorts.of dts vars).Fits ((Sorts.of dts vars).lift M) where
  sorted := by
    refine ⟨fun n s hn => ?_, (by simpa [Sorts.of] using h.2 : SelectorSorted (Sorts.of dts vars).dts.toList M)⟩
    simp only [Sorts.of, List.toList_toArray] at hn ⊢
    simp only [Sorts.lift, List.getElem?_toArray, List.size_toArray, List.length_map, List.getElem?_map]
    by_cases hl : n < (otherFields dts).length
    · rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map] at hn
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hn
      simp only [hp, Option.map_some]
      exact h.2 _ _ _ _ p.2.1 p.2.2
    · rw [List.getElem?_append_right (by simpa using hl), List.length_map] at hn
      simp only [List.getElem?_eq_none (Nat.le_of_not_lt hl), Option.map_none]
      exact h.1 _ _ hn
  other i f hf := by simp [Sorts.lift, hf]

/-- What was asked of the terms read so far: a term of the question where its parameters are the terms `as`, or what a
node's value reads as where it is not the node itself. -/
inductive Look where
  | term (as : Array Nat) (i : Nat)
  | node (n : Node)
deriving DecidableEq, Hashable

/-- The parameters `ps` are the terms `as` of `F`. -/
def Args (F : TermTable) (N : SolverModel) (as : Array Nat) (ps : Nat → Val) : Prop :=
  ∀ k (h : k < as.size), ps k = F.den N as[k]

theorem Args.back {F F' : TermTable} {N : SolverModel} {as : Array Nat} {ps : Nat → Val} (hp : Args F' N as ps)
    (h : F.Le F') (has : ∀ j ∈ as.toList, j < F.size) : Args F N as ps := fun k hk =>
  (hp k hk).trans (TermTable.den_le h N (has _ (by simp)))

/-- `t`'s term `i`, where its parameters are the terms `as` of `F`, has the value of `r`. -/
def Says (σ : Sorts) (t F : TermTable) (as : Array Nat) (i r : Nat) : Prop :=
  ∀ N, σ.Fits N → ∀ ps, Args F N as ps → t.den (σ.source N ps) i = F.den N r

/-- The value of the node `n` over `F`. -/
noncomputable def TermTable.nodeDen (F : TermTable) (n : Node) (N : SolverModel) : Val := (n.map fun j N' => F.den N' j).eval N

theorem TermTable.nodeDen_le {F F' : TermTable} (h : F.Le F') {n : Node} (hn : ∀ j ∈ n.kids, j < F.size) (N : SolverModel) :
    F'.nodeDen n N = F.nodeDen n N := by
  rw [nodeDen, nodeDen]
  congr 1
  exact NodeF.map_congr fun j hj => funext fun N' => TermTable.den_le h N' (hn j hj)

theorem TermTable.map_den_le {F F' : TermTable} (h : F.Le F') {xs : List Nat} (hx : ∀ x ∈ xs, x < F.size) (N : SolverModel) :
    xs.map (F'.den N) = xs.map (F.den N) := List.map_congr_left fun x hm => TermTable.den_le h N (hx x hm)

def Look.Answers (σ : Sorts) (t F : TermTable) (q : Look) (r : Nat) : Prop := r < F.size ∧ match q with
  | .term as i => (∀ j ∈ as.toList, j < F.size) ∧ i < t.size ∧ F.sortAt r = t.sortAt i ∧ Says σ t F as i r
  | .node n => (∀ j ∈ n.kids, j < F.size) ∧ F.sortAt r = n.sort ∧ ∀ N, σ.Fits N → F.den N r = F.nodeDen n N

theorem Says.le {σ : Sorts} {t F F' : TermTable} (h : F.Le F') {as : Array Nat} (has : ∀ j ∈ as.toList, j < F.size) {i r : Nat}
    (hr : r < F.size) (hs : Says σ t F as i r) : Says σ t F' as i r := fun N hN ps hp => by
  rw [TermTable.den_le h N hr]
  exact hs N hN ps (hp.back h has)

theorem Look.Answers.le {σ : Sorts} {t F F' : TermTable} (h : F.Le F') {q : Look} {r : Nat} (ha : q.Answers σ t F r) :
    q.Answers σ t F' r := by
  obtain ⟨hr, ha⟩ := ha
  refine ⟨h.lt hr, ?_⟩
  match q, ha with
  | .term as i, ⟨has, hi, hs, hd⟩ =>
    exact ⟨fun j hj => h.lt (has j hj), hi, (TermTable.sortAt_le h hr).trans hs, hd.le h has hr⟩
  | .node n, ⟨hn, hs, hd⟩ =>
    exact ⟨fun j hj => h.lt (hn j hj), (TermTable.sortAt_le h hr).trans hs, fun N hN => by
      rw [TermTable.den_le h N hr, TermTable.nodeDen_le h hn]; exact hd N hN⟩

/-- The terms of `t` read so far: a table of terms over places, each with a value of its sort in every model, and what
was found for each term asked. `older` is what a step's questions share. -/
structure Reads (σ : Sorts) (t : TermTable) where
  tab : TermTable
  good : ∀ i n, tab.get? i = some n → ∀ N, σ.Fits N → σ.Has n.sort (tab.den N i)
  older : IdMemo Look Nat (Look.Answers σ t tab)
  own : IdMemo Look Nat (Look.Answers σ t tab)

/-- The terms read after `S`, and the value found in them. -/
structure Reads.Then {σ : Sorts} {t : TermTable} (S : Reads σ t) (G : Reads σ t → Type) where
  reads : Reads σ t
  le : S.tab.Le reads.tab
  val : G reads

/-- What is found from `S`; none where a term has no sort the question declares. -/
abbrev Reads.Found {σ : Sorts} {t : TermTable} (S : Reads σ t) (G : Reads σ t → Type) := Option (S.Then G)

/-- A term of `S` whose value has `R` in every model. -/
abbrev Is {σ : Sorts} {t : TermTable} (S : Reads σ t) (s : SmtSort) (R : SolverModel → Val → Prop) :=
  {r : TmIn S.tab s // ∀ N, σ.Fits N → R N (r.den N)}

namespace Reads.Found
variable {σ : Sorts} {t : TermTable} {S : Reads σ t} {G H : Reads σ t → Type}

@[inline] def pure (a : G S) : S.Found G := some ⟨S, .refl S.tab, a⟩

@[inline] def bind (x : S.Found G) (k : (S' : Reads σ t) → S.tab.Le S'.tab → G S' → S'.Found H) : S.Found H := match x with
  | none => none
  | some x => match k x.reads x.le x.val with
    | none => none
    | some y => some ⟨y.reads, x.le.trans y.le, y.val⟩

@[inline] def imp {s : SmtSort} {R R' : SolverModel → Val → Prop} (x : S.Found (Is · s R))
    (h : ∀ N v, σ.Fits N → R N v → R' N v) : S.Found (Is · s R') :=
  x.map fun x => ⟨x.reads, x.le, x.val.1, fun N hN => h N _ hN (x.val.2 N hN)⟩

end Reads.Found

namespace Reads
variable {σ : Sorts} {t : TermTable} {s : SmtSort} {S : Reads σ t}

theorem has (x : TmIn S.tab s) {N : SolverModel} (hN : σ.Fits N) : σ.Has s (x.den N) := by
  have := S.good x.id _ (x.get?_id rfl) N hN
  rwa [← TermTable.sortAt_get (x.get?_id rfl), x.sortAt_id] at this

theorem isBool (x : TmIn S.tab .bool) {N : SolverModel} (hN : σ.Fits N) : ∃ b, x.den N = .bool b := Sorts.has_bool (has x hN)

theorem op_has {κ : Type} {n : NodeF κ} (h : n.isOp = true) (f : κ → SolverModel → Val) (N : SolverModel) :
    σ.Has n.sort ((n.map f).eval N) := by
  cases n with
  | lit l => cases l <;> trivial
  | _ => trivial

variable (S)

/-- The reads with the term that `f` builds of operators. The table is `f`'s alone while it builds, so it grows in place. -/
@[inline] def grow {R : SolverModel → Val → Prop} (f : (T : TermTable) → S.tab.Le T → Build T (TmIn · s)) (ho : ∀ T h, (f T h).Ops)
    (hw : ∀ T h N, σ.Fits N → R N ((f T h).den N)) : S.Found (Is · s R) :=
  match S, f, ho, hw with
  | ⟨tab, good, older, own⟩, f, ho, hw =>
    let r := f tab (.refl tab)
    some ⟨⟨r.tab, fun i n h N hN => (ho _ _ i n h).elim
        (fun h' => by rw [TermTable.den_le r.le N (TermTable.get?_lt h')]; exact good i n h' N hN)
        (fun h' => by rw [TermTable.den_get h]; exact op_has h' _ N),
      older.weaken fun _ _ => .le r.le, own.weaken fun _ _ => .le r.le⟩, r.le, r.val, hw _ _⟩

/-- The reads with the node `n`, where its value has its sort. -/
@[inline] def add {R : SolverModel → Val → Prop} (n : Node) (h : Seg.Fits S.tab.get? S.tab.size n) (hs : n.sort = s)
    (hw : ∀ N, σ.Fits N → R N (S.tab.nodeDen n N)) (hg : ∀ N, σ.Fits N → σ.Has n.sort (S.tab.nodeDen n N)) : S.Found (Is · s R) :=
  match S, h, hw, hg with
  | ⟨tab, good, older, own⟩, h, hw, hg =>
    let r := tab.mk n h
    have hr := r.2
    have hd N : r.1.1.den N r.1.2 = tab.nodeDen n N := by
      rw [TermTable.den_get hr.2]; exact TermTable.nodeDen_le hr.1 h.below N
    some ⟨⟨r.1.1, fun i m hm N hN => (TermTable.mk_get hm).elim
        (fun h' => by rw [TermTable.den_le hr.1 N (TermTable.get?_lt h')]; exact good i m h' N hN)
        (fun e => by
          have hi : r.1.1.den N i = r.1.1.den N r.1.2 := by rw [TermTable.den_get hm, TermTable.den_get hr.2, e]
          rw [hi, hd N, e]; exact hg N hN),
      older.weaken fun _ _ => .le hr.1, own.weaken fun _ _ => .le hr.1⟩, hr.1,
      ⟨r.1.2, TermTable.get?_lt hr.2, (TermTable.sortAt_get hr.2).trans hs⟩, fun N hN => by
        show R N (r.1.1.den N r.1.2); rw [hd]; exact hw N hN⟩

/-- What `make` finds, or what was found when the same was asked before. -/
@[inline] def once (q : Look) (make : Unit → S.Found fun S' => {r : Nat // q.Answers σ t S'.tab r}) :
    S.Found fun S' => {r : Nat // q.Answers σ t S'.tab r} :=
  match S.own.find? q with
  | some r => .pure r
  | none => match S.older.find? q with
    | some r => .pure r
    | none => (make ()).bind fun ⟨tab, good, older, own⟩ _ r => some ⟨⟨tab, good, older, own.set q r.1 r.2⟩, .refl tab, r⟩

variable {S}

def lit (b : Bool) : S.Found (Is · .bool fun _ v => v = .bool b) :=
  S.grow (fun _ _ => G.lit b) (fun _ _ => G.lit_ops b) fun _ _ N _ => G.lit_den b N

def not (a : TmIn S.tab .bool) : S.Found (Is · .bool fun N v => v = .bool !(a.den N).toBool) :=
  match hn : a.node with
  | .not b =>
    have hk := TmIn.not_kid hn
    let b : TmIn S.tab .bool := ⟨b, hk.1⟩
    .pure ⟨b, fun N hN => by
      obtain ⟨p, hp⟩ := isBool b hN
      show _ = Val.bool _
      rw [show a.den N = .bool !(b.den N).toBool from hk.2.2 N, hp]; cases p <;> rfl⟩
  | _ => S.grow (fun _ h => G.not (a.lift h)) (fun _ _ => G.not_ops _) fun _ _ N _ => by rw [G.not_den, TmIn.den_lift]

def and (a b : TmIn S.tab .bool) : S.Found (Is · .bool fun N v => v = .bool ((a.den N).toBool && (b.den N).toBool)) :=
  S.grow (fun _ h => G.and (a.lift h) (b.lift h)) (fun _ _ => G.and_ops _ _) fun _ _ N hN => by
    obtain ⟨⟨p, hp⟩, q, hq⟩ := isBool a hN, isBool b hN
    rw [hp, hq]; exact (G.and_den _ _ N).2 ((TmIn.den_lift ..).trans hp) fun _ => (TmIn.den_lift ..).trans hq

def or (a b : TmIn S.tab .bool) : S.Found (Is · .bool fun N v => v = .bool ((a.den N).toBool || (b.den N).toBool)) :=
  S.grow (fun _ h => G.or (a.lift h) (b.lift h)) (fun _ _ => G.or_ops _ _) fun _ _ N hN => by
    obtain ⟨⟨p, hp⟩, q, hq⟩ := isBool a hN, isBool b hN
    rw [hp, hq]; exact (G.or_den _ _ N).2 ((TmIn.den_lift ..).trans hp) fun _ => (TmIn.den_lift ..).trans hq

theorem lit?_den {x : TmIn S.tab .bool} {b : Bool} (h : x.lit? = some (.bool b)) (N : SolverModel) : x.den N = .bool b :=
  x.den_lit h N

/-- A choice; between booleans, where an arm is a literal, it is an `and` or an `or`. -/
def ite (c : TmIn S.tab .bool) (a b : TmIn S.tab s) :
    S.Found (Is · s fun N v => v = if (c.den N).toBool then a.den N else b.den N) :=
  let node (_ : Unit) : S.Found (Is · s fun N v => v = if (c.den N).toBool then a.den N else b.den N) :=
    S.add (.ite s c.id a.id b.id) (TermTable.fits_of (by
      simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, c.id_lt, c.sortAt_id, a.id_lt, a.sortAt_id, b.id_lt, b.sortAt_id]))
      rfl (fun _ _ => rfl) fun N hN => by
        show σ.Has s (if (c.den N).toBool then a.den N else b.den N)
        split <;> first | exact has a hN | exact has b hN
  if h : a.id = b.id then .pure ⟨a, fun N _ => by
    show _ = (if _ then _ else _)
    rw [show b.den N = a.den N by simp [TmIn.den, h], ite_self]⟩
  else match hc : c.lit? with
  | some (.bool true) => .pure ⟨a, fun N _ => by show _ = (if _ then _ else _); rw [lit?_den hc]; rfl⟩
  | some (.bool false) => .pure ⟨b, fun N _ => by show _ = (if _ then _ else _); rw [lit?_den hc]; rfl⟩
  | _ => match s, a, b, node with
    | .bool, a, b, node =>
      have h N (hN : σ.Fits N) := And.intro (isBool c hN) (And.intro (isBool a hN) (isBool b hN))
      match ha : a.lit?, hb : b.lit? with
      | some (.bool true), _ => (or c b).imp fun N _ hN e => e.trans <| by
          obtain ⟨⟨p, hp⟩, -, q, hq⟩ := h N hN; rw [lit?_den ha, hp, hq]; cases p <;> rfl
      | _, some (.bool false) => (and c a).imp fun N _ hN e => e.trans <| by
          obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, -⟩ := h N hN; rw [lit?_den hb, hp, hq]; cases p <;> cases q <;> rfl
      | some (.bool false), _ => (not c).bind fun _ h1 n => (and n.1 (b.lift h1)).imp fun N _ hN e => e.trans <| by
          obtain ⟨⟨p, hp⟩, -, q, hq⟩ := h N hN
          rw [show n.1.den N = _ from n.2 N hN, TmIn.den_lift, lit?_den ha, hp, hq]; cases p <;> cases q <;> rfl
      | _, some (.bool true) => (not c).bind fun _ h1 n => (or n.1 (a.lift h1)).imp fun N _ hN e => e.trans <| by
          obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, -⟩ := h N hN
          rw [show n.1.den N = _ from n.2 N hN, TmIn.den_lift, lit?_den hb, hp, hq]; cases p <;> cases q <;> rfl
      | _, _ => node ()
    | _, _, _, node => node ()

/-- The value that constructor `k` of `d` builds of the terms `as`. -/
def ctor {d k : Nat} {fs : List SmtSort} (as : Array Nat) (h : ∀ a ∈ as.toList, a < S.tab.size) (hf : σ.fields? d k = some fs)
    (hs : as.toList.map S.tab.sortAt = fs) : S.Found (Is · (.dt d) fun N v => v = .ctor d k (as.toList.map (S.tab.den N))) :=
  have e N : S.tab.nodeDen (.ctor d k as) N = .ctor d k (as.toList.map (S.tab.den N)) := by
    simp [TermTable.nodeDen, NodeF.map, NodeF.eval, Function.comp_def]
  S.add (.ctor d k as) (TermTable.fits_of fun p hp =>
    ⟨h _ (List.of_mem_zip hp).1, fun s hs => by have := (List.of_mem_zip hp).2; simp [NodeF.kidSorts, hs] at this⟩) rfl (fun N _ => e N) fun N hN => e N ▸
    Sorts.has_ctor hf (by
      have (xs : List Nat) (hx : ∀ x ∈ xs, x < S.tab.size) :
          Val.InSorts σ.dts.toList (xs.map S.tab.sortAt) (xs.map (S.tab.den N)) := by
        induction xs with
        | nil => trivial
        | cons x xs ih => exact ⟨has ⟨x, hx x (.head _), rfl⟩ hN, ih fun y hy => hx y (.tail _ hy)⟩
      exact hs ▸ this as.toList h)

def selNode {d : Nat} (x : TmIn S.tab (.dt d)) (k j : Nat) (h : ∀ N, σ.Fits N → σ.Has s (N.sel d k j (x.den N))) :
    S.Found (Is · s fun N v => v = N.sel d k j (x.den N)) :=
  S.add (.sel s d k j x.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, x.id_lt, x.sortAt_id]))
    rfl (fun _ _ => rfl) h

theorem record_sel {d j : Nat} {fs : List SmtSort} (x : TmIn S.tab (.dt d)) (hr : σ.record? d = some fs) (hj : fs[j]? = some s)
    (N : SolverModel) (hN : σ.Fits N) : σ.Has s (N.sel d 0 j (x.den N)) := by
  obtain ⟨vs, e, hv⟩ := Sorts.has_record hr (has x hN)
  obtain ⟨w, hw, h⟩ := Sorts.inSorts_get hv hj
  rw [e, SolverModel.sel_ctor, hw]; exact h

theorem sel_fields {N : SolverModel} {d : Nat} {vs : List Val} :
    (List.range' 0 vs.length).map (fun i => N.sel d 0 i (.ctor d 0 vs)) = vs := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
  exact N.sel_self h2

mutual
/-- The value `x`, where it is a record as what its fields are, `n` records deep: so it is one thing whether it is read whole or by
its fields. -/
def parts (n : Nat) {S : Reads σ t} {s : SmtSort} (x : TmIn S.tab s) : S.Found (Is · s fun N v => v = x.den N) :=
  match n, s, x with
  | n + 1, .dt d, x => match hr : σ.record? d with
    | some fs => (partsFrom n x hr 0 fs fun i => by rw [Nat.zero_add]).bind fun _ _ rs =>
      (ctor rs.1.toArray (by simpa using rs.2.1) (Sorts.record?_fields hr) (by simpa using rs.2.2.1)).imp fun N _ hN e => e.trans <| by
        obtain ⟨vs, e, hv⟩ := Sorts.has_record hr (has x hN)
        rw [List.toList_toArray, rs.2.2.2 N hN, e, Sorts.inSorts_length hv, sel_fields]
    | none => .pure ⟨x, fun _ _ => rfl⟩
  | _, _, x => .pure ⟨x, fun _ _ => rfl⟩
termination_by (n, 0)

/-- Fields `j`, `j + 1`, … of the record `x`, as `parts` gives each. -/
def partsFrom (n : Nat) {S : Reads σ t} {d : Nat} {fs : List SmtSort} (x : TmIn S.tab (.dt d)) (hr : σ.record? d = some fs) (j : Nat) :
    (rest : List SmtSort) → (∀ i, rest[i]? = fs[j + i]?) → S.Found fun S' => {rs : List Nat // (∀ r ∈ rs, r < S'.tab.size) ∧
      rs.map S'.tab.sortAt = rest ∧ ∀ N, σ.Fits N → rs.map (S'.tab.den N) = (List.range' j rest.length).map fun i => N.sel d 0 i (x.den N)}
  | [], _ => .pure ⟨[], nofun, rfl, fun _ _ => rfl⟩
  | s :: rest, h' =>
    (selNode x 0 j (record_sel x hr ((h' 0).symm.trans (List.getElem?_cons_zero ..)))).bind fun _ h1 y =>
    (parts n y.1).bind fun _ h2 z =>
    (partsFrom n (x.lift (h1.trans h2)) hr (j + 1) rest fun i => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← h' (i + 1), List.getElem?_cons_succ]).bind fun _ h3 zs =>
    .pure ⟨z.1.id :: zs.1, List.forall_mem_cons.2 ⟨h3.lt z.1.id_lt, zs.2.1⟩,
      by rw [List.map_cons, zs.2.2.1, TermTable.sortAt_le h3 z.1.id_lt, z.1.sortAt_id],
      fun N hN => by
        rw [List.map_cons, zs.2.2.2 N hN, TermTable.den_le h3 N z.1.id_lt, List.length_cons, List.range'_succ, List.map_cons]
        exact congr (congrArg _ ((z.2 N hN).trans (y.2 N hN))) (by simp only [TmIn.den_lift])⟩
termination_by rest => (n, 1 + rest.length)
end

/-- The variable `n`. -/
def var (s : SmtSort) (n : Nat) (hs : σ.vars[n]? = some s) : S.Found (Is · s fun N v => v = N.vars n) :=
  (once S (.node (.var s n)) fun _ =>
    (S.add (s := s) (R := fun N v => v = N.vars n) (.var s n) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids])) rfl (fun _ _ => rfl)
      fun _ hN => hN.var hs).bind fun _ _ x => (parts σ.dts.size x.1).bind fun _ _ r =>
    .pure ⟨r.1.id, r.1.id_lt, by simp [NodeF.kids], r.1.sortAt_id, fun N hN => (r.2 N hN).trans (x.2 N hN)⟩).bind fun _ _ r =>
  .pure ⟨⟨r.1, r.2.1, r.2.2.2.1⟩, fun N hN => r.2.2.2.2 N hN⟩

/-- What a field reads as where another constructor built the value. -/
def other (f : Field) (s : SmtSort) : S.Found (Is · s fun N v => v = N.selOther f.d f.k f.j) :=
  match hi : σ.others.findIdx? (· == f) with
  | none => none
  | some i => if hs : σ.vars[i]? = some s then
      have h N (hN : σ.Fits N) : N.vars i = N.selOther f.d f.k f.j := by
        obtain ⟨hl, he, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
        exact hN.other i f (by rw [Array.getElem?_eq_getElem hl, eq_of_beq he])
      (var s i hs).imp fun N _ hN e => e.trans (h N hN)
    else none

/-- What `f` finds of each arm of the choice `x`, chosen between, once for the node `n` that asks it of `x`. -/
@[inline] def arms {s' : SmtSort} {R : SolverModel → Val → Val → Prop} (x : TmIn S.tab s) {s₀ : SmtSort} {c p q : Nat}
    (hn : x.node = .ite s₀ c p q) (n : Node) (hs : n.sort = s') (hk : ∀ j ∈ n.kids, j < S.tab.size)
    (hR : ∀ N v, v = S.tab.nodeDen n N ↔ R N (x.den N) v)
    (f : {S' : Reads σ t} → S.tab.Le S'.tab → (y : TmIn S'.tab s) → y.id < x.id → S'.Found (Is · s' fun N => R N (y.den N))) :
    S.Found (Is · s' fun N => R N (x.den N)) :=
  have hx := TmIn.ite_kids hn
  let c : TmIn S.tab .bool := ⟨c, hx.1.1⟩
  let p : TmIn S.tab s := ⟨p, hx.1.2.1⟩
  let q : TmIn S.tab s := ⟨q, hx.1.2.2⟩
  (once S (.node n) fun _ => (f (.refl _) p hx.2.1.2.1).bind fun _ h1 p' => (f h1 (q.lift h1) hx.2.1.2.2).bind fun _ h2 q' =>
    (ite (c.lift (h1.trans h2)) (p'.1.lift h2) q'.1).bind fun _ h3 r =>
    have h := h1.trans (h2.trans h3)
    .pure ⟨r.1.id, r.1.id_lt, fun j hj => h.lt (hk j hj), r.1.sortAt_id.trans hs.symm, fun N hN => by
      rw [TermTable.nodeDen_le h hk]
      refine (r.2 N hN).trans ((hR N _).2 ?_)
      have hp := p'.2 N hN
      have hq := q'.2 N hN
      rw [show x.den N = _ from hx.2.2 N, TmIn.den_lift, TmIn.den_lift]
      show R N (if (c.den N).toBool then p.den N else q.den N) (if (c.den N).toBool then _ else _)
      split
      · exact hp
      · exact (TmIn.den_lift q h1 N) ▸ hq⟩).bind fun _ h r => .pure ⟨⟨r.1, r.2.1, r.2.2.2.1.trans hs⟩, fun N hN =>
    (hR N _).1 ((r.2.2.2.2 N hN).trans (TermTable.nodeDen_le h hk N))⟩

theorem den_ctor {d k : Nat} {as : Array Nat} {e : Nat} {x : TmIn S.tab (.dt d)} (hn : x.node = .ctor e k as) :
    e = d ∧ ∀ N, x.den N = .ctor d k (as.toList.map (S.tab.den N)) := by
  have hg := x.get?_id hn
  have he : e = d := by have := (TermTable.sortAt_get hg).symm.trans x.sortAt_id; cases this; rfl
  exact ⟨he, fun N => by rw [TmIn.den, TermTable.den_get hg, he]; simp [NodeF.map, NodeF.eval]⟩

def is {S : Reads σ t} {d : Nat} (x : TmIn S.tab (.dt d)) (k : Nat) : S.Found (Is · .bool fun N v => v = .bool ((x.den N).is d k)) :=
  match hn : x.node with
  | .ctor e k' as => (lit (k' == k)).imp fun N _ _ e => e.trans <| by rw [(den_ctor hn).2 N]; simp [Val.is]
  | .ite .. => arms (R := fun _ u v => v = .bool (u.is d k)) x hn (.is d k x.id) rfl (by simp [NodeF.kids, x.id_lt]) (fun _ _ => .rfl)
      fun _ y _ => is y k
  | _ => match hr : σ.record? d with
    | some _ => (lit (0 == k)).imp fun N _ hN e => e.trans <| by
        obtain ⟨vs, e, -⟩ := Sorts.has_record hr (has x hN)
        rw [e]; simp [Val.is]
    | none => S.add (.is d k x.id) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, x.id_lt, x.sortAt_id]))
        rfl (fun _ _ => rfl) fun _ _ => trivial
termination_by x.id

/-- Field `j` of the value `x`: the one it was built with, and another term where another constructor built it. -/
def field {S : Reads σ t} {d : Nat} (x : TmIn S.tab (.dt d)) (k j : Nat) {fs : List SmtSort}
    (hf : σ.fields? d k = some fs) (hj : fs[j]? = some s) : S.Found (Is · s fun N v => v = N.sel d k j (x.den N)) :=
  match hn : x.node with
  | .ctor e k' as =>
    have he := den_ctor hn
    if hk : k' = k then
      if h : j < as.size then
        if hs : S.tab.sortAt as[j] = s then
          .pure ⟨⟨as[j], Nat.lt_trans (TermTable.below (x.get?_id hn) (by simp [NodeF.kids])) x.id_lt, hs⟩, fun N _ => by
            subst hk
            exact (by rw [SolverModel.sel_self (h := by simpa using h)]; simp [TmIn.den] : _ = N.sel d k' j (.ctor d k' _)).trans
              (congrArg _ (he.2 N).symm)⟩
        else none
      else none
    else (other ⟨d, k, j⟩ s).imp fun N _ _ e => e.trans <| by rw [he.2 N, SolverModel.sel, dite_eq_right fun h => hk h.2.1]
  | .ite .. => arms (R := fun N u v => v = N.sel d k j u) x hn (.sel s d k j x.id) rfl (by simp [NodeF.kids, x.id_lt]) (fun _ _ => .rfl)
      fun _ y _ => field y k j hf hj
  | _ => match hr : σ.record? d with
    | some gs => selNode x k j (by obtain ⟨rfl, rfl⟩ := Sorts.record?_only hr hf; exact record_sel x hr hj)
    | none => (other ⟨d, k, j⟩ s).bind fun _ h1 o =>
      (selNode (x.lift h1) k j fun N hN => Sorts.has_sel hf hj (has _ hN) (by have := has o.1 hN; rwa [o.2 N hN] at this)).bind fun _ h2 y =>
      (is (x.lift (h1.trans h2)) k).bind fun _ h3 c =>
      (ite c.1 (y.1.lift h3) (o.1.lift (h2.trans h3))).imp fun N _ hN e => e.trans <| by
        obtain ⟨k', _, vs, e, -, -⟩ := Sorts.has_dt (has x hN)
        simp only [c.2 N hN, TmIn.den_lift, y.2 N hN, o.2 N hN, e]
        by_cases hk : k' = k
        · simp [hk, Val.is, Val.toBool]
        · simp only [SolverModel.sel]; rw [dite_eq_right fun h => hk h.2.1]; simp [hk, Val.is, Val.toBool]
termination_by x.id

theorem lit?_node {x : TmIn S.tab s} {l : Lit} (h : x.node = .lit l) : x.lit? = some l := by
  rw [TmIn.lit?, TermTable.litAt?, x.get?_id h]; rfl

/-- `eq` where neither side is a choice between built values. -/
def eqNode (a b : TmIn S.tab s) : S.Found (Is · .bool fun N v => v = .bool (a.den N == b.den N)) :=
  S.grow (fun _ h => G.eq (a.lift h) (b.lift h)) (fun _ _ => G.node_ops rfl) fun _ _ N _ => by rw [G.eq_den, TmIn.den_lift, TmIn.den_lift]

mutual
/-- Whether two values are equal: field by field between records, `n` records deep, and decided where both are built. -/
def eq (n : Nat) {S : Reads σ t} {s : SmtSort} (a b : TmIn S.tab s) : S.Found (Is · .bool fun N v => v = .bool (a.den N == b.den N)) :=
  if hi : a.id = b.id then (lit true).imp fun N _ _ e => e.trans <| by simp [TmIn.den, hi]
  else match ha : a.node, hb : b.node with
  | .lit x, .lit y => (lit (x.val == y.val)).imp fun N _ _ e => e.trans <| by simp only [a.den_lit (lit?_node ha), b.den_lit (lit?_node hb)]
  | .ite .., .lit _ | .ite .., .ctor .. =>
    arms (R := fun N u v => v = .bool (u == b.den N)) a ha (.eq s a.id b.id) rfl (by simp [NodeF.kids, a.id_lt, b.id_lt]) (fun _ _ => .rfl)
      fun h y _ => (eq n y (b.lift h)).imp fun _ _ _ e => e.trans <| by rw [TmIn.den_lift]
  | .lit _, .ite .. | .ctor .., .ite .. =>
    arms (R := fun N u v => v = .bool (a.den N == u)) b hb (.eq s a.id b.id) rfl (by simp [NodeF.kids, a.id_lt, b.id_lt]) (fun _ _ => .rfl)
      fun h y _ => (eq n (a.lift h) y).imp fun _ _ _ e => e.trans <| by rw [TmIn.den_lift]
  | .ctor d k xs, .ctor e k' ys => match s, a, b, ha, hb, hi with
    | .dt _, a, b, ha, hb, hi =>
      have ea := den_ctor ha
      have eb := den_ctor hb
      have ka x (hx : x ∈ xs.toList) : x < a.id := TermTable.below (a.get?_id ha) (by simpa [NodeF.kids] using hx)
      have kb y (hy : y ∈ ys.toList) : y < b.id := TermTable.below (b.get?_id hb) (by simpa [NodeF.kids] using hy)
      if hk : k = k' then
        (eqArgs n (a.id + b.id) xs.toList ys.toList (fun x hx => Nat.lt_trans (ka x hx) a.id_lt)
          (fun y hy => Nat.lt_trans (kb y hy) b.id_lt) fun x hx y hy => Nat.add_lt_add (ka x hx) (kb y hy)).imp fun N _ _ e => e.trans <| by
          simp only [ea.2 N, eb.2 N, hk, Val.ctor_beq]
      else (lit false).imp fun N _ _ e => e.trans <| by
          simp only [ea.2 N, eb.2 N]
          exact congrArg _ (Bool.eq_false_iff.2 fun h => hk (Val.ctor.inj (eq_of_beq h)).2.1).symm
    | .int, a, _, ha, _, _ | .bool, a, _, ha, _, _ | .str, a, _, ha, _, _ =>
      absurd ((TermTable.sortAt_get (a.get?_id ha)).symm.trans a.sortAt_id) nofun
  | _, _ => match n, s, a, b with
    | n + 1, .dt d, a, b => match hr : σ.record? d with
      | some fs => (eqFields n a b (Sorts.record?_fields hr) 0 fs fun i => by rw [Nat.zero_add]).imp fun N _ hN e => e.trans <| by
          obtain ⟨us, eu, hu⟩ := Sorts.has_record hr (has a hN)
          obtain ⟨vs, ev, hv⟩ := Sorts.has_record hr (has b hN)
          simp only [eu, ev, Val.ctor_beq]
          congr 2
          · rw [Sorts.inSorts_length hu, sel_fields]
          · rw [Sorts.inSorts_length hv, sel_fields]
      | none => eqNode a b
    | _, _, a, b => eqNode a b
termination_by (2 * n, a.id + b.id, 1, 0)

/-- Whether fields `j`, `j + 1`, … of two records are equal. -/
def eqFields (n : Nat) {S : Reads σ t} {d : Nat} {fs : List SmtSort} (a b : TmIn S.tab (.dt d)) (hf : σ.fields? d 0 = some fs)
    (j : Nat) : (rest : List SmtSort) → (∀ i, rest[i]? = fs[j + i]?) → S.Found (Is · .bool fun N v => v =
      .bool ((List.range' j rest.length).map (fun i => N.sel d 0 i (a.den N)) ==
        (List.range' j rest.length).map (fun i => N.sel d 0 i (b.den N))))
  | [], _ => lit true
  | s :: rest, h' =>
    have hj := (h' 0).symm.trans (List.getElem?_cons_zero ..)
    (field a 0 j hf hj).bind fun _ h1 x => (field (b.lift h1) 0 j hf hj).bind fun _ h2 y =>
    (eq n (x.1.lift h2) y.1).bind fun _ h3 p =>
    have h := h1.trans (h2.trans h3)
    (eqFields n (a.lift h) (b.lift h) hf (j + 1) rest fun i => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← h' (i + 1), List.getElem?_cons_succ]).bind fun _ h4 q =>
    (and (p.1.lift h4) q.1).imp fun N _ hN e => e.trans <| by
      simp only [p.2 N hN, q.2 N hN, x.2 N hN, y.2 N hN, TmIn.den_lift, List.length_cons, List.range'_succ, List.map_cons]
      rfl
termination_by rest => (2 * n + 1, 0, 0, rest.length)

/-- Whether the terms of two lists are equal one by one. -/
def eqArgs (n m : Nat) {S : Reads σ t} : (xs ys : List Nat) → (∀ x ∈ xs, x < S.tab.size) → (∀ y ∈ ys, y < S.tab.size) →
    (∀ x ∈ xs, ∀ y ∈ ys, x + y < m) →
    S.Found (Is · .bool fun N v => v = .bool (xs.map (S.tab.den N) == ys.map (S.tab.den N)))
  | [], [], _, _, _ => lit true
  | x :: xs, y :: ys, hx, hy, hm =>
    if hs : S.tab.sortAt y = S.tab.sortAt x then
      have := hm x (.head _) y (.head _)
      let a : TmIn S.tab (S.tab.sortAt x) := ⟨x, hx x (.head _), rfl⟩
      let b : TmIn S.tab (S.tab.sortAt x) := ⟨y, hy y (.head _), hs⟩
      (eq n a b).bind fun _ h1 p =>
      (eqArgs n m xs ys (fun x hm => h1.lt (hx x (.tail _ hm))) (fun y hm => h1.lt (hy y (.tail _ hm)))
        fun x hx y hy => hm x (.tail _ hx) y (.tail _ hy)).bind fun _ h2 q =>
      (and (p.1.lift h2) q.1).imp fun N _ hN e => e.trans <| by
        simp only [TmIn.den_lift, p.2 N hN, q.2 N hN, TermTable.map_den_le h1 fun x hm => hx x (.tail _ hm),
          TermTable.map_den_le h1 fun y hm => hy y (.tail _ hm)]
        rfl
    else none
  | [], _ :: _, _, _, _ | _ :: _, [], _, _, _ => none
termination_by xs => (2 * n, m, 0, xs.length)
end

/-- The node `n` as it reads over places; none where its sort is not declared, and for a node that is not of its children. -/
def put (n : Node) (h : Seg.Fits S.tab.get? S.tab.size n) : S.Found (Is · n.sort fun N v => v = S.tab.nodeDen n N) :=
  have kid {a s} (hm : (a, some s) ∈ n.wants) : (⟨a⟩ : Tm s).Valid S.tab := ⟨h.below a (NodeF.mem_wants hm), by
    obtain ⟨m, hm, e⟩ := h.typed _ hm _ rfl
    rw [TermTable.sortAt_get hm, e]⟩
  match n, h, @kid with
  | .not a, _, kid => not ⟨a, kid (.head _)⟩
  | .and a b, _, kid => and ⟨a, kid (.head _)⟩ ⟨b, kid (.tail _ (.head _))⟩
  | .or a b, _, kid => or ⟨a, kid (.head _)⟩ ⟨b, kid (.tail _ (.head _))⟩
  | .ite s c a b, _, kid => ite ⟨c, kid (.head _)⟩ ⟨a, kid (.tail _ (.head _))⟩ ⟨b, kid (.tail _ (.tail _ (.head _)))⟩
  | .eq s a b, _, kid => eq σ.dts.size ⟨a, kid (.head _)⟩ ⟨b, kid (.tail _ (.head _))⟩
  | .is d k a, _, kid => is ⟨a, kid (.head _)⟩ k
  | .sel s d k j a, _, kid => match hf : σ.fields? d k with
    | none => none
    | some fs => if hj : fs[j]? = some s then field ⟨a, kid (.head _)⟩ k j hf hj else none
  | .ctor d k as, h, _ => match hf : σ.fields? d k with
    | none => none
    | some fs => if hs : as.toList.map S.tab.sortAt = fs then
        (ctor as (by simpa [NodeF.kids] using h.below) hf hs).imp fun N _ _ e => e.trans <| by
          simp [TermTable.nodeDen, NodeF.map, NodeF.eval, Function.comp_def]
      else none
  | .lit _, h, _ | .lt .., h, _ | .le .., h, _ | .add .., h, _ | .sub .., h, _ | .mul .., h, _ | .div .., h, _ | .mod .., h, _
  | .len _, h, _ | .cat .., h, _ | .slt .., h, _ => S.add _ h rfl (fun _ _ => rfl) fun N _ => op_has rfl _ N
  | .var .., _, _ | .param .., _, _ | .app .., _, _ | .call .., _, _ => none

/-- A term of `t` has the value of its node over what its children read as. -/
theorem plain_den {F : TermTable} {i : Nat} {n : Node} (hg : t.get? i = some n) (h : n.isPlain = true) {ks : List Nat}
    (hl : ks.length = n.kids.length) {N : SolverModel} {ps : Nat → Val}
    (hk : n.kids.map (t.den (σ.source N ps)) = ks.map (F.den N)) : t.den (σ.source N ps) i = F.nodeDen (n.setKids ks hl) N := by
  have e {κ : Type} {n : NodeF κ} (h : n.isPlain = true) (f : κ → Val) :
      (n.map fun k _ => f k).eval (σ.source N ps) = (n.map fun k _ => f k).eval N := by
    cases n <;> first | rfl | simp [NodeF.map, NodeF.eval, Function.comp_def]; done | cases h
  rw [TermTable.den_get hg, TermTable.nodeDen, NodeF.eval_vals (NodeF.call?_setKids (NodeF.isPlain_call? h) _ hl),
    NodeF.eval_vals (NodeF.isPlain_call? h), e h, NodeF.map_setKids, NodeF.map_eq_setKids]
  congr 1
  exact NodeF.setKids_congr rfl (by simpa [Function.comp_def] using congrArg (List.map fun v (_ : SolverModel) => v) hk) _ _

/-- `rs` are the terms `ks` of `t`, read where the parameters are `as`. -/
abbrev Says.All (σ : Sorts) (t F : TermTable) (as : Array Nat) (ks rs : List Nat) : Prop :=
  (∀ r ∈ rs, r < F.size) ∧ rs.map F.sortAt = ks.map t.sortAt ∧
    ∀ N, σ.Fits N → ∀ ps, Args F N as ps → ks.map (t.den (σ.source N ps)) = rs.map (F.den N)

mutual
/-- `t`'s term `x` in places, where its parameters are the terms `as`. -/
def look {S : Reads σ t} (as : Array Nat) (has : ∀ j ∈ as.toList, j < S.tab.size) {s : SmtSort} (x : TmIn t s) :
    S.Found fun S' => {r : TmIn S'.tab s // Says σ t S'.tab as x.id r.id} :=
  match hn : x.node with
  | .param _ k => if h : k < as.size then
      if hs : S.tab.sortAt as[k] = s then
        .pure ⟨⟨as[k], has _ (by simp), hs⟩, fun N _ ps hp => by rw [TermTable.den_get (x.get?_id hn)]; exact hp k h⟩
      else none
    else none
  | .var _ n => if hs : σ.vars[n + σ.others.size]? = some s then
      (var s _ hs).bind fun _ _ r => .pure ⟨r.1, fun N hN ps _ => by
        rw [TermTable.den_get (x.get?_id hn)]; exact (r.2 N hN).symm⟩
    else none
  | _ => (once S (.term as x.id) fun _ => (lookNode as has x).bind fun _ h r => .pure ⟨r.1.id, r.1.id_lt,
      fun j hj => h.lt (has j hj), x.id_lt, r.1.sortAt_id.trans x.sortAt_id.symm, r.2⟩).bind fun _ _ r =>
      .pure ⟨⟨r.1, r.2.1, r.2.2.2.2.1.trans x.sortAt_id⟩, r.2.2.2.2.2⟩
termination_by (x.id, 2, 0)

def lookNode {S : Reads σ t} (as : Array Nat) (has : ∀ j ∈ as.toList, j < S.tab.size) {s : SmtSort} (x : TmIn t s) :
    S.Found fun S' => {r : TmIn S'.tab s // Says σ t S'.tab as x.id r.id} :=
  match hn : x.node with
  | .call sc b ks =>
    have hg := x.get?_id hn
    have hb := TermTable.below hg (j := b) (by simp [NodeF.kids])
    have hs : t.sortAt b = s := (TermTable.wants_sorts hg (.refl t) (b, some sc)
      (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) _ rfl).trans ((TermTable.sortAt_get hg).symm.trans x.sortAt_id)
    (looks x.id x.id_lt as has ks.toList (fun j hj => TermTable.below hg (by simp [NodeF.kids]; exact .inr (by simpa using hj)))).bind
      fun _ h1 rs =>
    (look rs.1.toArray (fun j hj => rs.2.1 j (by simpa using hj)) (⟨b, Nat.lt_trans hb x.id_lt, hs⟩ : TmIn t s)).bind fun _ h2 r =>
    .pure ⟨r.1, fun N hN ps hp => by
      rw [TermTable.den_get hg]
      have ha := rs.2.2.2 N hN ps ((hp.back h2 fun j hj => h1.lt (has j hj)))
      refine Eq.trans ?_ (r.2 N hN ((σ.source N ps).at (ks.toList.map (t.den (σ.source N ps)))).params fun k hk => ?_)
      · simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map]; rfl
      · have hk' : k < rs.1.length := by simpa using hk
        rw [ha, TermTable.den_le h2 N (rs.2.1 _ (by simp))]; exact SolverModel.at_params _ (by simp [hk'])⟩
  | n => if ho : n.isPlain then
      have hg := x.get?_id hn
      (looks x.id x.id_lt as has n.kids (fun j hj => TermTable.below hg hj)).bind fun S1 h1 rs =>
      have hl : rs.1.length = n.kids.length := by simpa using congrArg List.length rs.2.2.1
      (S1.put (n.setKids rs.1 hl) (TermTable.accepts_fits (TermTable.accepts_setKids (TermTable.wants_sorts hg (.refl t)) hl
        rs.2.1 rs.2.2.1))).bind fun _ h2 r =>
      .pure ⟨r.1.cast ((NodeF.sort_setKids ..).trans ((TermTable.sortAt_get hg).symm.trans x.sortAt_id)), fun N hN ps hp =>
        (plain_den hg ho hl (rs.2.2.2 N hN ps (hp.back h2 fun j hj => h1.lt (has j hj)))).trans (r.2 N hN).symm⟩
    else none
termination_by (x.id, 1, 0)

def looks (i : Nat) (hi : i < t.size) {S : Reads σ t} (as : Array Nat) (has : ∀ j ∈ as.toList, j < S.tab.size) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → S.Found fun S' => {rs : List Nat // Says.All σ t S'.tab as ks rs}
  | [], _ => .pure ⟨[], nofun, rfl, fun _ _ _ _ => rfl⟩
  | k :: ks, h =>
    have hk := h k (.head _)
    (look as has (⟨k, Nat.lt_trans hk hi, rfl⟩ : TmIn t (t.sortAt k))).bind fun _ h1 r =>
    have has' := fun j hj => h1.lt (has j hj)
    (looks i hi as has' ks fun j hj => h j (.tail _ hj)).bind fun _ h2 rs =>
    .pure ⟨r.1.id :: rs.1, List.forall_mem_cons.2 ⟨h2.lt r.1.id_lt, rs.2.1⟩,
      by rw [List.map_cons, List.map_cons, rs.2.2.1, TermTable.sortAt_le h2 r.1.id_lt, r.1.sortAt_id],
      fun N hN ps hp => by rw [List.map_cons, List.map_cons, rs.2.2.2 N hN ps hp, (r.2.le h2 has' r.1.id_lt) N hN ps hp]⟩
termination_by ks => (i, 0, ks.length)
end

end Reads

def Reads.start (σ : Sorts) (t : TermTable) : Reads σ t :=
  ⟨.empty, fun i _ h => absurd (TermTable.get?_lt h) (by simp [TermTable.empty, TermTable.size]), .empty, .empty⟩

end Tazuna.Smt
