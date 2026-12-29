import Tazuna.Smt.EncodeRelThm
import Tazuna.Smt.Order

/-! z3's string theory is slow on most scripts of a realistic spec, though most strings there are only compared, or
put together for an output nobody constrains. So a script holds each string as an integer, its code. -/

namespace Tazuna.Smt

@[reducible] def SmtSort.code : SmtSort → SmtSort
  | .str => .int
  | s => s

def Datatype.code (d : Datatype) : Datatype := ⟨d.ctors.map (·.map SmtSort.code)⟩

def fieldsOf (dts : List Datatype) (d k : Nat) : Option (List SmtSort) := dts[d]?.bind (·.ctors[k]?)

section
variable (dts : List Datatype) (vars : List SmtSort) (lit : String → Option Nat)

/-- The variant of a node whose children are given with their sorts, over the same children; none where the node has
none, whatever its children's are. -/
def NodeF.scode {κ : Type} (pars : List SmtSort) : NodeF (κ × SmtSort) → Option (NodeF κ)
  | .var s n => if vars[n]? = some s then some (.var s.code n) else none
  | .param s i => if pars[i]? = some s then some (.param s.code i) else none
  | .lit (.str x) => (lit x).map fun i => .var .int i
  | .lit (.int n) => some (.lit (.int n))
  | .lit (.bool b) => some (.lit (.bool b))
  | .not a => some (.not a.1)
  | .and a b => some (.and a.1 b.1)
  | .or a b => some (.or a.1 b.1)
  | .ite s c a b => some (.ite s.code c.1 a.1 b.1)
  | .eq s a b => some (.eq s.code a.1 b.1)
  | .lt a b => some (.lt a.1 b.1)
  | .le a b => some (.le a.1 b.1)
  | .add a b => some (.add a.1 b.1)
  | .sub a b => some (.sub a.1 b.1)
  | .mul a b => some (.mul a.1 b.1)
  | .div a b => some (.div a.1 b.1)
  | .mod a b => some (.mod a.1 b.1)
  | .len a => some (.app .len #v[a.1])
  | .cat a b => some (.app .cat #v[a.1, b.1])
  | .slt a b => some (.lt a.1 b.1)
  | .ctor d k as => if fieldsOf dts d k = some (as.toList.map (·.2)) then some (.ctor d k (as.map (·.1))) else none
  | .is d k a => some (.is d k a.1)
  | .sel s d k j a => if fieldSort? dts d k j = some s then some (.sel s.code d k j a.1) else none
  | .app .. => none
  | .call s b as => some (.call s.code b.1 (as.map (·.1)))

variable {dts vars lit}

theorem NodeF.scode_kids {κ : Type} {pars : List SmtSort} {n : NodeF (κ × SmtSort)} {c : NodeF κ}
    (h : NodeF.scode dts vars lit pars n = some c) : c.kids = n.kids.map (·.1) := by
  cases n
  case lit l => cases l <;> simp [scode] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;> rfl
  all_goals simp only [scode] at h
  all_goals (try split at h) <;> simp at h <;> subst h <;> simp [kids, Vector.toList]

theorem NodeF.scode_kidSorts {κ : Type} {pars : List SmtSort} {n : NodeF (κ × SmtSort)} {c : NodeF κ}
    (h : NodeF.scode dts vars lit pars n = some c) : c.kidSorts = n.kidSorts.map (Option.map SmtSort.code) := by
  cases n
  case lit l => cases l <;> simp [scode] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;> rfl
  all_goals simp only [scode] at h
  all_goals (try split at h) <;> simp at h <;> subst h <;> simp [kidSorts, Vector.toList, Function.comp_def]

/-- The variant of a node of `E` over its children's in `Q` fits at the end of `Q`. -/
theorem NodeF.scode_fits {E Q : TermTable} {i : Nat} {n : Node} (hn : E.get? i = some n) {pars : List SmtSort} {c : Node}
    (hc : NodeF.scode dts vars lit pars (n.map fun j => (j, E.sortAt j)) = some c) {cs : List Nat} (hl : cs.length = c.kids.length)
    (hcs : ∀ j ∈ cs, j < Q.size) (hs : cs.map Q.sortAt = n.kids.map fun j => (E.sortAt j).code) :
    Seg.Fits Q.get? Q.size (c.setKids cs hl) := by
  refine TermTable.fits_of fun p hp => ?_
  simp only [NodeF.wants, NodeF.kids_setKids, NodeF.kidSorts_setKids] at hp
  refine ⟨hcs _ (List.of_mem_zip hp).1, fun s hs' => ?_⟩
  have hp' := List.mem_map_of_mem (f := Prod.map Q.sortAt id) hp
  rw [← List.zip_map_left, hs, NodeF.scode_kidSorts hc, NodeF.kidSorts_map, List.zip_map] at hp'
  obtain ⟨q, hq, e⟩ := List.mem_map.1 hp'
  simp only [Prod.map, Prod.mk.injEq, id] at e
  obtain ⟨e1, e2⟩ := e
  rw [← e2] at hs'
  obtain ⟨s0, hs0, rfl⟩ := Option.map_eq_some_iff.1 hs'
  rw [← e1, TermTable.wants_sorts hn (.refl _) q hq s0 hs0]

end

theorem not_lt_empty (s : String) : ¬ s < "" := by
  rw [String.lt_iff]; simp

theorem rank_empty (S : List String) : rank S "" = 0 := by
  simp [rank, not_lt_empty]

def strNum : List Char → Nat
  | [] => 0
  | c :: cs => c.toNat + 1 + 0x110001 * strNum cs

theorem char_toNat_lt (c : Char) : c.toNat < 0x110000 := by
  have := c.valid
  simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at *
  omega

theorem strNum_inj : (a b : List Char) → strNum a = strNum b → a = b
  | [], [], _ => rfl
  | [], c :: cs, h | c :: cs, [], h => by simp only [strNum] at h; omega
  | c :: cs, c' :: cs', h => by
    simp only [strNum] at h
    have hc := char_toNat_lt c
    have hc' := char_toNat_lt c'
    have h1 : c.toNat = c'.toNat := by omega
    rw [Char.toNat_inj.1 h1, strNum_inj cs cs' (by omega)]

theorem rank_nonneg (S : List String) (s : String) : 0 ≤ rank S s := Int.natCast_nonneg _

def codeOf (S : List String) (s : String) : Int := if s ∈ S then rank S s else -1 - strNum s.toList

theorem codeOf_inj {S : List String} {s t : String} (h : codeOf S s = codeOf S t) : s = t := by
  unfold codeOf at h
  split at h <;> split at h
  · exact rank_inj ‹_› ‹_› h
  · have := rank_nonneg S s; omega
  · have := rank_nonneg S t; omega
  · exact String.ext (strNum_inj _ _ (by omega))

theorem val_beq_iff {a b : Val} : Val.beq a b = true ↔ a = b :=
  ⟨Val.eq_of_beq a b, fun h => h ▸ Val.beq_refl a⟩

theorem codeOf_empty {S : List String} (h : "" ∈ S) : codeOf S "" = 0 := by
  simp [codeOf, h, rank_empty]

noncomputable def decOf (S : List String) (n : Int) : String := by
  classical exact if h : ∃ s, codeOf S s = n then Classical.choose h else ""

theorem decOf_codeOf (S : List String) (s : String) : decOf S (codeOf S s) = s := by
  have h : ∃ s', codeOf S s' = codeOf S s := ⟨s, rfl⟩
  unfold decOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact codeOf_inj (Classical.choose_spec h)

section
variable (dts : List Datatype) (c : String → Int)

def wrapS (v : Val) : Val := .ctor 0 0 [v]

mutual
def scodeV : SmtSort → Val → Val
  | .str, .str s => .int (c s.1)
  | .str, .int n => wrapS (.int n)
  | .str, .bool b => wrapS (.bool b)
  | .str, .ctor e k vs => wrapS (.ctor e k vs)
  | .dt _, .ctor e k vs => match fieldsOf dts e k with
    | some fs => .ctor e k (scodeVs fs vs)
    | none => .ctor e k vs
  | .dt _, .int n => .int n
  | .dt _, .bool b => .bool b
  | .dt _, .str s => .str s
  | .int, v => v
  | .bool, v => v
def scodeVs : List SmtSort → List Val → List Val
  | s :: fs, v :: vs => scodeV s v :: scodeVs fs vs
  | [], vs => vs
  | _ :: _, [] => []
end

end

section
variable {dts : List Datatype} {c : String → Int}

theorem scodeV_int (v : Val) : scodeV dts c .int v = v := by cases v <;> rfl
theorem scodeV_bool (v : Val) : scodeV dts c .bool v = v := by cases v <;> rfl

theorem scodeVs_length : (fs : List SmtSort) → (vs : List Val) → (scodeVs dts c fs vs).length = vs.length
  | _ :: fs, _ :: vs => by simp [scodeVs, scodeVs_length fs vs]
  | [], vs => by cases vs <;> rfl
  | _ :: _, [] => rfl

theorem scodeV_ctor_tags (i e k : Nat) (vs : List Val) : ∃ ws, scodeV dts c (.dt i) (.ctor e k vs) = .ctor e k ws := by
  simp only [scodeV]; split <;> exact ⟨_, rfl⟩

mutual
theorem scodeV_inj (hc : ∀ s t, c s = c t → s = t) : (s : SmtSort) → (a b : Val) → scodeV dts c s a = scodeV dts c s b → a = b
  | .int, a, b, h => by simpa [scodeV_int] using h
  | .bool, a, b, h => by simpa [scodeV_bool] using h
  | .str, a, b, h => by
    cases a <;> cases b <;> simp [scodeV, wrapS] at h ⊢ <;> first | exact Subtype.ext (hc _ _ h) | exact h
  | .dt i, .ctor e k as, .ctor e' k' bs, h => by
    obtain ⟨xs, hx⟩ := scodeV_ctor_tags (dts := dts) (c := c) i e k as
    obtain ⟨ys, hy⟩ := scodeV_ctor_tags (dts := dts) (c := c) i e' k' bs
    have hek : e = e' ∧ k = k' := by rw [hx, hy] at h; cases h; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hek
    simp only [scodeV] at h
    split at h
    · simp only [Val.ctor.injEq, true_and] at h
      rw [scodeVs_inj hc _ as bs h]
    · simpa using h
  | .dt i, .ctor e k as, .int _, h | .dt i, .ctor e k as, .bool _, h | .dt i, .ctor e k as, .str _, h => by
    obtain ⟨xs, hx⟩ := scodeV_ctor_tags (dts := dts) (c := c) i e k as
    rw [hx] at h; cases h
  | .dt i, .int _, .ctor e k as, h | .dt i, .bool _, .ctor e k as, h | .dt i, .str _, .ctor e k as, h => by
    obtain ⟨xs, hx⟩ := scodeV_ctor_tags (dts := dts) (c := c) i e k as
    rw [hx] at h; cases h
  | .dt _, .int _, .int _, h | .dt _, .bool _, .bool _, h | .dt _, .str _, .str _, h => by simpa [scodeV] using h
  | .dt _, .int _, .bool _, h | .dt _, .int _, .str _, h | .dt _, .bool _, .int _, h | .dt _, .bool _, .str _, h
  | .dt _, .str _, .int _, h | .dt _, .str _, .bool _, h => by simp [scodeV] at h
theorem scodeVs_inj (hc : ∀ s t, c s = c t → s = t) : (fs : List SmtSort) → (as bs : List Val) →
    scodeVs dts c fs as = scodeVs dts c fs bs → as = bs
  | s :: fs, a :: as, b :: bs, h => by
    simp only [scodeVs, List.cons.injEq] at h; rw [scodeV_inj hc s a b h.1, scodeVs_inj hc fs as bs h.2]
  | [], as, bs, h => by simpa [scodeVs] using h
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h | _ :: _, [], _ :: _, h => by simp [scodeVs] at h
end

theorem beq_scodeV (hc : ∀ s t, c s = c t → s = t) (s : SmtSort) (a b : Val) : (scodeV dts c s a == scodeV dts c s b) = (a == b) := by
  show Val.beq _ _ = Val.beq _ _
  apply Bool.eq_iff_iff.2
  rw [val_beq_iff, val_beq_iff]
  exact ⟨scodeV_inj hc s a b, fun h => h ▸ rfl⟩

end

section
variable (dts : List Datatype) (vars : List SmtSort) (litAt : Nat → Option String) (S : List String)
  (pars : List SmtSort)

noncomputable def scodedModel (M : SolverModel) : SolverModel where
  vars n := match vars[n]? with
    | some s => scodeV dts (codeOf S) s (M.vars n)
    | none => .int ((litAt n).elim 0 (codeOf S))
  divZero := M.divZero
  modZero := M.modZero
  -- M's choice, coded at the field's sort. A field no datatype declares has no sort to code at, so it keeps M's value.
  selOther e k j := match fieldSort? dts e k j with
    | some f => scodeV dts (codeOf S) f (M.selOther e k j)
    | none => M.selOther e k j
  defs _ := .int 0
  funs f xs := match f, xs with
    | 0, [x, y] => codeOf S (decOf S x ++ decOf S y)
    | 1, [x] => (decOf S x).length
    | _, _ => 0
  -- M's parameter, coded at the sort the body reads it at. One past the body's parameters keeps M's value.
  params i := match pars[i]? with
    | some f => scodeV dts (codeOf S) f (M.params i)
    | none => M.params i
  calls _ _ := .int 0
  lets _ := .int 0

end

section
variable {dts : List Datatype} {vars : List SmtSort} {litAt : Nat → Option String} {S : List String} {pars : List SmtSort}
  {M : SolverModel}

@[simp] theorem scodedModel_divZero : (scodedModel dts vars litAt S pars M).divZero = M.divZero := rfl
@[simp] theorem scodedModel_modZero : (scodedModel dts vars litAt S pars M).modZero = M.modZero := rfl
theorem scodedModel_cat (x y : Int) :
    (scodedModel dts vars litAt S pars M).funs 0 [x, y] = codeOf S (decOf S x ++ decOf S y) := rfl
theorem scodedModel_len (x : Int) : (scodedModel dts vars litAt S pars M).funs 1 [x] = (decOf S x).length := rfl

theorem scodeV_str_toInt (h0 : "" ∈ S) (v : Val) : (scodeV dts (codeOf S) .str v).toInt = codeOf S v.toStr.1 := by
  cases v <;> simp [scodeV, wrapS, Val.toInt, Val.toStr, codeOf_empty h0]

theorem scodeVs_getElem? : (fs : List SmtSort) → (vs : List Val) → (j : Nat) → (f : SmtSort) → fs[j]? = some f →
    (scodeVs dts (codeOf S) fs vs)[j]? = vs[j]?.map (scodeV dts (codeOf S) f)
  | _ :: _, _ :: _, 0, f, hf => by simp at hf; subst hf; rfl
  | _ :: fs, _ :: vs, j + 1, f, hf => by
    simp only [scodeVs, List.getElem?_cons_succ]
    exact scodeVs_getElem? fs vs j f (by simpa using hf)
  | [], _, _, _, hf => by simp at hf
  | _ :: _, [], _, _, _ => rfl

theorem sel_scodeV {e k j : Nat} {f : SmtSort} (hf : fieldSort? dts e k j = some f) (v : Val) :
    (scodedModel dts vars litAt S pars M).sel e k j (scodeV dts (codeOf S) (.dt e) v) =
      scodeV dts (codeOf S) f (M.sel e k j v) := by
  have other : (scodedModel dts vars litAt S pars M).selOther e k j = scodeV dts (codeOf S) f (M.selOther e k j) := by
    simp only [scodedModel, hf]
  cases v with
  | ctor e' k' vs =>
    obtain ⟨ws, hw⟩ := scodeV_ctor_tags (dts := dts) (c := codeOf S) e e' k' vs
    by_cases hm : e' = e ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨fs, hfs, hj⟩ := Option.bind_eq_some_iff.1 hf
      have hfs' : fieldsOf dts e' k' = some fs := hfs
      have hws : scodeV dts (codeOf S) (.dt e') (.ctor e' k' vs) = .ctor e' k' (scodeVs dts (codeOf S) fs vs) := by
        simp only [scodeV, hfs']
      have hlen := scodeVs_length (dts := dts) (c := codeOf S) fs vs
      have hget := scodeVs_getElem? (dts := dts) (S := S) fs vs j f hj
      by_cases hjv : j < vs.length
      · have hjv' : j < (scodeVs dts (codeOf S) fs vs).length := by omega
        rw [hws]
        simp only [SolverModel.sel, hjv, hjv', and_self, dite_true]
        rw [List.getElem?_eq_getElem hjv', List.getElem?_eq_getElem hjv] at hget
        simpa using hget
      · have hjv' : ¬ j < (scodeVs dts (codeOf S) fs vs).length := by omega
        rw [hws]
        simp only [SolverModel.sel, hjv, hjv', and_false, dite_false]
        exact other
    · rw [hw]
      simp only [SolverModel.sel]
      rw [dite_eq_right fun h => hm ⟨h.1, h.2.1⟩, dite_eq_right fun h => hm ⟨h.1, h.2.1⟩]
      exact other
  | _ => exact other

theorem scodeV_is (e e' k : Nat) (v : Val) :
    (match scodeV dts (codeOf S) (.dt e') v with | .ctor d' k' _ => d' == e && k' == k | _ => false) =
      (match v with | .ctor d' k' _ => d' == e && k' == k | _ => false) := by
  cases v with
  | ctor d' k' vs => obtain ⟨ws, hw⟩ := scodeV_ctor_tags (dts := dts) (c := codeOf S) e' d' k' vs; rw [hw]
  | _ => rfl

end

section
variable {dts : List Datatype} {c : String → Int}

theorem fieldsOf_code (e k : Nat) :
    fieldsOf (dts.map Datatype.code) e k = (fieldsOf dts e k).map (·.map SmtSort.code) := by
  unfold fieldsOf
  rw [List.getElem?_map]
  cases dts[e]? with
  | none => rfl
  | some d => simp [Datatype.code, List.getElem?_map]

theorem fieldSort_code (e k j : Nat) :
    fieldSort? (dts.map Datatype.code) e k j = (fieldSort? dts e k j).map SmtSort.code := by
  show (fieldsOf _ e k).bind (·[j]?) = ((fieldsOf dts e k).bind (·[j]?)).map SmtSort.code
  rw [fieldsOf_code]
  cases fieldsOf dts e k with
  | none => rfl
  | some fs => simp [List.getElem?_map]

mutual
theorem scodeV_inSort : (s : SmtSort) → (v : Val) → Val.InSort dts s v →
    Val.InSort (dts.map Datatype.code) s.code (scodeV dts c s v)
  | .int, .int _, _ | .bool, .bool _, _ | .str, .str _, _ => trivial
  | .dt i, .ctor e k vs, h => by
    obtain ⟨rfl, fs, hfs, hvs⟩ := h
    have hfs' : fieldsOf dts e k = some fs := hfs
    simp only [scodeV, hfs', SmtSort.code]
    refine ⟨rfl, fs.map SmtSort.code, ?_, scodeVs_inSorts fs vs hvs⟩
    show fieldsOf _ e k = _
    rw [fieldsOf_code, hfs']; rfl
  | .int, .bool _, h | .int, .str _, h | .int, .ctor .., h | .bool, .int _, h | .bool, .str _, h
  | .bool, .ctor .., h | .str, .int _, h | .str, .bool _, h | .str, .ctor .., h | .dt _, .int _, h
  | .dt _, .bool _, h | .dt _, .str _, h => nomatch h
theorem scodeVs_inSorts : (fs : List SmtSort) → (vs : List Val) → Val.InSorts dts fs vs →
    Val.InSorts (dts.map Datatype.code) (fs.map SmtSort.code) (scodeVs dts c fs vs)
  | [], [], _ => trivial
  | s :: fs, v :: vs, h => ⟨scodeV_inSort s v h.1, scodeVs_inSorts fs vs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h
end

mutual
theorem inSort_uncode : (s : SmtSort) → (w : Val) → Val.InSort (dts.map Datatype.code) s.code w → ∃ v, Val.InSort dts s v
  | .int, _, _ => ⟨.int 0, trivial⟩
  | .bool, _, _ => ⟨.bool false, trivial⟩
  | .str, _, _ => ⟨.str default, trivial⟩
  | .dt i, .ctor e k ws, h => by
    obtain ⟨rfl, fs', hfs', hws⟩ := h
    have hf : fieldsOf (dts.map Datatype.code) e k = some fs' := hfs'
    rw [fieldsOf_code] at hf
    obtain ⟨fs, hfs, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨vs, hvs⟩ := inSorts_uncode fs ws hws
    exact ⟨.ctor e k vs, rfl, fs, hfs, hvs⟩
  | .dt _, .int _, h | .dt _, .bool _, h | .dt _, .str _, h => nomatch h
theorem inSorts_uncode : (fs : List SmtSort) → (ws : List Val) →
    Val.InSorts (dts.map Datatype.code) (fs.map SmtSort.code) ws → ∃ vs, Val.InSorts dts fs vs
  | [], [], _ => ⟨[], trivial⟩
  | s :: fs, w :: ws, h => by
    obtain ⟨v, hv⟩ := inSort_uncode s w h.1
    obtain ⟨vs, hvs⟩ := inSorts_uncode fs ws h.2
    exact ⟨v :: vs, hv, hvs⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h
end

end

section
variable {dts : List Datatype} {vars : List SmtSort} {litAt : Nat → Option String} {S : List String}

theorem selectorSorted_scoded {M : SolverModel} (hM : SelectorSorted dts M) :
    SelectorSorted (dts.map Datatype.code) (scodedModel dts vars litAt S [] M) := by
  intro e k j s hf hinh
  rw [fieldSort_code] at hf
  obtain ⟨f, hf', rfl⟩ := Option.map_eq_some_iff.1 hf
  obtain ⟨w, hw⟩ := hinh
  obtain ⟨w', hw'⟩ := inSort_uncode f w hw
  simp only [scodedModel, hf']
  exact scodeV_inSort f _ (hM e k j f hf' ⟨w', hw'⟩)

end

end Tazuna.Smt
