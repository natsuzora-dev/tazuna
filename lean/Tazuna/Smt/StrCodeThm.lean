import Tazuna.Smt.StrCode
import Tazuna.Smt.EncodePrim
import Tazuna.Smt.Order

namespace Tazuna.Smt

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

theorem denote_sel (M : SolverModel) {s : SmtSort} (e k j : Nat) (a : Term (.dt e)) :
    (Term.sel (s := s) e k j a).denote M = M.sel e k j (a.denote M) := by
  simp only [Term.denote]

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
theorem scodeV_dt (i i' : Nat) (v : Val) : scodeV dts c (.dt i) v = scodeV dts c (.dt i') v := by cases v <;> rfl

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

mutual
def Term.sltStrs (M : SolverModel) {s : SmtSort} : Term s → List String
  | .slt a b => [(a.denote M).toStr.1, (b.denote M).toStr.1] ++ a.sltStrs M ++ b.sltStrs M
  | .shared _ a => a.sltStrs M
  | .not a => a.sltStrs M
  | .len a => a.sltStrs M
  | .is _ _ a => a.sltStrs M
  | .sel _ _ _ a => a.sltStrs M
  | .and a b | .or a b => a.sltStrs M ++ b.sltStrs M
  | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b => a.sltStrs M ++ b.sltStrs M
  | .cat a b => a.sltStrs M ++ b.sltStrs M
  | .eq a b => a.sltStrs M ++ b.sltStrs M
  | .ite c a b => c.sltStrs M ++ a.sltStrs M ++ b.sltStrs M
  | .ctor _ _ args => Term.sltStrss M args
  | .app _ args => args.sltStrss M
  | .call b args => b.sltStrs (M.at (Term.denotes M args)) ++ Term.sltStrss M args
  | .var _ | .int _ | .str _ | .bool _ | .param _ => []
def Term.sltStrss (M : SolverModel) : List (Σ s, Term s) → List String
  | [] => []
  | ⟨_, t⟩ :: ts => t.sltStrs M ++ Term.sltStrss M ts
def IntArgs.sltStrss (M : SolverModel) {n : Nat} : IntArgs n → List String
  | .nil => []
  | .cons t ts => t.sltStrs M ++ ts.sltStrss M
end

section
variable (dts : List Datatype) (vars : List SmtSort) (litAt : Nat → Option String) (S : List String)
  (pars : List SmtSort)

noncomputable def uncodeD (w : Val) : Val := by
  classical exact if h : ∃ v, scodeV dts (codeOf S) (.dt 0) v = w then Classical.choose h else w

noncomputable def scodedModel (M : SolverModel) : SolverModel where
  vars n := match vars[n]? with
    | some s => scodeV dts (codeOf S) s (M.vars n)
    | none => .int ((litAt n).elim 0 (codeOf S))
  divZero := M.divZero
  modZero := M.modZero
  -- M's choice, coded at the field's sort. A field no datatype declares has no sort to code at, so it keeps M's value.
  selOther e k j w := match fieldSort? dts e k j with
    | some f => scodeV dts (codeOf S) f (M.selOther e k j (uncodeD dts S w))
    | none => M.selOther e k j (uncodeD dts S w)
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

theorem uncodeD_scodeV (i : Nat) (v : Val) : uncodeD dts S (scodeV dts (codeOf S) (.dt i) v) = v := by
  have h : ∃ v', scodeV dts (codeOf S) (.dt 0) v' = scodeV dts (codeOf S) (.dt i) v := ⟨v, scodeV_dt 0 i v⟩
  unfold uncodeD
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact scodeV_inj (fun _ _ => codeOf_inj) (.dt 0) _ _ ((Classical.choose_spec h).trans (scodeV_dt i 0 v))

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
  have other : ∀ w, (scodedModel dts vars litAt S pars M).selOther e k j (scodeV dts (codeOf S) (.dt e) w) =
      scodeV dts (codeOf S) f (M.selOther e k j w) := by
    intro w; simp only [scodedModel, hf, uncodeD_scodeV]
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
        have h1 : M.sel e' k' j (.ctor e' k' vs) = M.selOther e' k' j (.ctor e' k' vs) := by
          simp only [SolverModel.sel, hjv, and_false, dite_false]
        have h2 : (scodedModel dts vars litAt S pars M).sel e' k' j (.ctor e' k' (scodeVs dts (codeOf S) fs vs)) =
            (scodedModel dts vars litAt S pars M).selOther e' k' j (.ctor e' k' (scodeVs dts (codeOf S) fs vs)) := by
          simp only [SolverModel.sel, hjv', and_false, dite_false]
        rw [hws, h2, ← hws, h1]; exact other _
    · have h1 : M.sel e k j (.ctor e' k' vs) = M.selOther e k j (.ctor e' k' vs) := by
        simp only [SolverModel.sel]; split
        · rename_i h; exact absurd ⟨h.1, h.2.1⟩ hm
        · rfl
      have h2 : (scodedModel dts vars litAt S pars M).sel e k j (.ctor e' k' ws) =
          (scodedModel dts vars litAt S pars M).selOther e k j (.ctor e' k' ws) := by
        simp only [SolverModel.sel]; split
        · rename_i h; exact absurd ⟨h.1, h.2.1⟩ hm
        · rfl
      rw [hw, h2, ← hw, h1]; exact other _
  | _ => exact other _

theorem scodeV_is (e e' k : Nat) (v : Val) :
    (match scodeV dts (codeOf S) (.dt e') v with | .ctor d' k' _ => d' == e && k' == k | _ => false) =
      (match v with | .ctor d' k' _ => d' == e && k' == k | _ => false) := by
  cases v with
  | ctor d' k' vs => obtain ⟨ws, hw⟩ := scodeV_ctor_tags (dts := dts) (c := codeOf S) e' d' k' vs; rw [hw]
  | _ => rfl

theorem scodedModel_at (ps : List SmtSort) (vs : List Val) (hl : ps.length = vs.length) :
    (scodedModel dts vars litAt S pars M).at (scodeVs dts (codeOf S) ps vs) = scodedModel dts vars litAt S ps (M.at vs) := by
  simp only [SolverModel.at, scodedModel]
  congr 1
  funext i
  by_cases hi : i < ps.length
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (by simp [hi] : ps[i]?.isSome)
    have hv : i < vs.length := hl ▸ hi
    have hg := scodeVs_getElem? (dts := dts) (S := S) ps vs i f hf
    rw [List.getElem?_eq_getElem hv] at hg
    simp only [hf, List.getD_eq_getElem?_getD, hg, List.getElem?_eq_getElem hv, Option.map_some, Option.getD_some]
  · have hn : ps[i]? = none := List.getElem?_eq_none (by omega)
    have hlen := scodeVs_length (dts := dts) (c := codeOf S) ps vs
    simp only [hn, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show vs.length ≤ i by omega),
      List.getElem?_eq_none (show (scodeVs dts (codeOf S) ps vs).length ≤ i by omega)]

theorem scodes_sorts {lit : String → Option Nat} : (ts : List (Σ s, Term s)) → (ys : List (Σ s : SmtSort, Term s.code)) →
    Term.scodes dts vars lit pars ts = some ys → ys.map (·.1) = ts.map (·.1)
  | [], ys, h => by simp only [Term.scodes, Option.some.injEq] at h; subst h; rfl
  | ⟨_, t⟩ :: ts, ys, h => by
    simp only [Term.scodes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, -, zs, hz, rfl⟩ := h
    simp [scodes_sorts ts zs hz]

theorem sub_l {xs ys : List String} (h : ∀ s ∈ xs ++ ys, s ∈ S) : ∀ s ∈ xs, s ∈ S :=
  fun s hm => h s (List.mem_append_left _ hm)

theorem sub_r {xs ys : List String} (h : ∀ s ∈ xs ++ ys, s ∈ S) : ∀ s ∈ ys, s ∈ S :=
  fun s hm => h s (List.mem_append_right _ hm)

variable {lit : String → Option Nat}

mutual
theorem scode_denote (h0 : "" ∈ S) (hlit : ∀ x i, lit x = some i → vars[i]? = none ∧ litAt i = some x) {s : SmtSort} :
    (pars : List SmtSort) → (M : SolverModel) → (t : Term s) → (x : Term s.code) → t.scode dts vars lit pars = some x →
    (∀ w ∈ t.sltStrs M, w ∈ S) → x.denote (scodedModel dts vars litAt S pars M) = scodeV dts (codeOf S) s (t.denote M)
  | pars, M, .var n, x, h, _ => by
    simp only [Term.scode] at h
    split at h
    · rename_i hs; cases h; simp [Term.denote, scodedModel, hs]
    · cases h
  | pars, M, .int n, x, h, _ | pars, M, .bool n, x, h, _ => by
    simp only [Term.scode, Option.some.injEq] at h; subst h; rfl
  | pars, M, .str y, x, h, _ => by
    simp only [Term.scode, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨hv, hl⟩ := hlit y i hi
    simp [Term.denote, scodedModel, hv, hl, scodeV]
  | pars, M, .app .., _, h, _ => by simp [Term.scode] at h
  | pars, M, .shared _ a, x, h, hs => by
    simp only [Term.scode, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simpa [Term.denote] using scode_denote h0 hlit pars M a a' ha hs
  | pars, M, .not a, x, h, hs => by
    simp only [Term.scode, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Term.denote, scode_denote h0 hlit pars M a a' ha hs, scodeV_bool]
  | pars, M, .len a, x, h, hs => by
    simp only [Term.scode, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Term.denote, IntArgs.denotes, scode_denote h0 hlit pars M a a' ha hs, List.map, UFn.num, scodedModel_len, scodeV_str_toInt h0, decOf_codeOf, scodeV_int]
  | pars, M, .and a b, x, h, hs | pars, M, .or a b, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    simp only [Term.denote, scode_denote h0 hlit pars M a a' ha (sub_l hs), scode_denote h0 hlit pars M b b' hb (sub_r hs), scodeV_bool]
  | pars, M, .lt a b, x, h, hs | pars, M, .le a b, x, h, hs | pars, M, .add a b, x, h, hs | pars, M, .sub a b, x, h, hs
  | pars, M, .mul a b, x, h, hs
  | pars, M, .div a b, x, h, hs | pars, M, .mod a b, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    simp only [Term.denote, scode_denote h0 hlit pars M a a' ha (sub_l hs), scode_denote h0 hlit pars M b b' hb (sub_r hs), scodeV_int, scodeV_bool, scodedModel_divZero, scodedModel_modZero]
  | pars, M, .cat a b, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    simp only [Term.denote, IntArgs.denotes, scode_denote h0 hlit pars M a a' ha (sub_l hs), scode_denote h0 hlit pars M b b' hb (sub_r hs), List.map, UFn.num, scodedModel_cat, scodeV_str_toInt h0, decOf_codeOf, scodeV, Str.append_val]
  | pars, M, .slt a b, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    have hx : (a.denote M).toStr.1 ∈ S := hs _ (by simp)
    have hy : (b.denote M).toStr.1 ∈ S := hs _ (by simp)
    have hs' : ∀ s ∈ a.sltStrs M ++ b.sltStrs M, s ∈ S := fun s hm => by
      rcases List.mem_append.1 hm with hm | hm
      · exact hs s (List.mem_append_left _ (List.mem_append_right _ hm))
      · exact hs s (List.mem_append_right _ hm)
    simp only [Term.denote, scode_denote h0 hlit pars M a a' ha (sub_l hs'), scode_denote h0 hlit pars M b b' hb (sub_r hs'), scodeV_bool, scodeV_str_toInt h0, codeOf, hx, hy, ite_true]
    exact congrArg Val.bool (decide_eq_decide.2 (rank_lt_iff hx hy))
  | pars, M, .eq a b, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    simp only [Term.denote, scode_denote h0 hlit pars M a a' ha (sub_l hs), scode_denote h0 hlit pars M b b' hb (sub_r hs), scodeV_bool, beq_scodeV (fun _ _ => codeOf_inj)]
  | pars, M, .ite c a b, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c', hc, a', ha, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    simp only [Term.denote, scode_denote h0 hlit pars M c c' hc (sub_l (sub_l hs)), scodeV_bool]
    split
    · exact scode_denote h0 hlit pars M a a' ha (sub_r (sub_l hs))
    · exact scode_denote h0 hlit pars M b b' hb (sub_r hs)
  | pars, M, .ctor e k args, x, h, hs => by
    simp only [Term.scode] at h
    obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hf
      cases h
      simp only [Term.sltStrs] at hs
      have hd := scodes_denote h0 hlit pars M args ys hys hs
      simp only [Term.denote, Term.denotes_eq_map, List.map_map, Function.comp_def, hd, scodeV, hf]
    · cases h
  | pars, M, .is e k a, x, h, hs => by
    simp only [Term.scode, Option.map_eq_some_iff] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [Term.denote, scode_denote h0 hlit pars M a a' ha hs, scodeV_bool]
    exact congrArg Val.bool (scodeV_is e e k _)
  | pars, M, .param i, x, h, _ => by
    simp only [Term.scode] at h
    split at h
    · rename_i hp; cases h; simp [Term.denote, scodedModel, hp]
    · cases h
  | pars, M, .call b args, x, h, hs => by
    simp only [Term.scode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ys, hys, b', hb, rfl⟩ := h
    simp only [Term.sltStrs] at hs
    have hd := scodes_denote h0 hlit pars M args ys hys (sub_r hs)
    have hso := scodes_sorts (dts := dts) (vars := vars) (pars := pars) args ys hys
    have hl : (args.map (·.1)).length = (args.map (·.2.denote M)).length := by simp
    simp only [Term.denote, Term.denotes_eq_map, List.map_map, Function.comp_def]
    rw [hd, hso, scodedModel_at _ _ hl]
    have := scode_denote h0 hlit (args.map (·.1)) (M.at (args.map (·.2.denote M))) b b' hb
      (by simpa only [Term.denotes_eq_map] using sub_l hs)
    exact this
  | pars, M, .sel e k j a, x, h, hs => by
    simp only [Term.scode] at h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hf
      cases h
      rw [denote_sel, denote_sel, scode_denote h0 hlit pars M a a' ha hs]
      exact sel_scodeV hf _
    · cases h
theorem scodes_denote (h0 : "" ∈ S) (hlit : ∀ x i, lit x = some i → vars[i]? = none ∧ litAt i = some x) :
    (pars : List SmtSort) → (M : SolverModel) → (ts : List (Σ s, Term s)) → (ys : List (Σ s : SmtSort, Term s.code)) →
    Term.scodes dts vars lit pars ts = some ys → (∀ w ∈ Term.sltStrss M ts, w ∈ S) →
    ys.map (fun y => y.2.denote (scodedModel dts vars litAt S pars M)) =
      scodeVs dts (codeOf S) (ys.map (·.1)) (ts.map (·.2.denote M))
  | _, _, [], ys, h, _ => by simp only [Term.scodes, Option.some.injEq] at h; subst h; rfl
  | pars, M, ⟨_, t⟩ :: ts, ys, h, hs => by
    simp only [Term.scodes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hz, rfl⟩ := h
    simp only [Term.sltStrss] at hs
    simp only [List.map, scodeVs, scode_denote h0 hlit pars M t y hy (sub_l hs), scodes_denote h0 hlit pars M ts zs hz (sub_r hs)]
end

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
  intro e k j s v hf hinh
  rw [fieldSort_code] at hf
  obtain ⟨f, hf', rfl⟩ := Option.map_eq_some_iff.1 hf
  obtain ⟨w, hw⟩ := hinh
  obtain ⟨w', hw'⟩ := inSort_uncode f w hw
  simp only [scodedModel, hf']
  exact scodeV_inSort f _ (hM e k j f _ hf' ⟨w', hw'⟩)

end

theorem litVar_some {lits : List String} {base : Nat} {x : String} {i : Nat} (h : litVar lits base x = some i) :
    base ≤ i ∧ lits[i - base]? = some x := by
  unfold litVar at h
  obtain ⟨i', hi, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hl, hx, _⟩ := List.idxOf?_eq_some_iff.1 hi
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hl, hx]

theorem mapM_some_mem {α β : Type} {f : α → Option β} : {l : List α} → {ys : List β} → l.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h => by cases h; simp
  | x :: l, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hz, rfl⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨x, List.mem_cons_self, hy⟩
    · obtain ⟨u, hu, e⟩ := mapM_some_mem hz w hw
      exact ⟨u, List.mem_cons_of_mem _ hu, e⟩

def litAtOf (lits : List String) (base n : Nat) : Option String := if base ≤ n then lits[n - base]? else none

theorem abs_model {lits : List String} {s s' : TreeScript} (h : s.absWith lits = some s') (M : SolverModel) (hM : ∀ a ∈ s.asserts, (a.denote M).toBool = true)
    (hS : WellSorted s.datatypes s.vars M) :
    ∃ (M' : SolverModel) (c : String → Int),
      (∀ n σ, s.vars[n]? = some σ → M'.vars n = scodeV s.datatypes c σ (M.vars n)) ∧
      (∀ n, s.vars.length ≤ n → ∃ i, M'.vars n = .int i) ∧
      WellSorted s'.datatypes s'.vars M' ∧ ∀ a ∈ s'.asserts, (a.denote M').toBool = true := by
  obtain ⟨-, -, ps, hps, rfl⟩ := TreeScript.absWith_eq h
  have hps : ∀ y ∈ ps, ∃ t ∈ s.asserts, t.scode s.datatypes s.vars (litVar lits s.vars.length) [] = some y :=
    fun y hy => mapM_some_mem hps y hy
  let base := s.vars.length
  let S := "" :: lits ++ s.asserts.flatMap (·.sltStrs M)
  let litAt := litAtOf lits base
  have hlit : ∀ x i, litVar lits base x = some i → s.vars[i]? = none ∧ litAt i = some x := by
    intro x i hx
    obtain ⟨hle, hl⟩ := litVar_some hx
    exact ⟨List.getElem?_eq_none hle, by simp [litAt, litAtOf, hle, hl]⟩
  have h0 : "" ∈ S := List.mem_cons_self ..
  have hlits : ∀ x ∈ lits, x ∈ S := fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hslt : ∀ a ∈ s.asserts, ∀ x ∈ a.sltStrs M, x ∈ S := fun a ha x hx =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hx⟩))
  have hv : ∀ n σ, s.vars[n]? = some σ → (scodedModel s.datatypes s.vars litAt S [] M).vars n =
      scodeV s.datatypes (codeOf S) σ (M.vars n) := fun n σ hn => by simp [scodedModel, hn]
  have hi : ∀ n, s.vars.length ≤ n → ∃ i, (scodedModel s.datatypes s.vars litAt S [] M).vars n = .int i :=
    fun n hn => by simp [scodedModel, List.getElem?_eq_none hn]
  refine ⟨scodedModel s.datatypes s.vars litAt S [] M, codeOf S, hv, hi, ⟨fun n σ hn => ?_, selectorSorted_scoded hS.2⟩, ?_⟩
  · by_cases hlt : n < s.vars.length
    · rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map] at hn
      obtain ⟨σ₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hn
      rw [hv n σ₀ h₀]
      exact scodeV_inSort σ₀ _ (hS.1 n σ₀ h₀)
    · rw [List.getElem?_append_right (by simpa using hlt), List.getElem?_map] at hn
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hn
      obtain ⟨i, e⟩ := hi n (by omega)
      rw [e]; trivial
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  ·
    obtain ⟨t, ht, e⟩ := hps a ha
    rw [scode_denote h0 hlit [] M t a e (hslt t ht), scodeV_bool]
    exact hM t ht
  ·
    obtain ⟨⟨x, y⟩, _, hxy⟩ := List.mem_filterMap.1 ha
    by_cases hlt : x < y
    case neg => simp [hlt] at hxy
    simp only [hlt, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hxy
    obtain ⟨i, hi, i', hi', rfl⟩ := hxy
    obtain ⟨hv, hl⟩ := hlit x i hi
    obtain ⟨hv', hl'⟩ := hlit y i' hi'
    have hx : x ∈ S := hlits x (by have := litVar_some hi; exact List.mem_of_getElem? this.2)
    have hy : y ∈ S := hlits y (by have := litVar_some hi'; exact List.mem_of_getElem? this.2)
    have e1 : (scodedModel s.datatypes s.vars litAt S [] M).vars i = .int (codeOf S x) := by simp [scodedModel, hv, hl]
    have e2 : (scodedModel s.datatypes s.vars litAt S [] M).vars i' = .int (codeOf S y) := by
      simp [scodedModel, hv', hl']
    simp only [Term.denote, e1, e2, Val.toInt, Val.toBool, decide_eq_true_eq, codeOf, hx, hy, ite_true]
    exact rank_lt hx hlt

end Tazuna.Smt
