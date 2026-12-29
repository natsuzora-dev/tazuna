import Tazuna.Smt.Facts
import Tazuna.Smt.StrCode
import Tazuna.Smt.Script

/-! The question z3 is sent: some terms of a table, where each place they read is a variable of its own, and so is each string's
code. -/

namespace Tazuna.Smt

theorem NodeF.scode_sort {κ : Type} {dts : List Datatype} {vars pars : List SmtSort} {lit : String → Option Nat}
    {n : NodeF (κ × SmtSort)} {c : NodeF κ} (h : n.scode dts vars lit pars = some c) : c.sort = n.sort.code := by
  cases n
  case lit l => cases l <;> simp [scode] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;> rfl
  all_goals simp only [scode] at h
  all_goals (try split at h) <;> simp at h <;> subst h <;> rfl

/-- `N` with its strings coded in the order of `S`, and the variables `w`. -/
noncomputable def codedModel (dts : List Datatype) (S : List String) (N : SolverModel) (w : Nat → Val) : SolverModel :=
  { scodedModel dts [] (fun _ => none) S [] N with vars := w }

/-- A node's variant over the coded values of its children has the node's coded value. -/
theorem NodeF.scode_eval {κ : Type} {dts : List Datatype} {S : List String} (h0 : "" ∈ S) {n : NodeF (κ × SmtSort)} {c : NodeF κ}
    (h : n.scode dts [] (fun _ => none) [] = some c) (hcall : n.call? = none) (hw : ∀ p ∈ n.wants, ∀ s, p.2 = some s → p.1.2 = s) {M : SolverModel} {w : Nat → Val} {f g : κ → Val}
    (hk : ∀ p ∈ n.kids, g p.1 = scodeV dts (codeOf S) p.2 (f p.1) ∧ (f p.1).toStr.1 ∈ S) :
    (c.map fun k _ => g k).eval (codedModel dts S M w) =
      scodeV dts (codeOf S) n.sort ((n.map fun p _ => f p.1).eval M) := by
  cases n with
  | var s n =>
    simp only [scode] at h
    simp at h
  | param s i => simp [scode] at h
  | app f as => simp [scode] at h
  | call s b as => cases hcall
  | lit l =>
    cases l with
    | str x => cases h
    | _ => cases h; rfl
  | ctor d k as =>
    simp only [scode] at h
    split at h
    · rename_i hf
      cases h
      simp only [map, eval, NodeF.sort, scodeV, hf, Array.toList_map, List.map_map, Function.comp_def]
      congr 1
      have : ∀ l : List (κ × SmtSort), (∀ p ∈ l, g p.1 = scodeV dts (codeOf S) p.2 (f p.1)) →
          l.map (fun p => g p.1) = scodeVs dts (codeOf S) (l.map (·.2)) (l.map fun p => f p.1) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons p l ih => simp only [List.map_cons, scodeVs, hl p (.head _), ih fun q hq => hl q (.tail _ hq)]
      exact this _ fun p hp => (hk p hp).1
    · cases h
  | sel s d k j a =>
    simp only [scode] at h
    split at h
    · rename_i hf
      cases h
      have ha := hw (a, some (.dt d)) (by simp [wants, kids, kidSorts]) _ rfl
      simp only [map, eval, (hk a (.head _)).1, show a.2 = _ from ha, NodeF.sort]
      exact sel_scodeV (vars := []) (litAt := fun _ => none) (pars := []) hf _
    · cases h
  | is d k a =>
    cases h
    have ha := hw (a, some (.dt d)) (by simp [wants, kids, kidSorts]) _ rfl
    simp only [map, eval, (hk a (.head _)).1, show a.2 = _ from ha, NodeF.sort, scodeV_bool]
    exact congrArg Val.bool (scodeV_is d d k _)
  | not a =>
    cases h
    have ha := hw (a, some .bool) (by simp [wants, kids, kidSorts]) _ rfl
    simp only [map, eval, (hk a (.head _)).1, show a.2 = _ from ha, NodeF.sort, scodeV_bool]
  | len a =>
    cases h
    have ha := hw (a, some .str) (by simp [wants, kids, kidSorts]) _ rfl
    simp [map, eval, (hk a (.head _)).1, show a.2 = _ from ha, NodeF.sort, scodeV_int, UFn.num, codedModel, scodedModel_len, scodeV_str_toInt h0,
      decOf_codeOf]
  | ite s x a b =>
    cases h
    have hx := hw (x, some .bool) (by simp [wants, kids, kidSorts]) _ rfl
    have ha := hw (a, some s) (by simp [wants, kids, kidSorts]) _ rfl
    have hb := hw (b, some s) (by simp [wants, kids, kidSorts]) _ rfl
    simp only [map, eval, (hk x (by simp [kids])).1, (hk a (by simp [kids])).1, (hk b (by simp [kids])).1, show x.2 = _ from hx,
      show a.2 = _ from ha, show b.2 = _ from hb, NodeF.sort, scodeV_bool]
    split <;> rfl
  | eq s a b =>
    cases h
    have ha := hw (a, some s) (by simp [wants, kids, kidSorts]) _ rfl
    have hb := hw (b, some s) (by simp [wants, kids, kidSorts]) _ rfl
    simp only [map, eval, (hk a (by simp [kids])).1, (hk b (by simp [kids])).1, show a.2 = _ from ha, show b.2 = _ from hb,
      NodeF.sort, scodeV_bool, beq_scodeV fun _ _ => codeOf_inj]
  | slt a b =>
    cases h
    have ha := hw (a, some .str) (by simp [wants, kids, kidSorts]) _ rfl
    have hb := hw (b, some .str) (by simp [wants, kids, kidSorts]) _ rfl
    have hx := (hk a (by simp [kids])).2
    have hy := (hk b (by simp [kids])).2
    simp only [map, eval, (hk a (by simp [kids])).1, (hk b (by simp [kids])).1, show a.2 = _ from ha, show b.2 = _ from hb,
      NodeF.sort, scodeV_bool, scodeV_str_toInt h0, codeOf, hx, hy, ite_true]
    exact congrArg Val.bool (decide_eq_decide.2 (rank_lt_iff hx hy))
  | cat a b =>
    cases h
    have ha := hw (a, some .str) (by simp [wants, kids, kidSorts]) _ rfl
    have hb := hw (b, some .str) (by simp [wants, kids, kidSorts]) _ rfl
    simp [map, eval, (hk a (by simp [kids])).1, (hk b (by simp [kids])).1, show a.2 = _ from ha, show b.2 = _ from hb,
      NodeF.sort, UFn.num, codedModel, scodedModel_cat, scodeV_str_toInt h0, decOf_codeOf, scodeV, Str.append_val]
  | and a b | or a b =>
    cases h
    have ha := hw (a, some .bool) (by simp [wants, kids, kidSorts]) _ rfl
    have hb := hw (b, some .bool) (by simp [wants, kids, kidSorts]) _ rfl
    simp only [map, eval, (hk a (by simp [kids])).1, (hk b (by simp [kids])).1, show a.2 = _ from ha, show b.2 = _ from hb,
      NodeF.sort, scodeV_bool]
  | lt a b | le a b | add a b | sub a b | mul a b | div a b | mod a b =>
    cases h
    have ha := hw (a, some .int) (by simp [wants, kids, kidSorts]) _ rfl
    have hb := hw (b, some .int) (by simp [wants, kids, kidSorts]) _ rfl
    simp only [map, eval, (hk a (by simp [kids])).1, (hk b (by simp [kids])).1, show a.2 = _ from ha, show b.2 = _ from hb,
      NodeF.sort, scodeV_bool, scodeV_int, codedModel, scodedModel_divZero, scodedModel_modZero]

/-- What z3 is asked of the table `F`: the terms that are a variable each, by where they come from. -/
structure Cut (F : TermTable) where
  named : Array (Origin × Nat)
  valid : ∀ x ∈ named, x.2 < F.size

namespace Cut
variable {F : TermTable} (dts : List Datatype) (K : Cut F)

/-- The term that is the variable `n`. -/
def term? (n : Nat) : Option Nat := K.named[n]?.map (·.2)

theorem term?_lt {n i : Nat} (h : K.term? n = some i) : i < F.size := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  exact K.valid x (Array.mem_of_getElem? hx)

/-- The variables `w` are `N`'s values of the terms, with strings coded in the order of `S`, which has every string of `N`'s. -/
structure Codes (S : List String) (N : SolverModel) (w : Nat → Val) : Prop where
  empty : "" ∈ S
  values : ∀ i < F.size, (F.den N i).toStr.1 ∈ S
  vars : ∀ n i, K.term? n = some i → w n = scodeV dts (codeOf S) (F.sortAt i) (F.den N i)

/-- `Q`'s term `r` is `F`'s term `i` in the sent question. -/
structure Copies (Q : TermTable) (i r : Nat) : Prop where
  orig : i < F.size
  lt : r < Q.size
  sort : Q.sortAt r = (F.sortAt i).code
  den : ∀ N S w, K.Codes dts S N w → Q.den (codedModel dts S N w) r = scodeV dts (codeOf S) (F.sortAt i) (F.den N i)

variable {dts K}

theorem Copies.le {Q Q' : TermTable} {i r : Nat} (h : K.Copies dts Q i r) (hle : Q.Le Q') : K.Copies dts Q' i r where
  orig := h.orig
  lt := hle.lt h.lt
  sort := (TermTable.sortAt_le hle h.lt).trans h.sort
  den N S w hS := (TermTable.den_le hle _ h.lt).trans (h.den N S w hS)

variable (dts K)

/-- `Q`'s terms `rs` are `F`'s terms `is` in the sent question. -/
structure CopiesAll (Q : TermTable) (is rs : List Nat) : Prop where
  lt : ∀ r ∈ rs, r < Q.size
  sorts : rs.map Q.sortAt = is.map fun i => (F.sortAt i).code
  dens : ∀ N S w, K.Codes dts S N w → rs.map (Q.den (codedModel dts S N w)) = is.map fun i => scodeV dts (codeOf S) (F.sortAt i) (F.den N i)

variable {dts K}

theorem CopiesAll.length {Q : TermTable} {is rs : List Nat} (h : K.CopiesAll dts Q is rs) : rs.length = is.length := by
  simpa using congrArg List.length h.sorts

theorem CopiesAll.cons {Q Q' : TermTable} {i r : Nat} {is rs : List Nat} (hr : K.Copies dts Q i r) (hle : Q.Le Q')
    (h : K.CopiesAll dts Q' is rs) : K.CopiesAll dts Q' (i :: is) (r :: rs) where
  lt := List.forall_mem_cons.2 ⟨hle.lt hr.lt, h.lt⟩
  sorts := by rw [List.map_cons, List.map_cons, (hr.le hle).sort, h.sorts]
  dens N S w hS := by rw [List.map_cons, List.map_cons, (hr.le hle).den N S w hS, h.dens N S w hS]

/-- The sent question's terms so far, and which term of `F` each is. -/
structure Copying (dts : List Datatype) (K : Cut F) where
  tab : TermTable
  seen : IdMemo Nat Nat (K.Copies dts tab)

/-- `C` with the term `r` for `i`. -/
def Copying.keep (C : Copying dts K) (n : Node) (h : Seg.Fits C.tab.get? C.tab.size n) (i : Nat)
    (hc : ∀ Q r, C.tab.Le Q → Q.get? r = some n → K.Copies dts Q i r) :
    {r : Copying dts K × Nat // C.tab.Le r.1.tab ∧ K.Copies dts r.1.tab i r.2} :=
  match C with
  | ⟨tab, seen⟩ =>
    let r := tab.mk n h
    have hr := hc _ _ r.2.1 r.2.2
    ⟨(⟨r.1.1, (seen.weaken fun _ _ hs => hs.le r.2.1).set i r.1.2 hr⟩, r.1.2), r.2.1, hr⟩

/-- A term built from its children's copies as its node's variant is its copy. -/
theorem copies_node {i : Nat} (hi : i < F.size) (hcall : (F.node i hi).call? = none) {c : NodeF Nat}
    (hc : NodeF.scode dts [] (fun _ => none) [] ((F.node i hi).map fun j => (j, F.sortAt j)) = some c) {Q₀ Q : TermTable} {cs : List Nat}
    (hcs : K.CopiesAll dts Q₀ (F.node i hi).kids cs) (hck : c.kids = (F.node i hi).kids) (hle : Q₀.Le Q) {r : Nat}
    (hr : Q.get? r = some (c.setKids cs (by rw [hck]; exact hcs.length))) : K.Copies dts Q i r where
  orig := hi
  lt := TermTable.get?_lt hr
  sort := by
    rw [TermTable.sortAt_get hr, NodeF.sort_setKids, NodeF.scode_sort hc, NodeF.sort_map, TermTable.sortAt_get (TermTable.get?_node hi)]
  den N S w hS := by
    have hg := TermTable.get?_node hi
    have hcc : c.call? = none := by
      revert hc hcall
      cases F.node i hi <;> simp only [NodeF.map, NodeF.scode, NodeF.call?] <;> intro hcall hc
      case lit l => cases l <;> simp at hc <;> (try obtain ⟨_, -, rfl⟩ := hc) <;> (try subst hc) <;> rfl
      all_goals (try split at hc) <;> simp at hc hcall <;> subst hc <;> rfl
    rw [TermTable.den_get hr, TermTable.den_get hg, NodeF.eval_vals (NodeF.call?_setKids hcc _ _), NodeF.eval_vals hcall,
      TermTable.sortAt_get hg]
    have e := NodeF.scode_eval (M := N) (w := w)
      (f := F.den N) (g := fun j => scodeV dts (codeOf S) (F.sortAt j) (F.den N j)) hS.empty hc
      (by rw [NodeF.call?_map, hcall]; rfl) (fun p hp s hs => by
        rw [NodeF.wants_map] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact TermTable.wants_sorts hg (.refl _) q hq s hs) (fun p hp => by
        rw [NodeF.kids_map] at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        exact ⟨rfl, hS.values j (Nat.lt_trans (F.node_below hi hj) hi)⟩)
    rw [NodeF.map_map, NodeF.sort_map] at e
    refine Eq.trans ?_ (e.trans (congrArg _ ?_))
    · rw [NodeF.map_setKids, NodeF.map_eq_setKids _ c]
      refine congrArg (NodeF.eval _) (NodeF.setKids_congr rfl ?_ _ _)
      have := congrArg (List.map fun v (_ : SolverModel) => v) ((TermTable.map_den_le hle hcs.lt _).trans (hcs.dens N S w hS))
      simpa [hck, Function.comp_def] using this
    · cases hn : F.node i hi with
      | ctor | app => simp [NodeF.map, NodeF.eval, Function.comp_def, Vector.toList_map]
      | _ => rfl

mutual
/-- `F`'s term `i` in the sent question: a named term is its variable, and any other is built from its own; none where it reads a
variable or a string that has no name, or a call. -/
def copy (vars : IdMemo Nat Nat fun i n => K.term? n = some i) (C : Copying dts K) (i : Nat) (hi : i < F.size) :
    Option {r : Copying dts K × Nat // C.tab.Le r.1.tab ∧ K.Copies dts r.1.tab i r.2} :=
  match C.seen.find? i with
  | some r => some ⟨(C, r.1), .refl _, r.2⟩
  | none => match vars.find? i with
    | some n => some (C.keep (.var (F.sortAt i).code n.1) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids])) i fun Q r _ hr =>
        ⟨hi, TermTable.get?_lt hr, TermTable.sortAt_get hr, fun N S w hS => by
          rw [TermTable.den_get hr]; exact hS.vars _ _ n.2⟩)
    | none =>
      let n := F.node i hi
      match hcall : n.call?, hc : NodeF.scode dts [] (fun _ => none) [] (n.map fun j => (j, F.sortAt j)) with
      | none, some c => match copyAll vars C i hi (n.kids.attachWith _ fun _ => F.node_below hi) with
        | none => none
        | some ⟨(C', cs), hle, hcs⟩ =>
          have hcs : K.CopiesAll dts C'.tab n.kids cs := by simpa using hcs
          have hck : c.kids = n.kids := by simpa [Function.comp_def] using NodeF.scode_kids hc
          have hl : cs.length = c.kids.length := by rw [hck]; exact hcs.length
          have hf := NodeF.scode_fits (TermTable.get?_node hi) hc hl hcs.lt hcs.sorts
          let r := C'.keep (c.setKids cs hl) hf i fun _ _ hQ hr => copies_node hi hcall hc hcs hck hQ hr
          some ⟨r.1, hle.trans r.2.1, r.2.2⟩
      | _, _ => none
termination_by (i, 1, 0)

def copyAll (vars : IdMemo Nat Nat fun i n => K.term? n = some i) (C : Copying dts K) (i : Nat) (hi : i < F.size) :
    (ks : List {j // j < i}) → Option {r : Copying dts K × List Nat // C.tab.Le r.1.tab ∧ K.CopiesAll dts r.1.tab (ks.map (·.1)) r.2}
  | [] => some ⟨(C, []), .refl _, nofun, rfl, fun _ _ _ _ => rfl⟩
  | k :: ks => match copy vars C k.1 (Nat.lt_trans k.2 hi) with
    | none => none
    | some ⟨(C1, r), h1⟩ => match copyAll vars C1 i hi ks with
      | none => none
      | some ⟨(C2, rs), h2⟩ => some ⟨(C2, r :: rs), h1.1.trans h2.1, h2.2.cons h1.2 h2.1⟩
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ k.2
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- A term that holds in the sent question wherever `P` does. -/
structure Holds (dts : List Datatype) (K : Cut F) (P : SolverModel → Prop) (Q : TermTable) (x : Tm .bool) : Prop where
  valid : x.Valid Q
  holds : ∀ N S w, K.Codes dts S N w → P N → Q.Holds (codedModel dts S N w) x

theorem Holds.le {P : SolverModel → Prop} {Q Q' : TermTable} {x : Tm .bool} (h : K.Holds dts P Q x) (hle : Q.Le Q') :
    K.Holds dts P Q' x :=
  ⟨h.valid.le hle, fun N S w hS hP => (TermTable.Holds.le hle h.valid.1).2 (h.holds N S w hS hP)⟩

/-- What z3 is told: assertions, with the terms copied for them. -/
structure Draft (dts : List Datatype) (K : Cut F) (P : SolverModel → Prop) where
  copying : Copying dts K
  said : Each (K.Holds dts P copying.tab)

/-- That the string of the variable `n` comes before the one of `m`, where they are strings that do. -/
def order {P : SolverModel → Prop} (D : Draft dts K P) (n m : Nat) : Draft dts K P :=
  match D with
  | ⟨⟨tab, seen⟩, said⟩ => match hn : K.term? n, hm : K.term? m with
    | some i, some j => match hi : F.litAt? i, hj : F.litAt? j with
      | some (.str x), some (.str y) => if h : x.val < y.val then
          let a := G.var (t := tab) .int n
          let b := G.var (t := a.tab) .int m
          let c := G.lt (a.val.lift b.le) b.val
          have hle := a.le.trans (b.le.trans c.le)
          ⟨⟨c.tab, seen.weaken fun _ _ h => h.le hle⟩, (said.weaken fun _ h => h.le hle).push c.val.tm ⟨c.val.valid, fun N S w hS _ => by
            have value : ∀ {n i : Nat} {x : Str}, K.term? n = some i → F.litAt? i = some (.str x) →
                x.val ∈ S ∧ w n = .int (rank S x.val) := fun {n i x} hn hi => by
              have hd : F.den N i = .str x := TermTable.litAt?_den (.refl F) hi N
              have hS' : x.val ∈ S := by have := hS.values i (K.term?_lt hn); rwa [hd] at this
              refine ⟨hS', ?_⟩
              rw [hS.vars n i hn, hd, TermTable.sortAt_get (TermTable.litAt?_get hi)]
              simp [NodeF.sort, Lit.sort, scodeV, codeOf, hS']
            obtain ⟨mx, vx⟩ := value hn hi
            obtain ⟨my, vy⟩ := value hm hj
            rw [TermTable.Holds, TmIn.tm, G.lt_keeps _ _ _ (.refl _), TmIn.lift_id, G.var_keeps _ _ _ (b.le.trans c.le), G.var_keeps _ _ _ c.le]
            simp only [codedModel, vx, vy, Val.toInt, Val.toBool, decide_eq_true_eq]
            exact rank_lt mx h⟩⟩
        else ⟨⟨tab, seen⟩, said⟩
      | _, _ => ⟨⟨tab, seen⟩, said⟩
    | _, _ => ⟨⟨tab, seen⟩, said⟩

/-- The variables that are strings. -/
def strings (K : Cut F) : List Nat := (List.range K.named.size).filter fun n => (K.term? n).any fun i => F.litAt? i matches some (.str _)

/-- The terms `xs`, then the order of each two strings next to each other in `K`. -/
def say {P : SolverModel → Prop} (xs : List Nat) (h : ∀ i ∈ xs, i < F.size ∧ F.sortAt i = .bool ∧ ∀ N, P N → F.den N i = .bool true) :
    Option (Draft dts K P) :=
  let vars : IdMemo Nat Nat fun i n => K.term? n = some i :=
    K.named.size.fold (fun n h m => m.set K.named[n].2 n (by simp [term?, h])) .empty
  (xs.attach.foldlM (fun (D : Draft dts K P) x =>
    have hx := h x.1 x.2
    (copy vars D.copying x.1 hx.1).map fun r =>
    ⟨r.1.1, (D.said.weaken fun _ h => h.le r.2.1).push ⟨r.1.2⟩ ⟨⟨r.2.2.lt, by rw [r.2.2.sort, hx.2.1]⟩, fun N S w hS hP => by
      rw [TermTable.Holds, r.2.2.den N S w hS, hx.2.1, scodeV_bool, hx.2.2 N hP]; rfl⟩⟩)
    ⟨⟨.empty, .empty⟩, .empty⟩).map fun D =>
  (K.strings.zip (K.strings.drop 1)).foldl (fun D p => order D p.1 p.2) D

def sorts : List SmtSort := K.named.toList.map fun x => (F.sortAt x.2).code

theorem Draft.valid {P : SolverModel → Prop} (D : Draft dts K P) : ∀ x ∈ D.said.1.toList, x.Valid D.copying.tab :=
  fun x hx => (D.said.2 x (Array.mem_toList_iff.1 hx)).valid

/-- What z3 is sent for `D`: strings as integers, and `str.++` and `str.len` as functions z3 may choose. -/
def Draft.script {P : SolverModel → Prop} (D : Draft dts K P) : Script D.copying.tab where
  datatypes := dts.map Datatype.code
  vars := K.sorts
  abstract := true
  shows := List.range K.named.size
  asserts := D.said.1.toList
  valid := D.valid

def Draft.implied {P : SolverModel → Prop} (D : Draft dts K P)
    (hP : ∀ N, P N → SelectorSorted dts N ∧ ∀ i < F.size, Val.InSort dts (F.sortAt i) (F.den N i)) : Implied P where
  tab := D.copying.tab
  script := D.script
  model N hN := by
    let S := "" :: (List.range F.size).map fun i => (F.den N i).toStr.1
    let w (n : Nat) : Val := (K.term? n).elim (.int 0) fun i => scodeV dts (codeOf S) (F.sortAt i) (F.den N i)
    have hS : K.Codes dts S N w := ⟨by simp [S], fun i hi => List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩),
      fun n i h => by simp [w, h]⟩
    refine ⟨codedModel dts S N w, ⟨fun n s hn => ?_, selectorSorted_scoded (vars := []) (litAt := fun _ => none) (S := S) (hP N hN).1⟩,
      fun x hx => (D.said.2 x (Array.mem_toList_iff.1 hx)).holds N S w hS hN⟩
    simp only [Draft.script, sorts, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, rfl⟩ := hn
    have ht : K.term? n = some x.2 := by simp [term?, hx]
    simp only [codedModel, w, ht, Option.elim_some]
    exact scodeV_inSort _ _ ((hP N hN).2 x.2 (K.term?_lt ht))

end Cut

end Tazuna.Smt
