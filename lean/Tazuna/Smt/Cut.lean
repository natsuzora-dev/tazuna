import Tazuna.Smt.Facts
import Tazuna.Smt.StrCodeThm

/-! The question z3 is sent: some terms of a table, each place they read a variable of its own and each string its code. -/

namespace Tazuna.Smt

theorem NodeF.scode_sort {κ : Type} {dts : List Datatype} {vars pars : List SmtSort} {lit : String → Option Nat}
    {n : NodeF (κ × SmtSort)} {c : NodeF κ} (h : n.scode dts vars lit pars = some c) : c.sort = n.sort.code := by
  cases n
  case lit l => cases l <;> simp [scode] at h <;> (try obtain ⟨_, -, rfl⟩ := h) <;> (try subst h) <;> rfl
  all_goals simp only [scode] at h
  all_goals (try split at h) <;> simp at h <;> subst h <;> rfl

/-- A node's variant over the coded values of its children has the node's coded value. -/
theorem NodeF.scode_eval {κ : Type} {dts : List Datatype} {vars : List SmtSort} {lit : String → Option Nat}
    {litAt : Nat → Option String} {S : List String} (h0 : "" ∈ S)
    (hlit : ∀ x i, lit x = some i → vars[i]? = none ∧ litAt i = some x) {n : NodeF (κ × SmtSort)} {c : NodeF κ}
    (h : n.scode dts [] lit [] = some c) (hcall : n.call? = none) (hw : ∀ p ∈ n.wants, ∀ s, p.2 = some s → p.1.2 = s) {M : SolverModel} {f g : κ → Val}
    (hk : ∀ p ∈ n.kids, g p.1 = scodeV dts (codeOf S) p.2 (f p.1) ∧ (f p.1).toStr.1 ∈ S) :
    (c.map fun k _ => g k).eval (scodedModel dts vars litAt S [] M) =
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
    | str x =>
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hv, hl⟩ := hlit x i hi
      simp [map, eval, scodedModel, hv, hl, scodeV, NodeF.sort, Lit.sort, Lit.val]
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
      exact sel_scodeV hf _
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
    simp [map, eval, (hk a (.head _)).1, show a.2 = _ from ha, NodeF.sort, scodeV_int, UFn.num, scodedModel_len, scodeV_str_toInt h0,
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
      NodeF.sort, UFn.num, scodedModel_cat, scodeV_str_toInt h0, decOf_codeOf, scodeV, Str.append_val]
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
      NodeF.sort, scodeV_bool, scodeV_int, scodedModel_divZero, scodedModel_modZero]

/-- What a question sent keeps of the table `F`: its places, a variable for each, and its strings in order, a variable
for each after them. -/
structure Cut (F : TermTable) where
  places : Array Nat
  valid : ∀ i ∈ places, i < F.size
  strings : Array String

/-- What number each of `xs` has. -/
def numbers {α : Type} [BEq α] [LawfulBEq α] [Hashable α] (xs : Array α) : IdMemo α Nat fun x n => xs[n]? = some x :=
  xs.size.fold (fun n h m => m.set xs[n] n (by simp [h])) .empty

namespace Cut
variable {F : TermTable} (dts : List Datatype) (K : Cut F)

def sorts : List SmtSort := K.places.toList.map F.sortAt

/-- The sent question's model that `N` gives, strings coded in the order of `S`. -/
noncomputable def model (S : List String) (N : SolverModel) : SolverModel :=
  scodedModel dts K.sorts (litAtOf K.strings.toList K.places.size) S []
    { N with vars := fun n => K.places[n]?.elim (.int 0) (F.den N) }

/-- The strings whose order the sent question can ask. -/
structure Covers (S : List String) (N : SolverModel) : Prop where
  empty : "" ∈ S
  strings : ∀ x ∈ K.strings, x ∈ S
  values : ∀ i < F.size, (F.den N i).toStr.1 ∈ S

/-- `Q`'s term `r` is `F`'s term `i` in the sent question. -/
structure Copies (Q : TermTable) (i r : Nat) : Prop where
  lt : r < Q.size
  sort : Q.sortAt r = (F.sortAt i).code
  den : ∀ N S, K.Covers S N → Q.den (K.model dts S N) r = scodeV dts (codeOf S) (F.sortAt i) (F.den N i)

variable {dts K}

theorem Copies.le {Q Q' : TermTable} {i r : Nat} (h : K.Copies dts Q i r) (hle : Q.Le Q') : K.Copies dts Q' i r where
  lt := hle.lt h.lt
  sort := (TermTable.sortAt_le hle h.lt).trans h.sort
  den N S hS := (TermTable.den_le hle _ h.lt).trans (h.den N S hS)

variable (dts K)

/-- `Q`'s terms `rs` are `F`'s terms `is` in the sent question. -/
structure CopiesAll (Q : TermTable) (is rs : List Nat) : Prop where
  lt : ∀ r ∈ rs, r < Q.size
  sorts : rs.map Q.sortAt = is.map fun i => (F.sortAt i).code
  dens : ∀ N S, K.Covers S N → rs.map (Q.den (K.model dts S N)) = is.map fun i => scodeV dts (codeOf S) (F.sortAt i) (F.den N i)

variable {dts K}

theorem CopiesAll.length {Q : TermTable} {is rs : List Nat} (h : K.CopiesAll dts Q is rs) : rs.length = is.length := by
  simpa using congrArg List.length h.sorts

theorem CopiesAll.cons {Q Q' : TermTable} {i r : Nat} {is rs : List Nat} (hr : K.Copies dts Q i r) (hle : Q.Le Q')
    (h : K.CopiesAll dts Q' is rs) : K.CopiesAll dts Q' (i :: is) (r :: rs) where
  lt := List.forall_mem_cons.2 ⟨hle.lt hr.lt, h.lt⟩
  sorts := by rw [List.map_cons, List.map_cons, (hr.le hle).sort, h.sorts]
  dens N S hS := by rw [List.map_cons, List.map_cons, (hr.le hle).den N S hS, h.dens N S hS]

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

/-- What the numbers of `K`'s strings give each: the variables after the places'. -/
def code (codes : IdMemo String Nat fun x n => K.strings[n]? = some x) (x : String) : Option Nat :=
  (codes.find? x).map (K.places.size + ·.1)

theorem code_some {codes : IdMemo String Nat fun x n => K.strings[n]? = some x} {x : String} {n : Nat}
    (h : K.code codes x = some n) : K.sorts[n]? = none ∧ litAtOf K.strings.toList K.places.size n = some x := by
  obtain ⟨⟨m, hm⟩, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by simp [sorts], by simpa [litAtOf] using hm⟩

/-- A term built from its children's copies as its node's variant is its copy. -/
theorem copies_node {codes : IdMemo String Nat fun x n => K.strings[n]? = some x} {i : Nat} (hi : i < F.size)
    (hcall : (F.node i hi).call? = none) {c : NodeF Nat}
    (hc : NodeF.scode dts [] (K.code codes) [] ((F.node i hi).map fun j => (j, F.sortAt j)) = some c) {Q₀ Q : TermTable} {cs : List Nat}
    (hcs : K.CopiesAll dts Q₀ (F.node i hi).kids cs) (hck : c.kids = (F.node i hi).kids) (hle : Q₀.Le Q) {r : Nat}
    (hr : Q.get? r = some (c.setKids cs (by rw [hck]; exact hcs.length))) : K.Copies dts Q i r where
  lt := TermTable.get?_lt hr
  sort := by
    rw [TermTable.sortAt_get hr, NodeF.sort_setKids, NodeF.scode_sort hc, NodeF.sort_map, TermTable.sortAt_get (TermTable.get?_node hi)]
  den N S hS := by
    have hg := TermTable.get?_node hi
    have hcc : c.call? = none := by
      revert hc hcall
      cases F.node i hi <;> simp only [NodeF.map, NodeF.scode, NodeF.call?] <;> intro hcall hc
      case lit l => cases l <;> simp at hc <;> (try obtain ⟨_, -, rfl⟩ := hc) <;> (try subst hc) <;> rfl
      all_goals (try split at hc) <;> simp at hc hcall <;> subst hc <;> rfl
    rw [TermTable.den_get hr, TermTable.den_get hg, NodeF.eval_vals (NodeF.call?_setKids hcc _ _), NodeF.eval_vals hcall,
      TermTable.sortAt_get hg]
    have e := NodeF.scode_eval (M := { N with vars := fun n => K.places[n]?.elim (.int 0) (F.den N) }) (vars := K.sorts)
      (f := F.den N) (g := fun j => scodeV dts (codeOf S) (F.sortAt j) (F.den N j)) hS.empty (fun x n => code_some) hc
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
      have := congrArg (List.map fun v (_ : SolverModel) => v) ((TermTable.map_den_le hle hcs.lt _).trans (hcs.dens N S hS))
      simpa [hck, Function.comp_def] using this
    · have : ∀ s n, F.node i hi ≠ .var s n := fun s n h => by simp [h, NodeF.map, NodeF.scode] at hc
      cases hn : F.node i hi with
      | var s n => exact absurd hn (this s n)
      | ctor | app => simp [NodeF.map, NodeF.eval, Function.comp_def, Vector.toList_map]
      | _ => rfl

mutual
/-- `F`'s term `i` in the sent question: a place is its variable, and any other term is built from its own; none where
it reads a variable that is no place, or a call. -/
def copy (ids : IdMemo Nat Nat fun i n => K.places[n]? = some i) (codes : IdMemo String Nat fun x n => K.strings[n]? = some x)
    (C : Copying dts K) (i : Nat) (hi : i < F.size) :
    Option {r : Copying dts K × Nat // C.tab.Le r.1.tab ∧ K.Copies dts r.1.tab i r.2} :=
  match C.seen.find? i with
  | some r => some ⟨(C, r.1), .refl _, r.2⟩
  | none => match ids.find? i with
    | some n => some (C.keep (.var (F.sortAt i).code n.1) (TermTable.fits_of (by simp [NodeF.wants, NodeF.kids])) i fun Q r _ hr =>
        ⟨TermTable.get?_lt hr, TermTable.sortAt_get hr, fun N S _ => by
          rw [TermTable.den_get hr]
          have hs : K.sorts[n.1]? = some (F.sortAt i) := by simp [sorts, n.2]
          simp [NodeF.map, NodeF.eval, model, scodedModel, hs, n.2]⟩)
    | none =>
      let n := F.node i hi
      match hcall : n.call?, hc : NodeF.scode dts [] (K.code codes) [] (n.map fun j => (j, F.sortAt j)) with
      | none, some c => match copyAll ids codes C i hi (n.kids.attachWith _ fun _ => F.node_below hi) with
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

def copyAll (ids : IdMemo Nat Nat fun i n => K.places[n]? = some i) (codes : IdMemo String Nat fun x n => K.strings[n]? = some x)
    (C : Copying dts K) (i : Nat) (hi : i < F.size) : (ks : List {j // j < i}) →
    Option {r : Copying dts K × List Nat // C.tab.Le r.1.tab ∧ K.CopiesAll dts r.1.tab (ks.map (·.1)) r.2}
  | [] => some ⟨(C, []), .refl _, nofun, rfl, fun _ _ _ => rfl⟩
  | k :: ks => match copy ids codes C k.1 (Nat.lt_trans k.2 hi) with
    | none => none
    | some ⟨(C1, r), h1⟩ => match copyAll ids codes C1 i hi ks with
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
  holds : ∀ N S, K.Covers S N → P N → Q.Holds (K.model dts S N) x

theorem Holds.le {P : SolverModel → Prop} {Q Q' : TermTable} {x : Tm .bool} (h : K.Holds dts P Q x) (hle : Q.Le Q') :
    K.Holds dts P Q' x := ⟨h.valid.le hle, fun N S hS hP => (TermTable.Holds.le hle h.valid.1).2 (h.holds N S hS hP)⟩

theorem model_code {S : List String} {N : SolverModel} {n : Nat} {x : String} (h : K.strings[n]? = some x) :
    (K.model dts S N).vars (K.places.size + n) = .int (codeOf S x) := by
  simp [model, scodedModel, sorts, litAtOf, h]

/-- That the `n`th string comes before the next. -/
def order (P : SolverModel → Prop) (Q : TermTable) (n : Nat) (x y : String) (hx : K.strings[n]? = some x)
    (hy : K.strings[n + 1]? = some y) (h : x < y) : Build Q fun u => {r : TmIn u .bool // K.Holds dts P u r.tm} :=
  let a := G.var (t := Q) .int (K.places.size + n)
  let b := G.var (t := a.tab) .int (K.places.size + (n + 1))
  let c := G.lt (a.val.lift b.le) b.val
  ⟨c.tab, a.le.trans (b.le.trans c.le), c.val, c.val.valid, fun N S hS _ => by
    have mx := hS.strings x (Array.mem_of_getElem? hx)
    have my := hS.strings y (Array.mem_of_getElem? hy)
    rw [TermTable.Holds, TmIn.tm, G.lt_keeps _ _ _ (.refl _), TmIn.lift_id, G.var_keeps _ _ _ (b.le.trans c.le), G.var_keeps _ _ _ c.le,
      model_code hx, model_code hy]
    simp only [Val.toInt, Val.toBool, decide_eq_true_eq, codeOf, mx, my, ite_true]
    exact rank_lt mx h⟩

/-- The sent question's assertions so far. -/
structure Draft (dts : List Datatype) (K : Cut F) (P : SolverModel → Prop) where
  copying : Copying dts K
  said : Each (K.Holds dts P copying.tab)

/-- `xs` copied, and the order of the strings after them. -/
def say {P : SolverModel → Prop} (xs : List Nat)
    (h : ∀ i ∈ xs, i < F.size ∧ F.sortAt i = .bool ∧ ∀ N, P N → F.den N i = .bool true) :
    Option (Draft dts K P) :=
  let ids := numbers K.places
  let codes := numbers K.strings
  (xs.attach.foldlM (fun (s : Draft dts K P) x =>
    have hx := h x.1 x.2
    (copy ids codes s.copying x.1 hx.1).map fun r =>
    ⟨r.1.1, (s.said.weaken fun _ h => h.le r.2.1).push ⟨r.1.2⟩ ⟨⟨r.2.2.lt, by rw [r.2.2.sort, hx.2.1]⟩, fun N S hS hP => by
      rw [TermTable.Holds, r.2.2.den N S hS, hx.2.1, scodeV_bool, hx.2.2 N hP]; rfl⟩⟩)
    ⟨⟨.empty, .empty⟩, .empty⟩).map fun s =>
  (List.range K.strings.size).foldl (fun ⟨⟨tab, seen⟩, said⟩ n =>
    match hx : K.strings[n]?, hy : K.strings[n + 1]? with
    | some x, some y => if h : x < y then
        let r := order P tab n x y hx hy h
        ⟨⟨r.tab, seen.weaken fun _ _ h => h.le r.le⟩, (said.weaken fun _ h => h.le r.le).push r.val.1.tm r.val.2⟩
      else ⟨⟨tab, seen⟩, said⟩
    | _, _ => ⟨⟨tab, seen⟩, said⟩) s

end Cut

/-- What z3 is sent for the assertions `s`: strings as integers, and `str.++` and `str.len` as functions z3 may choose. -/
def Cut.Draft.script {F : TermTable} {dts : List Datatype} {K : Cut F} {P : SolverModel → Prop} (s : K.Draft dts P)
    (hP : ∀ N, P N → SelectorSorted dts N ∧ ∀ i < F.size, Val.InSort dts (F.sortAt i) (F.den N i)) : Implied P where
  tab := s.copying.tab
  script :=
    { datatypes := dts.map Datatype.code, vars := K.sorts.map SmtSort.code ++ K.strings.toList.map fun _ => .int, abstract := true,
      shows := List.range (K.places.size + K.strings.size), asserts := s.said.1.toList,
      valid := fun x hx => (s.said.2 x (Array.mem_toList_iff.1 hx)).valid }
  model N hN := by
    let S := "" :: K.strings.toList ++ (List.range F.size).map fun i => (F.den N i).toStr.1
    have hS : K.Covers S N := ⟨by simp [S], fun x hx => by simp [S, hx], fun i hi => by
      simp only [S, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact .inr (.inr ⟨i, hi, rfl⟩)⟩
    refine ⟨K.model dts S N, ⟨fun n s hn => ?_, selectorSorted_scoded (hP N hN).1⟩, fun x hx =>
      (s.said.2 x (Array.mem_toList_iff.1 hx)).holds N S hS hN⟩
    by_cases hl : n < K.places.size
    · rw [List.getElem?_append_left (by simpa [Cut.sorts] using hl)] at hn
      obtain ⟨i, hi⟩ : ∃ i, K.places[n]? = some i := ⟨_, Array.getElem?_eq_getElem hl⟩
      simp only [Cut.sorts, List.getElem?_map, Array.getElem?_toList, hi, Option.map_some, Option.some.injEq] at hn
      subst hn
      have : K.sorts[n]? = some (F.sortAt i) := by simp [Cut.sorts, hi]
      simp only [Cut.model, scodedModel, this, hi, Option.elim_some]
      exact scodeV_inSort _ _ ((hP N hN).2 i (K.valid i (Array.mem_of_getElem? hi)))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hl)
      rw [List.getElem?_append_right (by simp [Cut.sorts])] at hn
      simp only [Cut.sorts, List.length_map, Array.length_toList, Nat.add_sub_cancel_left, List.getElem?_map,
        Array.getElem?_toList] at hn
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hn
      rw [Cut.model_code hx]; trivial

end Tazuna.Smt
