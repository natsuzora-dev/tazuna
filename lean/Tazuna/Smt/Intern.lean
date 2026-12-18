import Tazuna.Smt.TermTable

/-! The bridge from trees to the table, for terms the encoder still builds as trees. It walks a tree once per
`shared` term, which it finds again by its hash and `Term.same`: it rests on the `shared` markers and on pointer
identity, as `Term.extract` did, until the encoder builds through the table and the bridge goes. -/

namespace Tazuna.Smt

namespace Term

mutual
/-- The tree with each `shared` marker dropped: what the table holds of it. -/
def strip {s : SmtSort} : Term s → Term s
  | .shared _ t => t.strip
  | .not a => .not a.strip
  | .and a b => .and a.strip b.strip
  | .or a b => .or a.strip b.strip
  | .ite c a b => .ite c.strip a.strip b.strip
  | .eq a b => .eq a.strip b.strip
  | .lt a b => .lt a.strip b.strip
  | .le a b => .le a.strip b.strip
  | .add a b => .add a.strip b.strip
  | .sub a b => .sub a.strip b.strip
  | .mul a b => .mul a.strip b.strip
  | .div a b => .div a.strip b.strip
  | .mod a b => .mod a.strip b.strip
  | .len a => .len a.strip
  | .cat a b => .cat a.strip b.strip
  | .slt a b => .slt a.strip b.strip
  | .ctor d k args => .ctor d k (Term.strips args)
  | .is d k a => .is d k a.strip
  | .sel d k j a => .sel d k j a.strip
  | .app f args => .app f args.strip
  | .call b args => .call b.strip (Term.strips args)
  | .var n => .var n
  | .int n => .int n
  | .str x => .str x
  | .bool b => .bool b
  | .param i => .param i
def strips : List (Σ s, Term s) → List (Σ s, Term s)
  | [] => []
  | ⟨_, t⟩ :: ts => ⟨_, t.strip⟩ :: Term.strips ts
def _root_.Tazuna.Smt.IntArgs.strip {n : Nat} : IntArgs n → IntArgs n
  | .nil => .nil
  | .cons a as => .cons a.strip as.strip
end

mutual
@[simp] theorem denote_strip (M : SolverModel) {s : SmtSort} : (t : Term s) → t.strip.denote M = t.denote M
  | .shared _ t => by simp only [strip, Term.denote, denote_strip M t]
  | .not a | .len a | .is _ _ a => by simp only [strip, Term.denote, denote_strip M a]
  | .sel _ _ _ a => by simp only [strip, Term.denote, denote_strip M a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => by simp only [strip, Term.denote, denote_strip M a, denote_strip M b]
  | .ite c a b => by simp only [strip, Term.denote, denote_strip M c, denote_strip M a, denote_strip M b]
  | .ctor _ _ args => by simp only [strip, Term.denote, denotes_strips M args]
  | .app _ args => by simp only [strip, Term.denote, IntArgs.denotes_strip M args]
  | .call b args => by
    simp only [strip, Term.denote, denotes_strips M args]
    exact denote_strip _ b
  | .var _ | .int _ | .str _ | .bool _ | .param _ => rfl
theorem denotes_strips (M : SolverModel) : (ts : List (Σ s, Term s)) → Term.denotes M (Term.strips ts) = Term.denotes M ts
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [strips, Term.denotes, denote_strip M t, denotes_strips M ts]
theorem _root_.Tazuna.Smt.IntArgs.denotes_strip (M : SolverModel) {n : Nat} :
    (ts : IntArgs n) → ts.strip.denotes M = ts.denotes M
  | .nil => rfl
  | .cons t ts => by simp only [IntArgs.strip, IntArgs.denotes, denote_strip M t, IntArgs.denotes_strip M ts]
end

end Term

/-- The ids the bridge gave `shared` terms, each found by its hash. -/
abbrev InternMemo := SharedMap Nat

/-- Each id the memo holds is in `t` and holds the tree of its term. -/
abbrev InternMemo.Ok (t : TermTable) (c : InternMemo) : Prop :=
  SharedMap.Ok (fun x i => i < t.size ∧ t.unfold i = ⟨x.1, x.2.strip⟩) c

theorem SharedMap.Ok.mono {α : Type} {P Q : (Σ s, Term s) → α → Prop} {c : SharedMap α} (h : c.Ok P)
    (hq : ∀ x a, P x a → Q x a) : c.Ok Q :=
  fun h' l hl p hp => hq _ _ (h h' l hl p hp)

theorem InternMemo.Ok.le {t t' : TermTable} {c : InternMemo} (h : c.Ok t) (hle : t.Le t') : c.Ok t' :=
  SharedMap.Ok.mono h fun _ _ ⟨hi, he⟩ => ⟨hle.lt hi, (TermTable.unfold_le hle hi).trans he⟩

theorem InternMemo.ok_empty (t : TermTable) : ({} : InternMemo).Ok t := by
  exact SharedMap.ok_empty

theorem InternMemo.find?_ok {t : TermTable} {c : InternMemo} (hc : c.Ok t) {h : UInt64} {s : SmtSort} {u : Term s}
    {i : Nat} (hf : c.find? h u = some i) : i < t.size ∧ t.unfold i = ⟨s, u.strip⟩ :=
  SharedMap.find?_ok (P := fun x i => i < t.size ∧ t.unfold i = ⟨x.1, x.2.strip⟩) hc hf

theorem InternMemo.add_ok {t : TermTable} {c : InternMemo} (hc : c.Ok t) (h : UInt64) {s : SmtSort} {u : Term s}
    {i : Nat} (hi : i < t.size ∧ t.unfold i = ⟨s, u.strip⟩) : InternMemo.Ok t (c.add h u i) :=
  SharedMap.add_ok (P := fun x i => i < t.size ∧ t.unfold i = ⟨x.1, x.2.strip⟩) hc h hi

/-- What the bridge threads: the table and the memo true of it. -/
structure Interning where
  tab : TermTable
  memo : InternMemo
  ok : memo.Ok tab

/-- `st` grown to hold `x` at an id. -/
abbrev Interned (st : Interning) (x : Σ s, Term s) :=
  {r : Interning × Nat // st.tab.Le r.1.tab ∧ r.2 < r.1.tab.size ∧ r.1.tab.unfold r.2 = ⟨x.1, x.2.strip⟩}

/-- `st` grown to hold each of `xs` at an id. -/
abbrev InternedAll (st : Interning) (xs : List (Σ s, Term s)) :=
  {r : Interning × List Nat // st.tab.Le r.1.tab ∧ (∀ i ∈ r.2, i < r.1.tab.size) ∧ r.2.map r.1.tab.unfold = Term.strips xs}

namespace Interning

/-- The node of `op` and sort `s` over `kids`, whose trees are `ks`. It takes `st` apart first, so the table is
unshared when `mk` grows it. -/
def node (st : Interning) (op : Op) (s : SmtSort) (kids : List Nat) (ks : List (Σ s, Term s))
    (hlt : ∀ j ∈ kids, j < st.tab.size) (hk : kids.map st.tab.unfold = ks) (hf : op.fits s (ks.map (·.1)) = true) :
    {r : Interning × Nat // st.tab.Le r.1.tab ∧ r.2 < r.1.tab.size ∧ r.1.tab.unfold r.2 = op.build s ks} :=
  match st with
  | ⟨tab, memo, ok⟩ =>
    have ha : tab.accepts op s kids.toArray = true := by
      simp only [TermTable.accepts, Bool.and_eq_true, List.all_toArray, List.all_eq_true,
        decide_eq_true_eq]
      refine ⟨hlt, ?_⟩
      have : kids.map tab.sortAt = ks.map (·.1) := by
        rw [← hk, List.map_map]; exact List.map_congr_left fun j _ => TermTable.sortAt_eq _ j
      rw [this]; exact hf
    match h : tab.mk op s kids.toArray ha with
    | ⟨(tab', i), hm⟩ => ⟨(⟨tab', memo, ok.le hm.1⟩, i), hm.1, TermTable.get?_lt hm.2, by
        have e := tab.unfold_mk op s kids.toArray ha
        rw [h] at e
        simpa only [List.toList_toArray, hk] using e⟩

theorem lift {st st' : Interning} (h : st.tab.Le st'.tab) {i : Nat} (hi : i < st.tab.size) :
    i < st'.tab.size ∧ st'.tab.unfold i = st.tab.unfold i :=
  ⟨h.lt hi, TermTable.unfold_le h hi⟩

/-- What interning `x` from `st` gives: `st'` holds `x` at `i`. -/
abbrev Holds (st st' : Interning) (i : Nat) (x : Σ s, Term s) : Prop :=
  st.tab.Le st'.tab ∧ i < st'.tab.size ∧ st'.tab.unfold i = ⟨x.1, x.2.strip⟩

/-- A node of one child, at `ia` in `s1`. Its states are arguments only for the proofs, so it is inlined and
none of them stays alive past the child's interning. -/
@[inline] def node1 {st : Interning} {s₁ : SmtSort} {a : Term s₁} {x : Σ s, Term s} (op : Op) (s1 : Interning)
    (ia : Nat) (ha : Holds st s1 ia ⟨s₁, a⟩) (hf : op.fits x.1 [s₁] = true)
    (hb : op.build x.1 [⟨s₁, a.strip⟩] = ⟨x.1, x.2.strip⟩) : Interned st x :=
  match s1.node op x.1 [ia] [⟨s₁, a.strip⟩] (by simpa using ha.2.1) (by simpa using ha.2.2) hf with
  | ⟨r, hr⟩ => ⟨r, ha.1.trans hr.1, hr.2.1, hr.2.2.trans hb⟩

/-- A node of two children, interned left to right, at `ia` and `ib`, the last in `s2`. -/
@[inline] def node2 {st s1 : Interning} {s₁ s₂ : SmtSort} {a : Term s₁} {b : Term s₂} {x : Σ s, Term s} (op : Op)
    (s2 : Interning) (ia ib : Nat) (ha : Holds st s1 ia ⟨s₁, a⟩) (hb : Holds s1 s2 ib ⟨s₂, b⟩)
    (hf : op.fits x.1 [s₁, s₂] = true)
    (hbd : op.build x.1 [⟨s₁, a.strip⟩, ⟨s₂, b.strip⟩] = ⟨x.1, x.2.strip⟩) : Interned st x :=
  have la := lift hb.1 ha.2.1
  match s2.node op x.1 [ia, ib] [⟨s₁, a.strip⟩, ⟨s₂, b.strip⟩]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro j hj; rcases hj with rfl | rfl; exact la.1; exact hb.2.1)
      (by simp [la.2, ha.2.2, hb.2.2]) hf with
  | ⟨r, hr⟩ => ⟨r, ha.1.trans (hb.1.trans hr.1), hr.2.1, hr.2.2.trans hbd⟩

/-- A node of three children, interned left to right. -/
@[inline] def node3 {st s1 s2 : Interning} {s₁ s₂ s₃ : SmtSort} {a : Term s₁} {b : Term s₂} {c : Term s₃}
    {x : Σ s, Term s} (op : Op) (s3 : Interning) (ia ib ic : Nat) (ha : Holds st s1 ia ⟨s₁, a⟩)
    (hb : Holds s1 s2 ib ⟨s₂, b⟩) (hc : Holds s2 s3 ic ⟨s₃, c⟩) (hf : op.fits x.1 [s₁, s₂, s₃] = true)
    (hbd : op.build x.1 [⟨s₁, a.strip⟩, ⟨s₂, b.strip⟩, ⟨s₃, c.strip⟩] = ⟨x.1, x.2.strip⟩) : Interned st x :=
  have la := lift (hb.1.trans hc.1) ha.2.1
  have lb := lift hc.1 hb.2.1
  match s3.node op x.1 [ia, ib, ic] [⟨s₁, a.strip⟩, ⟨s₂, b.strip⟩, ⟨s₃, c.strip⟩]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro j hj; rcases hj with rfl | rfl | rfl; exact la.1; exact lb.1; exact hc.2.1)
      (by simp [la.2, lb.2, ha.2.2, hb.2.2, hc.2.2]) hf with
  | ⟨r, hr⟩ => ⟨r, ha.1.trans (hb.1.trans (hc.1.trans hr.1)), hr.2.1, hr.2.2.trans hbd⟩

/-- A leaf. -/
@[inline] def leaf {x : Σ s, Term s} (op : Op) (st : Interning) (hf : op.fits x.1 [] = true)
    (hb : op.build x.1 [] = ⟨x.1, x.2.strip⟩) : Interned st x :=
  match st.node op x.1 [] [] (by simp) rfl hf with
  | ⟨r, hr⟩ => ⟨r, hr.1, hr.2.1, hr.2.2.trans hb⟩

mutual
/-- `x` interned: a `shared` term the memo holds is its id, read again only where it holds none. Each result is
taken apart before the next step, so the table and memo stay unshared and grow in place. -/
def intern (st : Interning) {s : SmtSort} : (x : Term s) → Interned st ⟨s, x⟩
  | .shared h u => match hf : st.memo.find? h u with
    | some i => ⟨(st, i), TermTable.Le.refl _, (InternMemo.find?_ok st.ok hf).1, by
        simp only [Term.strip]; exact (InternMemo.find?_ok st.ok hf).2⟩
    | none => match intern st u with
      | ⟨(⟨tab, memo, ok⟩, i), hr⟩ => ⟨(⟨tab, memo.add h u i, InternMemo.add_ok ok h ⟨hr.2.1, hr.2.2⟩⟩, i), hr.1,
          hr.2.1, by simp only [Term.strip]; exact hr.2.2⟩
  | .var n => leaf (.var n) st (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .param i => leaf (.param i) st (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .int n => leaf (.int n) st (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .str x => leaf (.str x) st (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .bool b => leaf (.bool b) st (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .not a => match intern st a with
    | ⟨(s1, ia), ha⟩ => node1 .not s1 ia ha (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .len a => match intern st a with
    | ⟨(s1, ia), ha⟩ => node1 .len s1 ia ha (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .is d k a => match intern st a with
    | ⟨(s1, ia), ha⟩ => node1 (.is d k) s1 ia ha (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .sel d k j a => match intern st a with
    | ⟨(s1, ia), ha⟩ => node1 (.sel d k j) s1 ia ha (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .and a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .and s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .or a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .or s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .eq a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .eq s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .lt a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .lt s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .le a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .le s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .add a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .add s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .sub a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .sub s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .mul a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .mul s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .div a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .div s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .mod a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .mod s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .cat a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .cat s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .slt a b => match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ => node2 .slt s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .ite c a b => match intern st c with
    | ⟨(s1, ic), hc⟩ => match intern s1 a with
      | ⟨(s2, ia), ha⟩ => match intern s2 b with
        | ⟨(s3, ib), hb⟩ => node3 .ite s3 ic ia ib hc ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip])
  | .app .cat (.cons a (.cons b .nil)) =>
    match intern st a with
    | ⟨(s1, ia), ha⟩ => match intern s1 b with
      | ⟨(s2, ib), hb⟩ =>
        node2 (.app 0) s2 ia ib ha hb (by simp [Op.fits]) (by simp [Op.build, Term.strip, IntArgs.strip])
  | .app .len (.cons a .nil) => match intern st a with
    | ⟨(s1, ia), ha⟩ => node1 (.app 1) s1 ia ha (by simp [Op.fits]) (by simp [Op.build, Term.strip, IntArgs.strip])
  | .ctor d k args => match internAll st args with
    | ⟨(s1, is), hs⟩ => match s1.node (.ctor d k) (.dt d) is (Term.strips args) hs.2.1 hs.2.2 (by simp [Op.fits]) with
      | ⟨r, hr⟩ => ⟨r, hs.1.trans hr.1, hr.2.1, hr.2.2.trans (by simp [Op.build, Term.strip])⟩
  | .call b args => match intern st b with
    | ⟨(s1, ib), hb⟩ => match internAll s1 args with
      | ⟨(s2, is), hs⟩ =>
        have hb : Holds st s1 ib ⟨_, b⟩ := hb
        have hs : s1.tab.Le s2.tab ∧ (∀ i ∈ is, i < s2.tab.size) ∧ is.map s2.tab.unfold = Term.strips args := hs
        have lb := lift hs.1 hb.2.1
        match s2.node .call s (ib :: is) (⟨_, b.strip⟩ :: Term.strips args)
            (by simp only [List.mem_cons]; intro j hj; rcases hj with rfl | hj; exact lb.1; exact hs.2.1 j hj)
            (by simp only [List.map_cons, lb.2, hb.2.2, hs.2.2]) (by simp [Op.fits]) with
        | ⟨r, hr⟩ => ⟨r, hb.1.trans (hs.1.trans hr.1), hr.2.1, hr.2.2.trans (by simp [Op.build, Term.strip])⟩
/-- Each of `xs` interned, left to right. -/
def internAll (st : Interning) : (xs : List (Σ s, Term s)) → InternedAll st xs
  | [] => ⟨(st, []), TermTable.Le.refl _, by simp, by simp [Term.strips]⟩
  | ⟨_, x⟩ :: xs => match intern st x with
    | ⟨(s1, i), h⟩ => match internAll s1 xs with
      | ⟨(s2, is), hs⟩ =>
        have h : Holds st s1 i ⟨_, x⟩ := h
        have hs : s1.tab.Le s2.tab ∧ (∀ i ∈ is, i < s2.tab.size) ∧ is.map s2.tab.unfold = Term.strips xs := hs
        have l := lift hs.1 h.2.1
        ⟨(s2, i :: is), h.1.trans hs.1,
          by simp only [List.mem_cons]; intro j hj; rcases hj with rfl | hj; exact l.1; exact hs.2.1 j hj,
          by simp only [List.map_cons, l.2, h.2.2, hs.2.2, Term.strips]⟩
end

end Interning

/-- `ts` added to `t`, each at an id that holds its tree without `shared` markers. A `shared` term is interned once
per call where the memo finds it by its pointer, so callers merge equal terms first (`TreeScript.shared`). -/
def TermTable.internAll (t : TermTable) (ts : List (Term .bool)) :
    {r : TermTable × List (Tm .bool) // t.Le r.1 ∧ (∀ x ∈ r.2, x.id < r.1.size) ∧
      r.2.map (r.1.unfold ·.id) = ts.map fun a => ⟨.bool, a.strip⟩} :=
  let xs : List (Σ s, Term s) := ts.map (⟨_, ·⟩)
  let r := Interning.internAll ⟨t, {}, InternMemo.ok_empty t⟩ xs
  ⟨(r.1.1.tab, r.1.2.map (⟨·⟩)), r.2.1, by simpa using r.2.2.1, by
    have h := r.2.2.2
    have e : ∀ ts : List (Term .bool), Term.strips (ts.map (⟨_, ·⟩)) = ts.map fun a => ⟨.bool, a.strip⟩ := by
      intro ts; induction ts with
      | nil => rfl
      | cons a ts ih => simp [Term.strips, ih]
    simp only [List.map_map, Function.comp_def]
    rw [h]; exact e ts⟩

end Tazuna.Smt
