import Tazuna.Smt.Known

namespace Tazuna.Smt

open Tazuna.Ir (Forall2)

/-! A handler matches on its last argument's constructor: `apply`, a reaction's `react` and a machine's `on` on the
event. Called at a constructor the step builds, only that constructor's arm can be taken: the body read at the
constructor, folded (`Term.substC`), is one function per constructor, and a call at a known constructor calls its arm
(lambda lifting of match arms after partial evaluation; GHC's case-of-known-constructor at the call). Each handler's arms
are built once, with the equation that defines each (`Term.Arms.ok`). -/

theorem TermTable.sortAt_le {t T : TermTable} (hle : t.Le T) {j : Nat} (hj : j < t.size) : T.sortAt j = t.sortAt j :=
  (Tm.Valid.le (x := (⟨j⟩ : Tm (t.sortAt j))) ⟨hj, rfl⟩ hle).2

theorem TermTable.den_of_lit {t : TermTable} {j : Nat} (hj : j < t.size) {l : Lit} (h : (t.node j hj).lit? = some l)
    (M : SolverModel) : t.den M j = l.val :=
  TermTable.litAt?_den (TermTable.Le.refl _) (by rw [← TermTable.node_lit? hj]; exact h) M

namespace G

variable {t : TermTable} {s : SmtSort}

/-- The node `n`, folded where an operand decides it. -/
def foldNode : (n : Node) → Seg.Fits t.get? t.size n → Grown t (TmIn · n.sort)
  | .not a, h => notK ⟨a, TermTable.valid_of_fits h (p := (a, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .and a b, h => andK ⟨a, TermTable.valid_of_fits h (p := (a, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
      ⟨b, TermTable.valid_of_fits h (p := (b, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .or a b, h => orK ⟨a, TermTable.valid_of_fits h (p := (a, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
      ⟨b, TermTable.valid_of_fits h (p := (b, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .is d k a, h => isK d k ⟨a, TermTable.valid_of_fits h (p := (a, some (.dt d))) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .sel s d k j a, h => selF (s := s) d k j
      ⟨a, TermTable.valid_of_fits h (p := (a, some (.dt d))) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | n, h => node n h

theorem foldNode_den (n : Node) (h : Seg.Fits t.get? t.size n) (M : SolverModel) :
    (foldNode n h).den M = (n.map fun j M' => t.den M' j).eval M := by
  cases n
  case not a => exact notK_den _ M
  case and a b => exact andK_den _ _ M
  case or a b => exact orK_den _ _ M
  case is d k a => exact isK_den _ M
  case sel s d k j a => exact selF_den _ M
  all_goals exact node_den M

/-- The parts of an `ite` node `i`: its children below it at their sorts, and its value from theirs. -/
theorem node_ite {i : Nat} (hi : i < t.size) {c a b : Nat} (hn : t.node i hi = .ite s c a b) :
    (c < i ∧ a < i ∧ b < i) ∧ (t.sortAt c = .bool ∧ t.sortAt a = s ∧ t.sortAt b = s ∧ t.sortAt i = s) ∧
      ∀ M, t.den M i = if (t.den M c).toBool then t.den M a else t.den M b := by
  have hs : t.sortAt i = s := by rw [TermTable.sortAt_node hi, hn]; rfl
  have hk := TmIn.ite_kids (x := (⟨i, hi, hs⟩ : TmIn t s)) hn
  exact ⟨hk.2.1, ⟨hk.1.1.2, hk.1.2.1.2, hk.1.2.2.2, hs⟩, hk.2.2⟩

/-- Where the opened condition of the `ite` node `i` is the literal `v`, what opens the branch it takes opens `i`. -/
theorem opens_branch {t1 t2 : TermTable} {as : ArgsIn t} {i : Nat} (hi : i < t.size) {c a b : Nat}
    (hn : t.node i hi = .ite s c a b) (h1 : t.Le t1) (h2 : t1.Le t2) {x : Nat} (ox : Opens t1 as.args c x) {v : Bool}
    (hx : ∀ M, t1.den M x = (Lit.bool v).val) {j r : Nat} (o : Opens t2 as.args j r) (hj : j = if v then a else b) :
    Opens t2 as.args i r := fun T hT => by
  obtain ⟨hlt, ⟨sc, sa, sb, si⟩, hd⟩ := node_ite hi hn
  have hT1 : t.Le T := h1.trans (h2.trans hT)
  have e := o T hT
  subst hj
  refine ⟨e.1, ?_, fun M => ?_⟩
  · rw [e.2.1, TermTable.sortAt_le hT1 hi, si]
    cases v
    · simp only [Bool.false_eq_true, ite_false]; rw [TermTable.sortAt_le hT1 (by omega), sb]
    · simp only [ite_true]; rw [TermTable.sortAt_le hT1 (by omega), sa]
  · have ec : t.den (M.at (T.dens M as.args)) c = .bool v := by
      rw [← TermTable.den_le hT1 _ (by omega), ← (ox T (h2.trans hT)).2.2 M,
        TermTable.den_le (h2.trans hT) M (ox t1 (.refl _)).1, hx M]
      rfl
    rw [e.2.2 M, TermTable.den_le hT1 _ hi, hd, ec]
    cases v
    · simp [TermTable.den_le hT1 _ (show b < t.size by omega)]
    · simp [TermTable.den_le hT1 _ (show a < t.size by omega)]

theorem ite_fits {t1 t2 t3 : TermTable} {as : List (Σ s, Tm s)} {i : Nat} (hi : i < t.size) {c a b : Nat}
    (hn : t.node i hi = .ite s c a b) (h1 : t.Le t1) (h2 : t1.Le t2) (h3 : t2.Le t3) {x ra rb : Nat}
    (ox : Opens t1 as c x) (oa : Opens t2 as a ra) (ob : Opens t3 as b rb) :
    Seg.Fits t3.get? t3.size (.ite s x ra rb) := by
  obtain ⟨hlt, ⟨sc, sa, sb, -⟩, -⟩ := node_ite hi hn
  have ex := ox t3 (h2.trans h3)
  have ea := oa t3 h3
  have eb := ob t3 (.refl _)
  have hc3 : t3.sortAt c = .bool := by rw [TermTable.sortAt_le (h1.trans (h2.trans h3)) (by omega), sc]
  have ha3 : t3.sortAt a = s := by rw [TermTable.sortAt_le (h1.trans (h2.trans h3)) (by omega), sa]
  have hb3 : t3.sortAt b = s := by rw [TermTable.sortAt_le (h1.trans (h2.trans h3)) (by omega), sb]
  exact TermTable.fits_of (by
    simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, ex.1, ea.1, eb.1, ex.2.1, ea.2.1, eb.2.1, hc3, ha3, hb3])

/-- The `ite` node `i` rebuilt on ids that open its children opens it. -/
theorem opens_ite {t1 t2 t3 t4 : TermTable} {as : ArgsIn t} {i : Nat} (hi : i < t.size) {c a b : Nat}
    (hn : t.node i hi = .ite s c a b) (h1 : t.Le t1) (h2 : t1.Le t2) (h3 : t2.Le t3) (h4 : t3.Le t4) {x ra rb : Nat}
    (ox : Opens t1 as.args c x) (oa : Opens t2 as.args a ra) (ob : Opens t3 as.args b rb) (r : TmIn t4 s)
    (hr : ∀ M, r.den M = ((NodeF.ite s x ra rb).map fun j M' => t3.den M' j).eval M) : Opens t4 as.args i r.id := by
  obtain ⟨hlt, ⟨-, -, -, si⟩, hd⟩ := node_ite hi hn
  have h13 : t.Le t3 := h1.trans (h2.trans h3)
  refine opens_of hi (h13.trans h4) r si fun M => ?_
  have ex := (ox t3 (h2.trans h3)).2.2 M
  have ea := (oa t3 h3).2.2 M
  have eb := (ob t3 (.refl _)).2.2 M
  rw [TermTable.dens_le h13 M as.valid, TermTable.den_le h13 _ (show c < t.size by omega)] at ex
  rw [TermTable.dens_le h13 M as.valid, TermTable.den_le h13 _ (show a < t.size by omega)] at ea
  rw [TermTable.dens_le h13 M as.valid, TermTable.den_le h13 _ (show b < t.size by omega)] at eb
  rw [hr M, hd]
  simp only [NodeF.map, NodeF.eval]
  rw [ex, ea, eb]

theorem call_fits {t1 : TermTable} {as : List (Σ s, Tm s)} {i : Nat} (hi : i < t.size) {b : Nat} {xs : Array Nat}
    (hn : t.node i hi = .call s b xs) (h1 : t.Le t1) {rs : List Nat} (hr : Forall2 (Opens t1 as) xs.toList rs) :
    Seg.Fits t1.get? t1.size (.call s b rs.toArray) := by
  have hg := hn ▸ TermTable.get?_node hi
  have hso := B.opensAt_sorts (Ir.forall2_imp (fun _ _ o => o t1 (.refl _)) hr)
  refine TermTable.fits_of fun p hp => ?_
  simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · refine ⟨h1.lt (Nat.lt_trans (TermTable.below hg (by simp [NodeF.kids])) hi), fun s' hs' => ?_⟩
    simp only [Option.some.injEq] at hs'; subst hs'
    exact TermTable.wants_sorts hg h1 (b, some s) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) s rfl
  · refine ⟨hso.2 p.1 (by simpa using (List.of_mem_zip hp).1), fun s' hs' => ?_⟩
    have := (List.of_mem_zip hp).2
    simp [hs'] at this

/-- The call node `i` rebuilt on ids that open its arguments opens it. -/
theorem opens_call {t1 t2 : TermTable} {as : ArgsIn t} {i : Nat} (hi : i < t.size) {b : Nat} {xs : Array Nat}
    (hn : t.node i hi = .call s b xs) (h1 : t.Le t1) (h2 : t1.Le t2) {rs : List Nat}
    (hr : Forall2 (Opens t1 as.args) xs.toList rs) (x : TmIn t2 s)
    (hx : ∀ M, x.den M = ((NodeF.call s b rs.toArray).map fun j M' => t1.den M' j).eval M) : Opens t2 as.args i x.id :=
  opens_of hi (h1.trans h2) x (by rw [TermTable.sortAt_node hi, hn]; rfl) fun M => by
    have hg := hn ▸ TermTable.get?_node hi
    have hm : rs.map (t1.den M) = xs.toList.map (t1.den (M.at (t1.dens M as.args))) :=
      (Ir.forall2_map_eq _ _ (fun x y e => e.symm) (Ir.forall2_imp (fun x y o => (o t1 (.refl _)).2.2 M) hr)).symm
    rw [hx M, ← TermTable.den_le h1 _ hi, TermTable.den_get (h1 _ _ hg), ← TermTable.dens_le h1 M as.valid]
    simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map, Function.comp_def]
    rw [show (rs.map fun j => t1.den M j) = _ from hm]
    rfl

/-- The node at `i` rebuilt on `rs`, ids that open its children, and folded, recorded as opening `i`. -/
def foldRebuild {t1 : TermTable} (as : ArgsIn t) (i : Nat) (h1 : t.Le t1) (n : Node) (hg : t.get? i = some n)
    (r : {rs : List Nat // Forall2 (Opens t1 as.args) n.kids rs} × SubstMemo t1 as.args)
    (hc : n.call? = none) (hp : ∀ s k, n ≠ .param s k) : Grown t1 (Opened as.args i) :=
  have hl := (Ir.forall2_length r.1.2).symm
  (foldNode _ (rebuild_fits hg h1 r.1.2 hl)).bindSat (foldNode_den _ _) fun h2 x hx =>
    have o := opens_rebuild hg h1 h2 r.1.2 hl hc hp x hx
    .pure (⟨x.id, o⟩, (r.2.grow h2).set i x.id o)

mutual
/-- The node `i` read at the arguments `as`, folded where an operand is known: a tester or selector of a constructor,
a branch on a literal, a connective with a literal. Each id is read once (the memo). -/
def substId {t : TermTable} (as : ArgsIn t) (i : Nat) (hi : i < t.size) (m : SubstMemo t as.args) :
    Grown t (Opened as.args i) :=
  match m.find? i with
  | some ⟨j, o⟩ => .pure (⟨j, o⟩, m)
  | none =>
    let n := t.node i hi
    match hn : n with
    | .param .. => openParam as i hi hn m
    | .var .. | .lit _ =>
      .pure (⟨i, opens_self hi fun M => by rw [TermTable.den_node hi, TermTable.den_node hi, show t.node i hi = _ from hn]; rfl⟩, m)
    | .ite s c a b =>
      have hk := (node_ite hi hn).1
      have hc : c < i := hk.1
      have ha : a < i := hk.2.1
      have hb : b < i := hk.2.2
      (substId as c (Nat.lt_trans hc hi) m).bind fun {t1} h1 x =>
        have hx : x.1.1 < t1.size := (x.1.2 t1 (.refl _)).1
        match hl : (t1.node x.1.1 hx).lit? with
        | some (.bool true) =>
          (substId (as.lift h1) a (h1.lt (Nat.lt_trans ha hi)) x.2).bind fun h2 r =>
            have o := opens_branch hi hn h1 h2 x.1.2 (TermTable.den_of_lit hx hl) r.1.2 (by simp)
            .pure (⟨r.1.1, o⟩, r.2.set i r.1.1 o)
        | some (.bool false) =>
          (substId (as.lift h1) b (h1.lt (Nat.lt_trans hb hi)) x.2).bind fun h2 r =>
            have o := opens_branch hi hn h1 h2 x.1.2 (TermTable.den_of_lit hx hl) r.1.2 (by simp)
            .pure (⟨r.1.1, o⟩, r.2.set i r.1.1 o)
        | _ =>
          (substId (as.lift h1) a (h1.lt (Nat.lt_trans ha hi)) x.2).bind fun {t2} h2 ra =>
          (substId (as.lift (h1.trans h2)) b ((h1.trans h2).lt (Nat.lt_trans hb hi)) ra.2).bind fun {t3} h3 rb =>
          (node (.ite s x.1.1 ra.1.1 rb.1.1) (ite_fits hi hn h1 h2 h3 x.1.2 ra.1.2 rb.1.2)).bindSat
            (P := fun r => ∀ M, r.den M = ((NodeF.ite s x.1.1 ra.1.1 rb.1.1).map fun j M' => t3.den M' j).eval M)
            (node_den (t := t3)) fun h4 r hr =>
              have o := opens_ite hi hn h1 h2 h3 h4 x.1.2 ra.1.2 rb.1.2 r hr
              .pure (⟨r.id, o⟩, (rb.2.grow h4).set i r.id o)
    | .call s b xs =>
      (substKids as i hi xs.toList (fun j hj => t.node_below hi (by rw [show t.node i hi = _ from hn]; simp [NodeF.kids, hj])) m).bind
        fun {t1} h1 r =>
          (node (.call s b r.1.1.toArray) (call_fits hi hn h1 r.1.2)).bindSat
            (P := fun x => ∀ M, x.den M = ((NodeF.call s b r.1.1.toArray).map fun j M' => t1.den M' j).eval M)
            (node_den (t := t1)) fun h2 x hx =>
              have o := opens_call hi hn h1 h2 r.1.2 x hx
              .pure (⟨x.id, o⟩, (r.2.grow h2).set i x.id o)
    | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .len _
    | .cat .. | .slt .. | .ctor .. | .is .. | .sel .. | .app .. =>
      (substKids as i hi n.kids (fun j hj => t.node_below hi hj) m).bind fun h1 r =>
        foldRebuild as i h1 n (TermTable.get?_node hi) r (by rw [hn]; rfl) (fun _ _ e => by rw [hn] at e; cases e)
termination_by (i, 1, 0)
def substKids {t : TermTable} (as : ArgsIn t) (i : Nat) (hi : i < t.size) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → SubstMemo t as.args →
    Grown t fun t' => {rs : List Nat // Forall2 (Opens t' as.args) ks rs} × SubstMemo t' as.args
  | [], _, m => .pure (⟨[], trivial⟩, m)
  | k :: ks, h, m =>
    (substId as k (Nat.lt_trans (h k List.mem_cons_self) hi) m).bind fun h1 r =>
    (substKids (as.lift h1) i (h1.lt hi) ks (fun j hj => h j (List.mem_cons_of_mem _ hj)) r.2).bind fun h2 rs =>
    .pure (⟨r.1.1 :: rs.1.1, ⟨r.1.2.le h2, rs.1.2⟩⟩, rs.2)
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (h k List.mem_cons_self)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- `body` read at `as`, folded. -/
def substC (body : TmIn t s) (as : ArgsIn t) : Grown t (TmIn · s) :=
  (substId as body.id body.id_lt .empty).bind fun h1 r =>
    .pure ⟨r.1.1, (r.1.2 _ (.refl _)).1, by rw [(r.1.2 _ (.refl _)).2.1, (body.valid.le h1).2]⟩

theorem substC_den (body : TmIn t s) (as : ArgsIn t) (M : SolverModel) :
    (substC body as).den M = body.den (M.at (t.dens M as.args)) := by
  have o := (substId as body.id body.id_lt .empty).val.1.2 _ (.refl _)
  have hle := (substId as body.id body.id_lt .empty).le
  simp only [substC, Grown.bind_den, Grown.pure_den, TmIn.den]
  rw [o.2.2 M, TermTable.den_le hle _ body.id_lt, TermTable.dens_le hle M as.valid]

/-- Parameters `i`, `i + 1`, … at the sorts `ss`. -/
def paramsFrom {t : TermTable} : List SmtSort → Nat → Grown t ArgsIn
  | [], _ => .pure ⟨[], by simp [TermTable.AllValid]⟩
  | s :: ss, i =>
    (param s i).bind fun _ p => (paramsFrom ss (i + 1)).bind fun h2 ps =>
      .pure ⟨⟨s, (p.lift h2).tm⟩ :: ps.args, fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (p.lift h2).valid
        · exact ps.valid y hy⟩

theorem paramsFrom_args : (ss : List SmtSort) → (i : Nat) → {t : TermTable} →
    (paramsFrom (t := t) ss i).val.args.map (·.1) = ss ∧
      ∀ M, (paramsFrom (t := t) ss i).tab.dens M (paramsFrom (t := t) ss i).val.args = (List.range' i ss.length).map M.params
  | [], _, _ => ⟨rfl, fun _ => rfl⟩
  | s :: ss, i, t => by
    have ih := paramsFrom_args ss (i + 1) (t := (param (t := t) s i).tab)
    have hp := param_den (t := t) (s := s) i
    have hle := (paramsFrom (t := (param (t := t) s i).tab) ss (i + 1)).le
    refine ⟨by simp [paramsFrom, Grown.bind, Grown.pure, ih.1], fun M => ?_⟩
    simp only [paramsFrom, Grown.bind, Grown.pure, TermTable.dens, List.map_cons, TmIn.tm, TmIn.lift_id] at ih ⊢
    rw [ih.2 M, TermTable.den_le hle M (param (t := t) s i).val.id_lt, List.length_cons, List.range'_succ,
      List.map_cons]
    exact congrArg (· :: _) (hp M)

/-- The arm of `body`, a function of parameters of the sorts `pre` then a value of datatype `e`, at constructor `k`
whose fields have the sorts `fs`: the body read at the parameters before and at `k` built from the fields' parameters
after them, folded (`substC`). -/
def armOf (body : TmIn t s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort) : Grown t (TmIn · s) :=
  (paramsFrom pre 0).bind fun h1 ps =>
  (paramsFrom fs pre.length).bind fun h2 xs =>
  (ctor e k xs).bind fun h3 c =>
  substC (((body.lift h1).lift h2).lift h3) ⟨((ps.lift h2).lift h3).args ++ [⟨.dt e, c.tm⟩], fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact ((ps.lift h2).lift h3).valid y hy
    · simp only [List.mem_singleton] at hy; subst hy; exact c.valid⟩

theorem armOf_den (body : TmIn t s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort) (M : SolverModel) :
    (armOf body pre e k fs).den M = body.den (M.at ((List.range pre.length).map M.params ++
      [.ctor e k ((List.range' pre.length fs.length).map M.params)])) := by
  have hps := paramsFrom_args pre 0 (t := t)
  have hxs := paramsFrom_args fs pre.length (t := (paramsFrom (t := t) pre 0).tab)
  have h2 := (paramsFrom (t := (paramsFrom (t := t) pre 0).tab) fs pre.length).le
  have h3 := (ctor e k (paramsFrom (t := (paramsFrom (t := t) pre 0).tab) fs pre.length).val).le
  simp only [armOf, Grown.bind_den, substC_den, TmIn.den_lift, ArgsIn.lift_args, TermTable.dens_append]
  congr 2
  have hc := ctor_den e k (paramsFrom (t := (paramsFrom (t := t) pre 0).tab) fs pre.length).val M
  have hp := hps.2 M
  have hx := hxs.2 M
  have e1 := TermTable.dens_le (h2.trans h3) M (paramsFrom (t := t) pre 0).val.valid
  simp only [Grown.den, TmIn.den] at hc
  simp only [TermTable.dens, List.map_cons, List.map_nil, TmIn.tm] at hc hp hx e1 ⊢
  rw [hc, hx, e1, hp, List.range_eq_range']

end G

namespace B

/-- `t` read at the arguments `as`, which a constant needs no call for. -/
def leafCall {s : SmtSort} (t : Tm s) (as : List (Σ s, Tm s)) : B (Tm s) := fun st =>
  match st.get? t.id with
  | some (.lit _) => (t, st)
  | _ => call t as st

section
open TermTable Tazuna.Ir
variable {st : TermTable}

theorem leafCall_made {s : SmtSort} {t : Tm s} {as : List (Σ s, Tm s)} (ht : t.Valid st)
    (has : st.AllValid as) :
    Made st (leafCall t as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id := by
  unfold leafCall
  split
  · rename_i l hn
    exact Made.pure' fun T hT => ⟨ht.le hT, fun M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn)]; rfl⟩
  · exact B.call_made ht has

/-- What `k`'s arm means: the body read at the parameters before and at `k` built from the fields' parameters after
them. -/
def ArmMeans {s : SmtSort} (T : TermTable) (body : Tm s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort)
    (b : Tm s) : Prop :=
  b.Valid T ∧ ∀ M, T.den M b.id = T.den (M.at ((List.range pre.length).map M.params ++
    [.ctor e k ((List.range' pre.length fs.length).map M.params)])) body.id

def armOf {s : SmtSort} (body : Tm s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort) : B (Tm s) :=
  B.typed body (fun b => G.armOf b pre e k fs) TmIn.tm (pure body)

theorem armOf_made {s : SmtSort} {body : Tm s} (hb : body.Valid st) (pre : List SmtSort) (e k : Nat)
    (fs : List SmtSort) : Made st (armOf body pre e k fs st) fun T b => ArmMeans T body pre e k fs b :=
  B.typed_made hb fun T hT => ⟨(G.armOf _ pre e k fs).val.valid.le hT, fun M => by
    show T.den M (G.armOf _ pre e k fs).val.id = _
    rw [TermTable.den_le hT M (G.armOf _ pre e k fs).val.id_lt, TermTable.den_le ((G.armOf _ pre e k fs).le.trans hT) _ hb.1]
    exact G.armOf_den _ pre e k fs M⟩

end

end B

/-- Arms of `body` (a function of parameters of the sorts `pre` then a value of datatype `e`): the `k`-th, with its
fields' sorts, is `B.armOf` at them. -/
structure Arms {s : SmtSort} (body : Tm s) (pre : List SmtSort) (e : Nat) where
  arms : Array (List SmtSort × Tm s)

namespace B

/-- The arm at each constructor of `ctors`, the constructors' field sorts. -/
def armsOf {s : SmtSort} (body : Tm s) (pre : List SmtSort) (e : Nat) (ctors : List (List SmtSort)) :
    B (Arms body pre e) := do
  let as ← mapL (fun (fs, k) => do pure (fs, ← armOf body pre e k fs)) ctors.zipIdx
  pure ⟨as.toArray⟩

end B

/-- The arm of constructor `k` at the fields `xs`, where they have the arm's sorts. -/
def Arms.find? {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e) (k : Nat)
    (xs : List SmtSort) : Option (Tm s) :=
  match A.arms[k]? with
  | some (fs, b) => if fs = xs then some b else none
  | none => none

/-- `body` called at the arguments `as` and the value `t`: each constructor `t` builds calls its arm, through `t`'s
branches; any other value calls the body. -/
def Arms.call {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e)
    (as : List (Σ s, Tm s)) (t : Tm (.dt e)) : B (Tm s) := fun st =>
  match h : st.get? t.id with
  | some (.ite _ c a b) =>
    have ha : a < t.id := TermTable.below h (by simp [NodeF.kids])
    have hb : b < t.id := TermTable.below h (by simp [NodeF.kids])
    match A.call as ⟨a⟩ st with
    | (ra, st1) => match A.call as ⟨b⟩ st1 with
      | (rb, st2) => B.ite ⟨c⟩ ra rb st2
  | some (.ctor _ k xs) =>
    let xs := xs.toList.map fun x => (⟨st.sortAt x, ⟨x⟩⟩ : Σ s, Tm s)
    match A.find? k (xs.map (·.1)) with
    | some b => B.leafCall b (as ++ xs) st
    | none => B.call body (as ++ [⟨_, t⟩]) st
  | _ => B.call body (as ++ [⟨_, t⟩]) st
termination_by t.id

/-- Whether node `i` builds a constructor in some branch: where an arm can stand for the body. -/
def ctorBelow (tab : TermTable) (i : Nat) (hi : i < tab.size) : Bool :=
  match h : tab.node i hi with
  | .ctor .. => true
  | .ite _ _ a b =>
    have ha : a < i := tab.node_below hi (by simp [h, NodeF.kids])
    have hb : b < i := tab.node_below hi (by simp [h, NodeF.kids])
    ctorBelow tab a (Nat.lt_trans ha hi) || ctorBelow tab b (Nat.lt_trans hb hi)
  | _ => false
termination_by i

/-- Whether `t` builds a constructor in some branch; a handle past the table builds none. -/
def knownCtor (tab : TermTable) {d : Nat} (t : Tm (.dt d)) : Bool :=
  if hi : t.id < tab.size then ctorBelow tab t.id hi else false

/-- `body` called at the arguments `as` and the value `t`: `Arms.call` where `t` builds a constructor, else the one call. -/
def Arms.dispatch {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e)
    (as : List (Σ s, Tm s)) (t : Tm (.dt e)) : B (Tm s) := fun st =>
  if knownCtor st t then A.call as t st else B.call body (as ++ [⟨_, t⟩]) st

def lastOf {e : Nat} : (pre : List SmtSort) → (args : List (Σ s, Tm s)) → args.map (·.1) = pre ++ [.dt e] →
    List (Σ s, Tm s) × Tm (.dt e)
  | [], [⟨_, t⟩], h => ([], (List.cons.inj h).1 ▸ t)
  | _ :: pre, x :: xs, h => let (as, t) := lastOf pre xs (List.cons.inj h).2; (x :: as, t)
  | [], [], h | _ :: _, [], h => absurd h (by simp)
  | [], _ :: _ :: _, h => absurd h (by simp)

/-- Arms of a handler's result and application condition, a function of parameters of the sorts `ss`: the last one
of datatype `e`, after those of the sorts `pre`. -/
structure LastArms {s : SmtSort} (ss : List SmtSort) (out : Tm s) (fits : Tm .bool) where
  pre : List SmtSort
  e : Nat
  sorts : ss = pre ++ [.dt e]
  out : Arms out pre e
  fits : Arms fits pre e

/-- `out` called at `args` through the arms where the last argument builds a constructor. -/
def LastArms.callOut {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool} (A : LastArms ss out fits)
    (args : List (Σ s, Tm s)) (h : args.map (·.1) = ss) : B (Tm s) :=
  let (as, t) := lastOf A.pre args (h.trans A.sorts)
  A.out.dispatch as t

/-- `fits` called at `args` likewise; a constant stays a constant. -/
def LastArms.callFits {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool} (A : LastArms ss out fits)
    (args : List (Σ s, Tm s)) (h : args.map (·.1) = ss) : B (Tm .bool) := fun st =>
  match st.litAt? fits.id with
  | some _ => (fits, st)
  | none => let (as, t) := lastOf A.pre args (h.trans A.sorts); A.fits.dispatch as t st

section
open TermTable Tazuna.Ir
variable {st : TermTable}

theorem B.ArmMeans.le {s : SmtSort} {t T : TermTable} {body : Tm s} {pre : List SmtSort} {e k : Nat}
    {fs : List SmtSort} {b : Tm s} (hbody : body.Valid t) (h : B.ArmMeans t body pre e k fs b) (hle : t.Le T) :
    B.ArmMeans T body pre e k fs b :=
  ⟨h.1.le hle, fun M => by rw [den_le hle M h.1.1, den_le hle _ hbody.1]; exact h.2 M⟩

/-- Each arm means what `B.armOf` builds: the body read at its constructor. -/
def Arms.Ok {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} (T : TermTable) (A : Arms body pre e) : Prop :=
  body.Valid T ∧ ∀ k fs b, A.arms[k]? = some (fs, b) → B.ArmMeans T body pre e k fs b

theorem Arms.Ok.le {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} {t T : TermTable} {A : Arms body pre e}
    (h : A.Ok t) (hle : t.Le T) : A.Ok T :=
  ⟨h.1.le hle, fun k fs b hk => (h.2 k fs b hk).le h.1 hle⟩

theorem armsOf_made {s : SmtSort} {body : Tm s} (hb : body.Valid st) (pre : List SmtSort) (e : Nat)
    (ctors : List (List SmtSort)) : Made st (B.armsOf body pre e ctors st) fun T A => A.Ok T := by
  unfold B.armsOf
  refine Made.bind' (B.mapL_made (st0 := st) (P := fun c T y => y.1 = c.1 ∧ B.ArmMeans T body pre e c.2 c.1 y.2)
    (Le.refl _) ctors.zipIdx fun c _ st' h' => ?_) fun as st1 h1 has => Made.pure' fun T hT => ⟨hb.le (h1.trans hT), ?_⟩
  · obtain ⟨fs, k⟩ := c
    exact Made.bind' (B.armOf_made (hb.le h') pre e k fs) fun b st2 h2 hb' => Made.pure' fun T hT => ⟨rfl, hb' T hT⟩
  · intro k fs b hk
    simp only [List.getElem?_toArray] at hk
    obtain ⟨c, hc, hr⟩ := forall2_getElem? (Forall2.inv (fun a b h => h) (has T hT)) hk
    simp only [List.getElem?_zipIdx, Option.map_eq_some_iff] at hc
    obtain ⟨fs', -, rfl⟩ := hc
    obtain ⟨rfl, hm⟩ := hr
    simpa using hm

theorem Arms.find?_spec {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} {A : Arms body pre e} {k : Nat}
    {xs : List SmtSort} {b : Tm s} (h : A.find? k xs = some b) : A.arms[k]? = some (xs, b) := by
  unfold Arms.find? at h
  split at h
  · rename_i fs b' hk
    split at h
    · rename_i hfs; cases h; subst hfs; exact hk
    · cases h
  · cases h

theorem params_append_left (M : SolverModel) {u w : List Val} :
    (List.range u.length).map (M.at (u ++ w)).params = u := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [SolverModel.at, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]

theorem params_append_right (M : SolverModel) {u w : List Val} :
    (List.range' u.length w.length).map (M.at (u ++ w)).params = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [SolverModel.at, List.getElem?_append_right, List.getElem?_eq_getElem h2]

theorem Arms.call_made {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} {A : Arms body pre e}
    {as : List (Σ s, Tm s)} (hpre : as.map (·.1) = pre) (t : Tm (.dt e)) : ∀ {st : TermTable}, A.Ok st →
    st.AllValid as → t.Valid st →
    Made st (A.call as t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M (as ++ [⟨_, t⟩]))) body.id := by
  obtain ⟨i⟩ := t
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st hA has ht
  have hi : i < st.size := ht.1
  have hat : st.AllValid (as ++ [⟨.dt e, ⟨i⟩⟩]) := by
    intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact has x hx
    · simp at hx; subst hx; exact ht
  have dflt : Made st (B.call body (as ++ [⟨.dt e, ⟨i⟩⟩]) st) fun T r => r.Valid T ∧ ∀ M,
      T.den M r.id = T.den (M.at (T.dens M (as ++ [⟨.dt e, ⟨i⟩⟩]))) body.id := B.call_made hA.1 hat
  rw [Arms.call]
  split
  · rename_i c a b hn
    · obtain ⟨hc, ha, hb, hd⟩ := B.ite_node ht hn
      dsimp only
      have g1 := ih a (below hn (by simp [NodeF.kids])) hA has ha
      generalize A.call as ⟨a⟩ st = r1 at g1
      obtain ⟨ra, st1⟩ := r1
      dsimp only
      have h1 := Made.le g1
      have g2 := ih b (below hn (by simp [NodeF.kids])) (hA.le h1) (has.le h1) (hb.le h1)
      generalize A.call as ⟨b⟩ st1 = r2 at g2
      obtain ⟨rb, st2⟩ := r2
      dsimp only
      have h2 := Made.le g2
      have g3 := B.ite_made (hc.le (h1.trans h2)) ((g1.2 _ h2).1) (g2.2 _ (Le.refl _)).1
      refine Made.of_le (h1.trans h2) <| g3.mono fun T r hT h => ⟨h.1, fun M => ?_⟩
      have e3 := Made.le g3
      rw [h.2, (g1.2 T (h2.trans (e3.trans hT))).2, (g2.2 T (e3.trans hT)).2]
      simp only [dens, List.map_append, List.map_cons, List.map_nil]
      rw [hd T (h1.trans (h2.trans (e3.trans hT))) M]
      split <;> rfl
  · rename_i d' k xs hn
    rw [B.ctor_dt ht hn] at hn
    dsimp only
    split
    · rename_i b hf
      have hm := (hA.2 k _ b (Arms.find?_spec hf))
      have hxs : st.AllValid (as ++ xs.toList.map fun x => ⟨st.sortAt x, ⟨x⟩⟩) := by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact has x hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨show y < st.size by
            have h1 : y < i := below hn (by simpa [NodeF.kids] using hy)
            have h2 : i < st.size := ht.1
            omega, rfl⟩
      refine (B.leafCall_made hm.1 hxs).mono fun T r hT h => ⟨h.1, fun M => ?_⟩
      have hle := (Made.le (B.leafCall_made hm.1 hxs)).trans hT
      rw [h.2, (hm.le hA.1 hle).2]
      simp only [SolverModel.at_at]
      have hu : pre.length = (T.dens M as).length := by simp [dens, ← hpre]
      have hw : (List.map (fun x => x.fst) (xs.toList.map fun x => (⟨st.sortAt x, ⟨x⟩⟩ : Σ s, Tm s))).length =
          (T.dens M (xs.toList.map fun x => (⟨st.sortAt x, ⟨x⟩⟩ : Σ s, Tm s))).length := by
        simp [dens]
      have hti : T.den M i = .ctor e k (T.dens M (xs.toList.map fun x => (⟨st.sortAt x, ⟨x⟩⟩ : Σ s, Tm s))) := by
        rw [den_get (hle _ _ hn)]; simp [dens, NodeF.map, NodeF.eval]
      rw [dens_append, hu, hw, params_append_left, params_append_right, dens_append,
        show T.dens M [⟨SmtSort.dt e, ⟨i⟩⟩] = [T.den M i] from rfl, hti]
    · exact dflt
  · exact dflt

theorem Arms.dispatch_made {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} {A : Arms body pre e}
    {as : List (Σ s, Tm s)} (hpre : as.map (·.1) = pre) {t : Tm (.dt e)} (hA : A.Ok st)
    (has : st.AllValid as) (ht : t.Valid st) :
    Made st (A.dispatch as t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M (as ++ [⟨_, t⟩]))) body.id := by
  unfold Arms.dispatch
  split
  · exact A.call_made hpre t hA has ht
  · refine B.call_made hA.1 ?_
    intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact has x hx
    · simp at hx; subst hx; exact ht

theorem lastOf_eq {e : Nat} : (pre : List SmtSort) → (args : List (Σ s, Tm s)) → (h : args.map (·.1) = pre ++ [.dt e]) →
    args = (lastOf pre args h).1 ++ [⟨_, (lastOf pre args h).2⟩] ∧ (lastOf pre args h).1.map (·.1) = pre
  | [], [⟨s, t⟩], h => by
    obtain rfl : s = .dt e := (List.cons.inj h).1
    exact ⟨rfl, rfl⟩
  | _ :: pre, x :: xs, h => by
    obtain ⟨h1, h2⟩ := lastOf_eq pre xs (List.cons.inj h).2
    exact ⟨by conv => lhs; rw [h1]
              rfl, by simp only [lastOf, List.map_cons, h2, (List.cons.inj h).1]⟩
  | [], [], h | _ :: _, [], h => absurd h (by simp)
  | [], _ :: _ :: _, h => absurd h (by simp)

/-- Both arms of a handler mean what they are built as. -/
def LastArms.Ok {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool} (T : TermTable)
    (A : LastArms ss out fits) : Prop :=
  A.out.Ok T ∧ A.fits.Ok T

theorem LastArms.Ok.le {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool} {t T : TermTable}
    {A : LastArms ss out fits} (h : A.Ok t) (hle : t.Le T) : A.Ok T :=
  ⟨h.1.le hle, h.2.le hle⟩

theorem LastArms.callOut_made {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool}
    {A : LastArms ss out fits} (hA : A.Ok st) {args : List (Σ s, Tm s)} (h : args.map (·.1) = ss)
    (has : st.AllValid args) :
    Made st (A.callOut args h st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) out.id := by
  obtain ⟨h1, h2⟩ := lastOf_eq A.pre args (h.trans A.sorts)
  unfold LastArms.callOut
  have has' : st.AllValid ((lastOf A.pre args (h.trans A.sorts)).1 ++
      [⟨_, (lastOf A.pre args (h.trans A.sorts)).2⟩]) := h1 ▸ has
  refine (A.out.dispatch_made h2 hA.1 (fun x hx => has' x (List.mem_append_left _ hx))
    (has' _ (List.mem_append_right _ List.mem_cons_self))).mono fun T r _ hr => ⟨hr.1, fun M => ?_⟩
  rw [hr.2, ← h1]

theorem LastArms.callFits_made {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool}
    {A : LastArms ss out fits} (hA : A.Ok st) {args : List (Σ s, Tm s)} (h : args.map (·.1) = ss)
    (has : st.AllValid args) :
    Made st (A.callFits args h st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) fits.id := by
  obtain ⟨h1, h2⟩ := lastOf_eq A.pre args (h.trans A.sorts)
  unfold LastArms.callFits
  split
  · rename_i b hl
    exact Made.pure' fun T hT => ⟨hA.2.1.le hT, fun M => by rw [litAt?_den hT hl, litAt?_den hT hl]⟩
  · have has' : st.AllValid ((lastOf A.pre args (h.trans A.sorts)).1 ++
        [⟨_, (lastOf A.pre args (h.trans A.sorts)).2⟩]) := h1 ▸ has
    refine (A.fits.dispatch_made h2 hA.2 (fun x hx => has' x (List.mem_append_left _ hx))
      (has' _ (List.mem_append_right _ List.mem_cons_self))).mono fun T r _ hr => ⟨hr.1, fun M => ?_⟩
    rw [hr.2, ← h1]

end

end Tazuna.Smt
