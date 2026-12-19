import Tazuna.Smt.Known

namespace Tazuna.Smt

/-! A handler matches on its last argument's constructor: `apply`, a reaction's `react` and a machine's `on` on the
event. Called at a constructor the step builds, only that constructor's arm can be taken: the body read at the
constructor, folded (`Term.substC`), is one function per constructor, and a call at a known constructor calls its arm
(lambda lifting of match arms after partial evaluation; GHC's case-of-known-constructor at the call). Each handler's arms
are built once, with the equation that defines each (`Term.Arms.ok`). -/

namespace B

/-- The node `n`, folded where an operand decides it. -/
def foldNode (n : Node) : B (Tm n.sort) := match n with
  | .not a => notK ⟨a⟩
  | .and a b => andK ⟨a⟩ ⟨b⟩
  | .or a b => orK ⟨a⟩ ⟨b⟩
  | .is d k a => isK d k ⟨a⟩
  | .sel s d k j a => selF (s := s) d k j ⟨a⟩
  | n => node n

mutual
/-- The node `i` read at the arguments `as`, folded where an operand is known: a tester or selector of a constructor,
a branch on a literal, a connective with a literal. Each id is read once (the memo). -/
def substId (as : List (Σ s, Tm s)) (i : Nat) (m : SubstMemo) : B (Nat × SubstMemo) := fun st =>
  let done (r : Nat) (m : SubstMemo) (st : TermTable) : (Nat × SubstMemo) × TermTable := ((r, m.insert i r), st)
  match m[i]? with
  | some r => ((r, m), st)
  | none =>
    match h : st.get? i with
    | some (.param s p) => match (paramAt (s := s) as p) st with
      | (r, st1) => done r.id m st1
    | some (.var ..) => ((i, m), st)
    | some (.lit _) => ((i, m), st)
    | some (.ite s c a b) =>
      have h0 : c < i := TermTable.below h (by simp [NodeF.kids])
      have h1 : a < i := TermTable.below h (by simp [NodeF.kids])
      have h2 : b < i := TermTable.below h (by simp [NodeF.kids])
      match substId as c m st with
      | ((x, m), st1) => match st1.litAt? x with
        | some (.bool true) => match substId as a m st1 with
          | ((r, m), st2) => done r m st2
        | some (.bool false) => match substId as b m st1 with
          | ((r, m), st2) => done r m st2
        | _ => match substId as a m st1 with
          | ((a, m), st2) => match substId as b m st2 with
            | ((b, m), st3) => match st3.mkNode (.ite s x a b) with
              | (r, st4) => done r.id m st4
    | some (.call s b xs) =>
      match substKids as i xs.toList (fun j hj => TermTable.below h (by simp [NodeF.kids, hj])) m st with
      | ((⟨ys, _⟩, m), st1) => match st1.mkNode (.call s b ys.toArray) with
        | (r, st2) => done r.id m st2
    | some n => match substKids as i n.kids (fun j hj => TermTable.below h hj) m st with
      | ((⟨ks, hl⟩, m), st1) => match foldNode (n.setKids ks hl) st1 with
        | (r, st2) => done r.id m st2
    | none => ((i, m), st)
termination_by (i, 1, 0)
def substKids (as : List (Σ s, Tm s)) (i : Nat) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → SubstMemo → B ({rs : List Nat // rs.length = ks.length} × SubstMemo)
  | [], _, m => fun st => ((⟨[], rfl⟩, m), st)
  | k :: ks, h, m => fun st =>
    match substId as k m st with
    | ((r, m), st1) => match substKids as i ks (fun j hj => h j (List.mem_cons_of_mem _ hj)) m st1 with
      | ((⟨rs, hl⟩, m), st2) => ((⟨r :: rs, by simp [hl]⟩, m), st2)
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (h k List.mem_cons_self)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

def substC {s : SmtSort} (t : Tm s) (as : List (Σ s, Tm s)) : B (Tm s) := fun st =>
  match substId as t.id {} st with
  | ((r, _), st1) => (⟨r⟩, st1)

/-- `t` read at the arguments `as`, which a constant needs no call for. -/
def leafCall {s : SmtSort} (t : Tm s) (as : List (Σ s, Tm s)) : B (Tm s) := fun st =>
  match st.get? t.id with
  | some (.lit _) => (t, st)
  | _ => call t as st

def paramsFrom : List SmtSort → Nat → B (List (Σ s, Tm s))
  | [], _ => pure []
  | s :: ss, i => do pure (⟨s, ← param s i⟩ :: (← paramsFrom ss (i + 1)))

/-- The arm of `body`, a function of parameters of the sorts `pre` then a value of datatype `e`, at constructor `k`
whose fields have the sorts `fs`: the body read at the parameters before and at `k` built from the fields' parameters
after them, folded (`substC`). -/
def armOf {s : SmtSort} (body : Tm s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort) : B (Tm s) := do
  let ps ← paramsFrom pre 0
  let c ← ctor e k (← paramsFrom fs pre.length)
  substC body (ps ++ [⟨.dt e, c⟩])


section
open TermTable Tazuna.Ir
variable {st : TermTable}

theorem foldNode_made {n : Node} (hacc : st.accepts n = true) :
    Made st (foldNode n st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = (n.map fun j M' => T.den M' j).eval M := by
  have hv := valid_of_accepts hacc
  cases n
  case not a =>
    have ha := hv (a, some .bool) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    exact (notK_made (a := ⟨a⟩) ⟨ha.1, ha.2 _ rfl⟩).mono fun T r _ h => ⟨h.1, fun M => by rw [h.2]; rfl⟩
  case and a b =>
    have ha := hv (a, some .bool) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    have hb := hv (b, some .bool) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    exact (andK_made (a := ⟨a⟩) (b := ⟨b⟩) ⟨ha.1, ha.2 _ rfl⟩ ⟨hb.1, hb.2 _ rfl⟩).mono fun T r _ h =>
      ⟨h.1, fun M => by rw [h.2]; rfl⟩
  case or a b =>
    have ha := hv (a, some .bool) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    have hb := hv (b, some .bool) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    exact (orK_made (a := ⟨a⟩) (b := ⟨b⟩) ⟨ha.1, ha.2 _ rfl⟩ ⟨hb.1, hb.2 _ rfl⟩).mono fun T r _ h =>
      ⟨h.1, fun M => by rw [h.2]; rfl⟩
  case is d k a =>
    have ha := hv (a, some (.dt d)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    exact (isK_made (k := k) (a := ⟨a⟩) ⟨ha.1, ha.2 _ rfl⟩).mono fun T r _ h =>
      ⟨h.1, fun M => by rw [h.2]; rfl⟩
  case sel s d k j a =>
    have ha := hv (a, some (.dt d)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts])
    exact (selF_made (s := s) (k := k) (j := j) (a := ⟨a⟩) ⟨ha.1, ha.2 _ rfl⟩).mono fun T r _ h =>
      ⟨h.1, fun M => by rw [h.2]; rfl⟩
  all_goals exact TermTable.mkNode_made hacc

theorem substId_made {as : List (Σ s, Tm s)} (i : Nat) : ∀ {st : TermTable}, st.AllValid as → i < st.size →
    ∀ {m : SubstMemo}, MemoOk st as m →
    Made st (substId as i m st) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st has hi m hm
  have kids : ∀ (ks : List Nat) (hks : ∀ j ∈ ks, j < i) {st : TermTable}, st.AllValid as →
      (∀ j ∈ ks, j < st.size) → ∀ {m : SubstMemo}, MemoOk st as m →
      Made st (substKids as i ks hks m st) fun T r => Forall2 (OpensAt T as) ks r.1.1 ∧ MemoOk T as r.2 := by
    intro ks
    induction ks with
    | nil => intro _ st _ _ m hm; rw [substKids]; exact ⟨Le.refl _, fun T hT => ⟨trivial, hm.le hT⟩⟩
    | cons k ks ihk =>
      intro hks st has hlt m hm
      rw [substKids]; dsimp only
      have h1 := ih k (hks k List.mem_cons_self) has (hlt k List.mem_cons_self) hm
      generalize substId as k m st = r1 at h1
      obtain ⟨⟨r, m1⟩, st1⟩ := r1
      dsimp only at h1 ⊢
      have h2 := ihk (fun j hj => hks j (List.mem_cons_of_mem _ hj)) (has.le h1.le)
        (fun j hj => h1.le.lt (hlt j (List.mem_cons_of_mem _ hj))) (h1.here.2)
      generalize substKids as i ks _ m1 st1 = r2 at h2
      obtain ⟨⟨⟨rs, _⟩, m2⟩, st2⟩ := r2
      dsimp only at h2 ⊢
      have e1 := Made.le h1
      have e2 := Made.le h2
      exact ⟨e1.trans e2, fun T hT =>
        ⟨⟨(Made.at_ h1 (e2.trans hT)).1, (Made.at_ h2 hT).1⟩, (Made.at_ h2 hT).2⟩⟩
  -- a result `r` built from `st1` that opens `i` there: recorded in the memo
  have done : ∀ {st1 : TermTable} {m1 : SubstMemo} {r : Nat}, st.Le st1 → MemoOk st1 as m1 →
      (∀ T, st1.Le T → OpensAt T as i r) →
      Made st ((r, m1.insert i r), st1) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 :=
    fun h1 hm1 hr => ⟨h1, fun T hT => ⟨hr T hT, (hm1.le hT).insert fun T' hT' => hr T' (hT.trans hT')⟩⟩
  have same : (∀ T, st.Le T → ∀ M, T.den M i = T.den (M.at (T.dens M as)) i) →
      Made st ((i, m), st) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := fun h =>
    ⟨Le.refl _, fun T hT => ⟨⟨hT.lt hi, rfl, h T hT⟩, hm.le hT⟩⟩
  rw [substId]; dsimp only
  rcases hmi : m[i]? with _ | r
  · dsimp only
    split
    · rename_i s p hn
      have h1 := paramAt_made (s := s) has p
      generalize paramAt (s := s) as p st = r1 at h1
      obtain ⟨r, st1⟩ := r1
      refine done (Made.le h1) (hm.le (Made.le h1)) fun T hT => ?_
      have hr := Made.at_ h1 hT
      refine ⟨hr.1.1, by rw [hr.1.2, sortAt_get ((Made.le h1).trans hT _ _ hn)]; rfl, fun M => ?_⟩
      rw [hr.2 M, den_get ((Made.le h1).trans hT _ _ hn)]
      rfl
    · rename_i s n hn; exact same fun T hT M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn)]; rfl
    · rename_i l hn; exact same fun T hT M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn)]; rfl
    · rename_i s c a b hn
      have hvi : (⟨i⟩ : Tm s).Valid st := ⟨hi, sortAt_get hn⟩
      obtain ⟨vc, va, vb, den_i⟩ := ite_node hvi hn
      have k0 : c < i := below hn (by simp [NodeF.kids])
      have k1 : a < i := below hn (by simp [NodeF.kids])
      have k2 : b < i := below hn (by simp [NodeF.kids])
      have h0 := ih c k0 has vc.1 hm
      generalize substId as c m st = r0 at h0
      obtain ⟨⟨x, m0⟩, st1⟩ := r0
      dsimp only
      have e0 := Made.le h0
      have branch : ∀ (j : Nat), j < i → (⟨j⟩ : Tm s).Valid st →
          (∀ T, st1.Le T → ∀ M : SolverModel, T.den (M.at (T.dens M as)) i = T.den (M.at (T.dens M as)) j) →
          Made st (match substId as j m0 st1 with | ((r, m), st2) => ((r, m.insert i r), st2))
            fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := by
        intro j hj vj hden
        have h1 := ih j hj (has.le e0) (e0.lt vj.1) (Made.here h0).2
        generalize substId as j m0 st1 = r1 at h1
        obtain ⟨⟨r, m1⟩, st2⟩ := r1
        have e1 := Made.le h1
        dsimp only
        exact done (e0.trans e1) (Made.here h1).2 fun T hT => by
          have hr := (Made.at_ h1 hT).1
          refine ⟨hr.1, ?_, fun M => by rw [hr.2.2 M, ← hden T (e1.trans hT)]⟩
          rw [hr.2.1, (vj.le (e0.trans (e1.trans hT))).2, (hvi.le (e0.trans (e1.trans hT))).2]
      have hx0 : ∀ T, st1.Le T → ∀ M : SolverModel,
          T.den (M.at (T.dens M as)) c = T.den M x := fun T hT M => ((Made.at_ h0 hT).1.2.2 M).symm
      split
      · rename_i hl
        exact branch _ k1 va fun T hT M => by
          rw [den_i T (e0.trans hT), hx0 T hT, litAt?_den hT hl]; rfl
      · rename_i hl
        exact branch _ k2 vb fun T hT M => by
          rw [den_i T (e0.trans hT), hx0 T hT, litAt?_den hT hl]; rfl
      · have h1 := ih a k1 (has.le e0) (e0.lt va.1) (Made.here h0).2
        generalize substId as a m0 st1 = r1 at h1
        obtain ⟨⟨a', m1⟩, st2⟩ := r1
        dsimp only
        have e1 := Made.le h1
        have h2 := ih b k2 (has.le (e0.trans e1)) ((e0.trans e1).lt vb.1) (Made.here h1).2
        generalize substId as b m1 st2 = r2 at h2
        obtain ⟨⟨b', m2⟩, st3⟩ := r2
        dsimp only
        have e2 := Made.le h2
        have ox := (Made.at_ h0 (e1.trans e2)).1
        have oa := (Made.at_ h1 e2).1
        have ob := (Made.here h2).1
        have hacc : st3.accepts (.ite s x a' b') = true := accepts_of (by
          have sc := (vc.le (e0.trans (e1.trans e2))).2
          have sa := (va.le (e0.trans (e1.trans e2))).2
          have sb := (vb.le (e0.trans (e1.trans e2))).2
          simp only at sc sa sb
          simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, ox.1, oa.1, ob.1, ox.2.1, oa.2.1, ob.2.1, sc, sa, sb])
        have h3 := TermTable.mkNode_made hacc
        generalize st3.mkNode (.ite s x a' b') = r3 at h3
        obtain ⟨r, st4⟩ := r3
        have e3 := Made.le h3
        exact done (e0.trans (e1.trans (e2.trans e3))) ((Made.here h2).2.le e3) fun T hT => by
          have hr := Made.at_ h3 hT
          refine ⟨hr.1.1, by rw [hr.1.2, (hvi.le (e0.trans (e1.trans (e2.trans (e3.trans hT))))).2]; rfl,
            fun M => ?_⟩
          rw [hr.2 M, den_i T (e0.trans (e1.trans (e2.trans (e3.trans hT))))]
          simp only [NodeF.map, NodeF.eval]
          rw [(Made.at_ h0 (e1.trans (e2.trans (e3.trans hT)))).1.2.2 M,
            (Made.at_ h1 (e2.trans (e3.trans hT))).1.2.2 M, (Made.at_ h2 (e3.trans hT)).1.2.2 M]
    · rename_i s b xs hn
      have hw := wants_sorts hn (Le.refl _)
      have hbs : st.sortAt b = s := hw (b, some s) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) s rfl
      have hl' : ∀ j ∈ b :: xs.toList, j < st.size := fun j hj => by
        have := below hn (by simpa [NodeF.kids] using hj); omega
      have h1 := kids xs.toList (fun j hj => below hn (by simp [NodeF.kids, hj])) has
        (fun j hj => hl' j (List.mem_cons_of_mem _ hj)) hm
      generalize substKids as i xs.toList _ m st = r1 at h1
      obtain ⟨⟨⟨ys, _⟩, m1⟩, st1⟩ := r1
      dsimp only
      have e1 := Made.le h1
      have ho := (Made.here h1).1
      have hso := opensAt_sorts ho
      have hacc : st1.accepts (.call s b ys.toArray) = true := by
        refine accepts_of fun p hp => ?_
        simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨e1.lt (hl' b List.mem_cons_self), fun s' hs' => by
            simp only [Option.some.injEq] at hs'; subst hs'
            exact wants_sorts hn e1 (b, some s) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) s rfl⟩
        · refine ⟨hso.2 p.1 (by simpa using (List.of_mem_zip hp).1), fun s' hs' => ?_⟩
          have := (List.of_mem_zip hp).2
          simp [hs'] at this
      have h2 := TermTable.mkNode_made hacc
      generalize st1.mkNode (.call s b ys.toArray) = r2 at h2
      obtain ⟨r, st2⟩ := r2
      have e2 := Made.le h2
      exact done (e1.trans e2) ((Made.here h1).2.le e2) fun T hT => by
        have hr := Made.at_ h2 hT
        refine ⟨hr.1.1, by rw [hr.1.2, sortAt_get ((e1.trans (e2.trans hT)) _ _ hn)]; rfl, fun M => ?_⟩
        rw [hr.2 M, den_get ((e1.trans (e2.trans hT)) _ _ hn)]
        have hm : ys.map (T.den M) = xs.toList.map (T.den (M.at (T.dens M as))) :=
          (Ir.forall2_map_eq _ _ (fun x y e => e.symm) (Ir.forall2_imp (fun x y h => h.2.2 M)
            (Made.at_ h1 (e2.trans hT)).1)).symm
        simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map, Function.comp_def]
        rw [show (ys.map fun j => T.den M j) = _ from hm]
        rfl
    · rename_i n hp _ _ _ hc hn
      have hcall : n.call? = none := by
        cases e : n.call? with
        | none => rfl
        | some q => obtain ⟨s, b, xs⟩ := q; exact absurd (NodeF.call?_some e) (hc s b xs)
      have hpar : ∀ s i, n ≠ .param s i := fun s i e => hp s i e
      have hlt : ∀ j ∈ n.kids, j < st.size := fun j hj => by have := below hn hj; omega
      have h1 := kids n.kids (fun j hj => below hn hj) has hlt hm
      generalize substKids as i n.kids _ m st = r1 at h1
      obtain ⟨⟨⟨ks, hl⟩, m1⟩, st1⟩ := r1
      dsimp only
      have e1 := Made.le h1
      have hso := opensAt_sorts (Made.here h1).1
      have hacc : st1.accepts (n.setKids ks hl) = true :=
        accepts_setKids (wants_sorts hn e1) hl hso.2 hso.1
      have h2 := foldNode_made hacc
      generalize foldNode (n.setKids ks hl) st1 = r2 at h2
      obtain ⟨r, st2⟩ := r2
      have e2 := Made.le h2
      exact done (e1.trans e2) ((Made.here h1).2.le e2) fun T hT => by
        have hr := Made.at_ h2 hT
        refine ⟨hr.1.1, by rw [hr.1.2, NodeF.sort_setKids, sortAt_get ((e1.trans (e2.trans hT)) _ _ hn)],
          fun M => ?_⟩
        rw [hr.2 M, den_get ((e1.trans (e2.trans hT)) _ _ hn)]
        exact den_opens hcall hpar M _ hl (Ir.forall2_imp (fun x y h => h.2.2 M) (Made.at_ h1 (e2.trans hT)).1)
    · rename_i hn; obtain ⟨n, hn'⟩ := get?_of_lt hi; rw [hn] at hn'; cases hn'
  · exact ⟨Le.refl _, fun T hT => ⟨hm i r hmi T hT, hm.le hT⟩⟩

theorem substC_made {s : SmtSort} {t : Tm s} {as : List (Σ s, Tm s)} (ht : t.Valid st)
    (has : st.AllValid as) :
    Made st (substC t as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id := by
  unfold substC
  have h1 := substId_made t.id has ht.1 (memoOk_empty st as)
  generalize substId as t.id {} st = r1 at h1
  obtain ⟨⟨r, m⟩, st1⟩ := r1
  dsimp only
  have e := Made.le h1
  exact ⟨e, fun T hT => by
    have hr := (Made.at_ h1 hT).1
    exact ⟨⟨hr.1, by rw [hr.2.1, (ht.le (e.trans hT)).2]⟩, hr.2.2⟩⟩

theorem leafCall_made {s : SmtSort} {t : Tm s} {as : List (Σ s, Tm s)} (ht : t.Valid st)
    (has : st.AllValid as) :
    Made st (leafCall t as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id := by
  unfold leafCall
  split
  · rename_i l hn
    exact Made.pure' fun T hT => ⟨ht.le hT, fun M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn)]; rfl⟩
  · exact B.call_made ht has

theorem paramsFrom_made : (ss : List SmtSort) → (i : Nat) → ∀ {st : TermTable},
    Made st (paramsFrom ss i st) fun T ps => T.AllValid ps ∧ ps.map (·.1) = ss ∧
      ∀ M, T.dens M ps = (List.range' i ss.length).map M.params
  | [], _, _ => Made.pure' fun _ _ => ⟨by simp [AllValid], rfl, fun _ => rfl⟩
  | s :: ss, i, st => by
    simp only [paramsFrom]
    refine Made.bind' (B.param_made s i) fun p st1 h1 hp => ?_
    refine Made.bind' (paramsFrom_made ss (i + 1)) fun ps st2 h2 hps => Made.pure' fun T hT => ?_
    obtain ⟨hv, hs, hd⟩ := hps T hT
    refine ⟨?_, by simp [hs], fun M => ?_⟩
    · simp only [AllValid, List.mem_cons, forall_eq_or_imp]; exact ⟨(hp T (h2.trans hT)).1, hv⟩
    · simp only [dens, List.map_cons] at hd ⊢
      rw [(hp T (h2.trans hT)).2, hd, List.length_cons, List.range'_succ, List.map_cons]

/-- What `k`'s arm means: the body read at the parameters before and at `k` built from the fields' parameters after
them. -/
def ArmMeans {s : SmtSort} (T : TermTable) (body : Tm s) (pre : List SmtSort) (e k : Nat) (fs : List SmtSort)
    (b : Tm s) : Prop :=
  b.Valid T ∧ ∀ M, T.den M b.id = T.den (M.at ((List.range pre.length).map M.params ++
    [.ctor e k ((List.range' pre.length fs.length).map M.params)])) body.id

theorem armOf_made {s : SmtSort} {body : Tm s} (hb : body.Valid st) (pre : List SmtSort) (e k : Nat)
    (fs : List SmtSort) : Made st (armOf body pre e k fs st) fun T b => ArmMeans T body pre e k fs b := by
  simp only [armOf]
  refine Made.bind' (paramsFrom_made pre 0) fun ps st1 h1 hps => ?_
  refine Made.bind' (paramsFrom_made fs pre.length) fun xs st2 h2 hxs => ?_
  have vx := (hxs _ (Le.refl _)).1
  refine Made.bind' (B.ctor_made (d := e) (k := k) vx) fun c st3 h3 hc => ?_
  have has : st3.AllValid (ps ++ [⟨.dt e, c⟩]) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (hps _ (h2.trans h3)).1 x hx
    · simp at hx; subst hx; exact (hc _ (Le.refl _)).1
  refine (substC_made (hb.le (h1.trans (h2.trans h3))) has).mono fun T b hT h => ⟨h.1, fun M => ?_⟩
  have e4 := Made.le (substC_made (hb.le (h1.trans (h2.trans h3))) has)
  rw [h.2 M]
  congr 2
  simp only [dens, List.map_append, List.map_cons, List.map_nil]
  have hp := (hps T (h2.trans (h3.trans (e4.trans hT)))).2.2 M
  have hx := (hxs T (h3.trans (e4.trans hT))).2.2 M
  have hcm := (hc T (e4.trans hT)).2 M
  simp only [dens] at hp
  rw [hp, hcm, hx, ← (hps T (h2.trans (h3.trans (e4.trans hT)))).2.1]
  simp [List.range_eq_range']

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
