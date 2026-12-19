import Tazuna.Smt.Known

namespace Tazuna.Smt

/-! A handler matches on its last argument's constructor: `apply`, a reaction's `react` and a machine's `on` on the
event. Called at a constructor the step builds, only that constructor's arm can be taken: the body read at the
constructor, folded (`Term.substC`), is one function per constructor, and a call at a known constructor calls its arm
(lambda lifting of match arms after partial evaluation; GHC's case-of-known-constructor at the call). Each handler's arms
are built once, with the equation that defines each (`Term.Arms.ok`). -/

namespace B

/-- The node of `op` over `ks` at sort `s`, folded where an operand decides it. -/
def foldNode (op : Op) (s : SmtSort) (ks : List Nat) : B (Tm s) := match op, ks with
  | .not, [a] => (notK ⟨a⟩ : B (Tm .bool)) >>= fun r => pure ⟨r.id⟩
  | .and, [a, b] => (andK ⟨a⟩ ⟨b⟩ : B (Tm .bool)) >>= fun r => pure ⟨r.id⟩
  | .or, [a, b] => (orK ⟨a⟩ ⟨b⟩ : B (Tm .bool)) >>= fun r => pure ⟨r.id⟩
  | .is d k, [a] => (isK d k ⟨a⟩ : B (Tm .bool)) >>= fun r => pure ⟨r.id⟩
  | .sel d k j, [a] => selF (s := s) d k j ⟨a⟩
  | op, ks => node op ks.toArray

mutual
/-- The node `i` read at the arguments `as`, folded where an operand is known: a tester or selector of a constructor,
a branch on a literal, a connective with a literal. Each id is read once (the memo). -/
def substId (as : List (Σ s, Tm s)) (i : Nat) (m : SubstMemo) : B (Nat × SubstMemo) := fun st =>
  match m[i]? with
  | some r => ((r, m), st)
  | none =>
    match h : st.tab.get? i with
    | some n =>
      have hb : ∀ j ∈ n.kids.toList, j < i := fun j hj => (st.tab.wf.fits _ _ h).below j (Array.mem_toList_iff.1 hj)
      let done (r : Nat) (m : SubstMemo) (st : Interning) : (Nat × SubstMemo) × Interning := ((r, m.insert i r), st)
      match n.op with
      | .param p => match (paramAt (s := n.sort) as p) st with
        | (r, st1) => done r.id m st1
      | .var _ | .int _ | .str _ | .bool _ => ((i, m), st)
      | .ite =>
        if hk : n.kids.size = 3 then
          have h0 : n.kids[0] < i := hb _ (Array.mem_toList_iff.2 (Array.getElem_mem _))
          have h1 : n.kids[1] < i := hb _ (Array.mem_toList_iff.2 (Array.getElem_mem _))
          have h2 : n.kids[2] < i := hb _ (Array.mem_toList_iff.2 (Array.getElem_mem _))
          match substId as n.kids[0] m st with
          | ((x, m), st1) => match litAt? st1.tab x with
            | some true => match substId as n.kids[1] m st1 with
              | ((r, m), st2) => done r m st2
            | some false => match substId as n.kids[2] m st1 with
              | ((r, m), st2) => done r m st2
            | none => match substId as n.kids[1] m st1 with
              | ((a, m), st2) => match substId as n.kids[2] m st2 with
                | ((b, m), st3) => match st3.mkNode .ite n.sort #[x, a, b] with
                  | (r, st4) => done r.id m st4
        else ((i, m), st)
      | .call =>
        match n.kids.toList, hb with
        | b :: xs, hb => match substKids as i xs (fun j hj => hb j (List.mem_cons_of_mem _ hj)) m st with
          | ((xs, m), st1) => match st1.mkNode .call n.sort (b :: xs).toArray with
            | (r, st2) => done r.id m st2
        | [], _ => ((i, m), st)
      | op => match substKids as i n.kids.toList hb m st with
        | ((ks, m), st1) => match foldNode op n.sort ks st1 with
          | (r, st2) => done r.id m st2
    | none => ((i, m), st)
termination_by (i, 1, 0)
def substKids (as : List (Σ s, Tm s)) (i : Nat) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → SubstMemo → B (List Nat × SubstMemo)
  | [], _, m => fun st => (([], m), st)
  | k :: ks, h, m => fun st =>
    match substId as k m st with
    | ((r, m), st1) => match substKids as i ks (fun j hj => h j (List.mem_cons_of_mem _ hj)) m st1 with
      | ((rs, m), st2) => ((r :: rs, m), st2)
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
  match st.tab.get? t.id with
  | some ⟨.bool _, _, _, _⟩ | some ⟨.int _, _, _, _⟩ | some ⟨.str _, _, _, _⟩ => (t, st)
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
variable {st : Interning}

theorem foldNode_made {op : Op} {s : SmtSort} {ks : List Nat} (hacc : st.tab.accepts op s ks.toArray = true) :
    Made st (foldNode op s ks st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = op.eval M (ks.map fun j M' => T.den M' j) := by
  have hk : ∀ j ∈ ks, j < st.tab.size := by
    simp only [accepts, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at hacc
    simpa using hacc.1
  have hf := (Interning.accepts_iff hk).1 hacc
  have node_ok : Made st ((node op ks.toArray : B (Tm s)) st) fun T r =>
      r.Valid T ∧ ∀ M, T.den M r.id = op.eval M (ks.map fun j M' => T.den M' j) :=
    (Interning.mkNode_made hacc).mono fun T r _ h => ⟨h.1, fun M => by rw [h.2]⟩
  unfold foldNode
  split
  · rename_i a
    simp [Op.fits] at hf
    obtain ⟨rfl, ha⟩ := hf
    exact Made.bind' (notK_made (a := ⟨a⟩) ⟨hk a (by simp), ha⟩) fun r st1 h1 hr => Made.pure' fun T hT =>
      ⟨(hr T hT).1, fun M => by rw [(hr T hT).2]; rfl⟩
  · rename_i a b
    simp [Op.fits] at hf
    obtain ⟨rfl, ha, hb⟩ := hf
    exact Made.bind' (andK_made (a := ⟨a⟩) (b := ⟨b⟩) ⟨hk a (by simp), ha⟩ ⟨hk b (by simp), hb⟩) fun r st1 h1 hr =>
      Made.pure' fun T hT => ⟨(hr T hT).1, fun M => by rw [(hr T hT).2]; rfl⟩
  · rename_i a b
    simp [Op.fits] at hf
    obtain ⟨rfl, ha, hb⟩ := hf
    exact Made.bind' (orK_made (a := ⟨a⟩) (b := ⟨b⟩) ⟨hk a (by simp), ha⟩ ⟨hk b (by simp), hb⟩) fun r st1 h1 hr =>
      Made.pure' fun T hT => ⟨(hr T hT).1, fun M => by rw [(hr T hT).2]; rfl⟩
  · rename_i d k a
    simp [Op.fits] at hf
    obtain ⟨rfl, ha⟩ := hf
    exact Made.bind' (isK_made (k := k) (a := ⟨a⟩) ⟨hk a (by simp), ha⟩) fun r st1 h1 hr =>
      Made.pure' fun T hT => ⟨(hr T hT).1, fun M => by rw [(hr T hT).2]; rfl⟩
  · rename_i d k j a
    simp [Op.fits] at hf
    exact (selF_made (s := s) (k := k) (j := j) (a := ⟨a⟩) ⟨hk a (by simp), hf⟩).mono fun T r _ h =>
      ⟨h.1, fun M => by rw [h.2]; rfl⟩
  · exact node_ok

theorem substId_made {as : List (Σ s, Tm s)} (i : Nat) : ∀ {st : Interning}, st.tab.AllValid as → i < st.tab.size →
    ∀ {m : SubstMemo}, MemoOk st.tab as m →
    Made st (substId as i m st) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st has hi m hm
  have kids : ∀ (ks : List Nat) (hks : ∀ j ∈ ks, j < i) {st : Interning}, st.tab.AllValid as →
      (∀ j ∈ ks, j < st.tab.size) → ∀ {m : SubstMemo}, MemoOk st.tab as m →
      Made st (substKids as i ks hks m st) fun T r => Forall2 (OpensAt T as) ks r.1 ∧ MemoOk T as r.2 := by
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
      obtain ⟨⟨rs, m2⟩, st2⟩ := r2
      dsimp only at h2 ⊢
      have e1 := Made.le h1
      have e2 := Made.le h2
      exact ⟨e1.trans e2, fun T hT =>
        ⟨⟨(Made.at_ h1 (e2.trans hT)).1, (Made.at_ h2 hT).1⟩, (Made.at_ h2 hT).2⟩⟩
  rw [substId]; dsimp only
  rcases hmi : m[i]? with _ | r
  · dsimp only
    split
    · rename_i n hn
      have hb := (st.tab.wf.fits i n hn).below
      have hty : n.op.fits n.sort (n.kids.toList.map st.tab.sortAt) = true := (st.tab.wf.fits i n hn).typed
      have hsi : ∀ T, st.tab.Le T → T.sortAt i = n.sort := fun T hT => by
        simp [sortAt, Seg.sortIn, hT _ _ hn]
      have hlt : ∀ j ∈ n.kids.toList, j < st.tab.size := fun j hj => by
        have := hb j (Array.mem_toList_iff.1 hj); omega
      -- a result `r` built from `st1` that opens `i` there: recorded in the memo
      have done : ∀ {st1 : Interning} {m1 : SubstMemo} {r : Nat}, st.tab.Le st1.tab → MemoOk st1.tab as m1 →
          (∀ T, st1.tab.Le T → OpensAt T as i r) →
          Made st ((r, m1.insert i r), st1) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 :=
        fun h1 hm1 hr => ⟨h1, fun T hT => ⟨hr T hT, (hm1.le hT).insert fun T' hT' => hr T' (hT.trans hT')⟩⟩
      have same : (∀ T, st.tab.Le T → ∀ M, T.den M i = T.den (M.at (T.dens M as)) i) →
          Made st ((i, m), st) fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := fun h =>
        ⟨Le.refl _, fun T hT => ⟨⟨hT.lt hi, rfl, h T hT⟩, hm.le hT⟩⟩
      split
      · rename_i p heq
        have h1 := paramAt_made (s := n.sort) has p
        generalize paramAt (s := n.sort) as p st = r1 at h1
        obtain ⟨r, st1⟩ := r1
        refine done (Made.le h1) (hm.le (Made.le h1)) fun T hT => ?_
        have hr := Made.at_ h1 hT
        refine ⟨hr.1.1, by rw [hr.1.2, hsi _ ((Made.le h1).trans hT)], fun M => ?_⟩
        rw [hr.2 M, den_get ((Made.le h1).trans hT _ _ hn), heq]
        rfl
      · rename_i heq; exact same fun T hT M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn), heq]; rfl
      · rename_i heq; exact same fun T hT M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn), heq]; rfl
      · rename_i heq; exact same fun T hT M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn), heq]; rfl
      · rename_i heq; exact same fun T hT M => by rw [den_get (hT _ _ hn), den_get (hT _ _ hn), heq]; rfl
      · rename_i heq
        split
        · rename_i hk
          have ek : n.kids.toList = [n.kids[0], n.kids[1], n.kids[2]] := by
            apply List.ext_getElem <;> simp [hk]
            intro j h1 h2; match j, h1 with | 0, _ | 1, _ | 2, _ => rfl
          have hs3 := hty
          rw [heq, ek] at hs3
          simp [Op.fits] at hs3
          have k0 : n.kids[0] < i := hb _ (Array.getElem_mem _)
          have k1 : n.kids[1] < i := hb _ (Array.getElem_mem _)
          have k2 : n.kids[2] < i := hb _ (Array.getElem_mem _)
          have sk : ∀ T, st.tab.Le T → T.sortAt n.kids[0] = .bool ∧ T.sortAt n.kids[1] = n.sort ∧
              T.sortAt n.kids[2] = n.sort := fun T hT => by
            simp only [sortAt_eq, unfold_le hT (show n.kids[0] < st.tab.size by omega),
              unfold_le hT (show n.kids[1] < st.tab.size by omega), unfold_le hT (show n.kids[2] < st.tab.size by omega)]
            simp only [← sortAt_eq]; exact hs3
          have den_i : ∀ T, st.tab.Le T → ∀ M', T.den M' i =
              if (T.den M' n.kids[0]).toBool then T.den M' n.kids[1] else T.den M' n.kids[2] := fun T hT M' => by
            rw [den_get (hT _ _ hn), ek, heq]; rfl
          have h0 := ih n.kids[0] k0 has (by omega) hm
          generalize substId as n.kids[0] m st = r0 at h0
          obtain ⟨⟨x, m0⟩, st1⟩ := r0
          dsimp only
          have e0 := Made.le h0
          have branch : ∀ (j : Nat), j < i → (j = n.kids[1] ∨ j = n.kids[2]) →
              (∀ T, st1.tab.Le T → ∀ M : SolverModel, T.den (M.at (T.dens M as)) i = T.den (M.at (T.dens M as)) j) →
              Made st (match substId as j m0 st1 with | ((r, m), st2) => ((r, m.insert i r), st2))
                fun T r => OpensAt T as i r.1 ∧ MemoOk T as r.2 := by
            intro j hj hj12 hden
            have h1 := ih j hj (has.le e0) (e0.lt (by omega)) (Made.here h0).2
            generalize substId as j m0 st1 = r1 at h1
            obtain ⟨⟨r, m1⟩, st2⟩ := r1
            have e1 := Made.le h1
            dsimp only
            exact done (e0.trans e1) (Made.here h1).2 fun T hT => by
              have hr := (Made.at_ h1 hT).1
              refine ⟨hr.1, ?_, fun M => by rw [hr.2.2 M, ← hden T (e1.trans hT)]⟩
              rw [hr.2.1, hsi T (e0.trans (e1.trans hT))]
              rcases hj12 with rfl | rfl
              · exact (sk T (e0.trans (e1.trans hT))).2.1
              · exact (sk T (e0.trans (e1.trans hT))).2.2
          have hx0 : ∀ T, st1.tab.Le T → ∀ M : SolverModel,
              T.den (M.at (T.dens M as)) n.kids[0] = T.den M x := fun T hT M => ((Made.at_ h0 hT).1.2.2 M).symm
          split
          · rename_i hl
            exact branch _ k1 (.inl rfl) fun T hT M => by
              rw [den_i T (e0.trans hT), hx0 T hT, litAt?_den hT hl]; rfl
          · rename_i hl
            exact branch _ k2 (.inr rfl) fun T hT M => by
              rw [den_i T (e0.trans hT), hx0 T hT, litAt?_den hT hl]; rfl
          · have h1 := ih n.kids[1] k1 (has.le e0) (e0.lt (by omega)) (Made.here h0).2
            generalize substId as n.kids[1] m0 st1 = r1 at h1
            obtain ⟨⟨a, m1⟩, st2⟩ := r1
            dsimp only
            have e1 := Made.le h1
            have h2 := ih n.kids[2] k2 (has.le (e0.trans e1)) ((e0.trans e1).lt (by omega)) (Made.here h1).2
            generalize substId as n.kids[2] m1 st2 = r2 at h2
            obtain ⟨⟨b, m2⟩, st3⟩ := r2
            dsimp only
            have e2 := Made.le h2
            have ox := (Made.at_ h0 (e1.trans e2)).1
            have oa := (Made.at_ h1 e2).1
            have ob := (Made.here h2).1
            have sk3 := sk _ (e0.trans (e1.trans e2))
            have hacc : st3.tab.accepts .ite n.sort #[x, a, b] = true :=
              (Interning.accepts_iff (kids := [x, a, b]) (by simp [ox.1, oa.1, ob.1])).2
                (by simp [Op.fits, ox.2.1, oa.2.1, ob.2.1, sk3])
            have h3 := Interning.mkNode_made hacc
            generalize st3.mkNode .ite n.sort #[x, a, b] = r3 at h3
            obtain ⟨r, st4⟩ := r3
            have e3 := Made.le h3
            exact done (e0.trans (e1.trans (e2.trans e3))) ((Made.here h2).2.le e3) fun T hT => by
              have hr := Made.at_ h3 hT
              refine ⟨hr.1.1, by rw [hr.1.2, hsi T (e0.trans (e1.trans (e2.trans (e3.trans hT))))], fun M => ?_⟩
              rw [hr.2 M, den_get ((e0.trans (e1.trans (e2.trans (e3.trans hT)))) _ _ hn), ek, heq]
              exact Op.eval_opens (by simp) (by simp) M _ (xs := [n.kids[0], n.kids[1], n.kids[2]]) (ys := [x, a, b])
                ⟨((Made.at_ h0 (e1.trans (e2.trans (e3.trans hT)))).1.2.2 M),
                  ((Made.at_ h1 (e2.trans (e3.trans hT))).1.2.2 M), ((Made.at_ h2 (e3.trans hT)).1.2.2 M), trivial⟩

        · rename_i hk
          exfalso
          have := hty; rw [heq] at this
          have hl := congrArg List.length (show n.kids.toList.map st.tab.sortAt = [.bool, n.sort, n.sort] by
            simpa [Op.fits] using this)
          simp at hl; exact hk hl
      · rename_i heq
        have hf := hty; rw [heq] at hf
        split
        · rename_i b xs hbx hkb _
          have hl' : ∀ j ∈ b :: xs, j < st.tab.size := fun j hj => hlt j (hkb ▸ hj)
          have hbs : st.tab.sortAt b = n.sort := by simpa [hkb, Op.fits] using hf
          have h1 := kids xs (fun j hj => hbx j (List.mem_cons_of_mem _ hj)) has
            (fun j hj => hl' j (List.mem_cons_of_mem _ hj)) hm
          generalize substKids as i xs _ m st = r1 at h1
          obtain ⟨⟨ys, m1⟩, st1⟩ := r1
          dsimp only
          have e1 := Made.le h1
          have ho := (Made.here h1).1
          have hso := opensAt_sorts ho
          have hacc : st1.tab.accepts .call n.sort (b :: ys).toArray = true := by
            refine (Interning.accepts_iff ?_).2 ?_
            · intro j hj
              rcases List.mem_cons.1 hj with rfl | hj
              · exact e1.lt (hl' j List.mem_cons_self)
              · exact hso.2 j hj
            · have : st1.tab.sortAt b = n.sort := by
                rw [sortAt_eq, unfold_le e1 (hl' b List.mem_cons_self), ← sortAt_eq]; exact hbs
              simp [Op.fits, this]
          have h2 := Interning.mkNode_made hacc
          generalize st1.mkNode .call n.sort (b :: ys).toArray = r2 at h2
          obtain ⟨r, st2⟩ := r2
          have e2 := Made.le h2
          exact done (e1.trans e2) ((Made.here h1).2.le e2) fun T hT => by
            have hr := Made.at_ h2 hT
            refine ⟨hr.1.1, by rw [hr.1.2, hsi T (e1.trans (e2.trans hT))], fun M => ?_⟩
            rw [hr.2 M, den_get ((e1.trans (e2.trans hT)) _ _ hn), hkb, heq]
            have hm : ys.map (T.den M) = xs.map (T.den (M.at (T.dens M as))) :=
              (Ir.forall2_map_eq _ _ (fun x y e => e.symm) (Ir.forall2_imp (fun x y h => h.2.2 M)
                (Made.at_ h1 (e2.trans hT)).1)).symm
            simp only [List.map_cons, Op.eval, List.map_map, Function.comp_def]
            simp only [hm, SolverModel.at_at]
        · rename_i hkb _
          exfalso
          simp [hkb, Op.fits] at hf
      · rename_i hp _ _ _ _ _ hc
        have h1 := kids n.kids.toList (fun j hj => hb j (Array.mem_toList_iff.1 hj)) has hlt hm
        generalize substKids as i n.kids.toList _ m st = r1 at h1
        obtain ⟨⟨ks, m1⟩, st1⟩ := r1
        dsimp only
        have e1 := Made.le h1
        have hso := opensAt_sorts (Made.here h1).1
        have hacc : st1.tab.accepts n.op n.sort ks.toArray = true := by
          refine (Interning.accepts_iff hso.2).2 ?_
          rw [hso.1]
          rw [List.map_congr_left fun j hj => (show st1.tab.sortAt j = st.tab.sortAt j by
            rw [sortAt_eq, sortAt_eq, unfold_le e1 (hlt j hj)])]
          exact hty
        have h2 := foldNode_made hacc
        generalize foldNode n.op n.sort ks st1 = r2 at h2
        obtain ⟨r, st2⟩ := r2
        have e2 := Made.le h2
        exact done (e1.trans e2) ((Made.here h1).2.le e2) fun T hT => by
          have hr := Made.at_ h2 hT
          refine ⟨hr.1.1, by rw [hr.1.2, hsi T (e1.trans (e2.trans hT))], fun M => ?_⟩
          rw [hr.2 M, den_get ((e1.trans (e2.trans hT)) _ _ hn)]
          exact Op.eval_opens hc (fun p e => hp p e) M _
            (Ir.forall2_imp (fun x y h => h.2.2 M) (Made.at_ h1 (e2.trans hT)).1)
    · rename_i hn; obtain ⟨n, hn'⟩ := get?_of_lt hi; rw [hn] at hn'; cases hn'
  · exact ⟨Le.refl _, fun T hT => ⟨hm i r hmi T hT, hm.le hT⟩⟩

theorem substC_made {s : SmtSort} {t : Tm s} {as : List (Σ s, Tm s)} (ht : t.Valid st.tab)
    (has : st.tab.AllValid as) :
    Made st (substC t as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id := by
  unfold substC
  have h1 := substId_made t.id has ht.1 (memoOk_empty st.tab as)
  generalize substId as t.id {} st = r1 at h1
  obtain ⟨⟨r, m⟩, st1⟩ := r1
  dsimp only
  have e := Made.le h1
  exact ⟨e, fun T hT => by
    have hr := (Made.at_ h1 hT).1
    exact ⟨⟨hr.1, by rw [hr.2.1, (ht.le (e.trans hT)).2]⟩, hr.2.2⟩⟩

theorem leafCall_made {s : SmtSort} {t : Tm s} {as : List (Σ s, Tm s)} (ht : t.Valid st.tab)
    (has : st.tab.AllValid as) :
    Made st (leafCall t as st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id := by
  unfold leafCall
  have lit : ∀ {n : Node}, st.tab.get? t.id = some n → (∀ M M' ks, n.op.eval M ks = n.op.eval M' ks) →
      Made st (t, st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M as)) t.id :=
    fun hn hc => Made.pure' fun T hT => ⟨ht.le hT, fun M => by
      rw [den_get (hT _ _ hn), den_get (hT _ _ hn)]; exact hc _ _ _⟩
  split
  · rename_i hn; exact lit hn fun _ _ _ => rfl
  · rename_i hn; exact lit hn fun _ _ _ => rfl
  · rename_i hn; exact lit hn fun _ _ _ => rfl
  · exact B.call_made ht has

theorem paramsFrom_made : (ss : List SmtSort) → (i : Nat) → ∀ {st : Interning},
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

theorem armOf_made {s : SmtSort} {body : Tm s} (hb : body.Valid st.tab) (pre : List SmtSort) (e k : Nat)
    (fs : List SmtSort) : Made st (armOf body pre e k fs st) fun T b => ArmMeans T body pre e k fs b := by
  simp only [armOf]
  refine Made.bind' (paramsFrom_made pre 0) fun ps st1 h1 hps => ?_
  refine Made.bind' (paramsFrom_made fs pre.length) fun xs st2 h2 hxs => ?_
  have vx := (hxs _ (Le.refl _)).1
  refine Made.bind' (B.ctor_made (d := e) (k := k) vx) fun c st3 h3 hc => ?_
  have has : st3.tab.AllValid (ps ++ [⟨.dt e, c⟩]) := by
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
  match h : st.tab.get? t.id with
  | some ⟨.ite, _, kids, _⟩ =>
    if hk : kids.size = 3 then
      have ha : kids[1] < t.id := (st.tab.wf.fits _ _ h).below _ (Array.getElem_mem _)
      have hb : kids[2] < t.id := (st.tab.wf.fits _ _ h).below _ (Array.getElem_mem _)
      match A.call as ⟨kids[1]⟩ st with
      | (ra, st1) => match A.call as ⟨kids[2]⟩ st1 with
        | (rb, st2) => B.ite ⟨kids[0]⟩ ra rb st2
    else B.call body (as ++ [⟨_, t⟩]) st
  | some ⟨.ctor _ k, _, xs, _⟩ =>
    let xs := xs.toList.map fun x => (⟨st.tab.sortAt x, ⟨x⟩⟩ : Σ s, Tm s)
    match A.find? k (xs.map (·.1)) with
    | some b => B.leafCall b (as ++ xs) st
    | none => B.call body (as ++ [⟨_, t⟩]) st
  | _ => B.call body (as ++ [⟨_, t⟩]) st
termination_by t.id

/-- Whether `t` builds a constructor in some branch: where an arm can stand for the body. -/
def knownCtor (tab : TermTable) {d : Nat} (t : Tm (.dt d)) : Bool :=
  match h : tab.get? t.id with
  | some ⟨.ctor _ _, _, _, _⟩ => true
  | some ⟨.ite, _, kids, _⟩ =>
    if hk : kids.size = 3 then
      have ha : kids[1] < t.id := (tab.wf.fits _ _ h).below _ (Array.getElem_mem _)
      have hb : kids[2] < t.id := (tab.wf.fits _ _ h).below _ (Array.getElem_mem _)
      knownCtor tab (d := d) ⟨kids[1]⟩ || knownCtor tab (d := d) ⟨kids[2]⟩
    else false
  | _ => false
termination_by t.id

/-- `body` called at the arguments `as` and the value `t`: `Arms.call` where `t` builds a constructor, else the one call. -/
def Arms.dispatch {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} (A : Arms body pre e)
    (as : List (Σ s, Tm s)) (t : Tm (.dt e)) : B (Tm s) := fun st =>
  if knownCtor st.tab t then A.call as t st else B.call body (as ++ [⟨_, t⟩]) st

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
  match B.litAt? st.tab fits.id with
  | some _ => (fits, st)
  | none => let (as, t) := lastOf A.pre args (h.trans A.sorts); A.fits.dispatch as t st

section
open TermTable Tazuna.Ir
variable {st : Interning}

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

theorem armsOf_made {s : SmtSort} {body : Tm s} (hb : body.Valid st.tab) (pre : List SmtSort) (e : Nat)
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
    {as : List (Σ s, Tm s)} (hpre : as.map (·.1) = pre) (t : Tm (.dt e)) : ∀ {st : Interning}, A.Ok st.tab →
    st.tab.AllValid as → t.Valid st.tab →
    Made st (A.call as t st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M (as ++ [⟨_, t⟩]))) body.id := by
  obtain ⟨i⟩ := t
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro st hA has ht
  have hi : i < st.tab.size := ht.1
  have hat : st.tab.AllValid (as ++ [⟨.dt e, ⟨i⟩⟩]) := by
    intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact has x hx
    · simp at hx; subst hx; exact ht
  have dflt : Made st (B.call body (as ++ [⟨.dt e, ⟨i⟩⟩]) st) fun T r => r.Valid T ∧ ∀ M,
      T.den M r.id = T.den (M.at (T.dens M (as ++ [⟨.dt e, ⟨i⟩⟩]))) body.id := B.call_made hA.1 hat
  rw [Arms.call]
  split
  · rename_i kids _ hn
    split
    · rename_i hk
      obtain ⟨hc, ha, hb, hd⟩ := B.ite_node ht hn hk
      have hb' := (st.tab.wf.fits _ _ hn).below
      dsimp only
      have g1 := ih kids[1] (hb' _ (Array.getElem_mem _)) hA has ha
      generalize A.call as ⟨kids[1]⟩ st = r1 at g1
      obtain ⟨ra, st1⟩ := r1
      dsimp only
      have h1 := Made.le g1
      have g2 := ih kids[2] (hb' _ (Array.getElem_mem _)) (hA.le h1) (has.le h1) (hb.le h1)
      generalize A.call as ⟨kids[2]⟩ st1 = r2 at g2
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
    · exact dflt
  · rename_i k _ xs _ hn
    rw [B.ctor_dt ht hn] at hn
    dsimp only
    split
    · rename_i b hf
      have hm := (hA.2 k _ b (Arms.find?_spec hf))
      have hb : ∀ j ∈ xs, j < i := (st.tab.wf.fits _ _ hn).below
      have hxs : st.tab.AllValid (as ++ xs.toList.map fun x => ⟨st.tab.sortAt x, ⟨x⟩⟩) := by
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact has x hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨show y < st.tab.size by have := hb y (Array.mem_toList_iff.1 hy); omega, rfl⟩
      refine (B.leafCall_made hm.1 hxs).mono fun T r hT h => ⟨h.1, fun M => ?_⟩
      have hle := (Made.le (B.leafCall_made hm.1 hxs)).trans hT
      rw [h.2, (hm.le hA.1 hle).2]
      simp only [SolverModel.at_at]
      have hu : pre.length = (T.dens M as).length := by simp [dens, ← hpre]
      have hw : (List.map (fun x => x.fst) (xs.toList.map fun x => (⟨st.tab.sortAt x, ⟨x⟩⟩ : Σ s, Tm s))).length =
          (T.dens M (xs.toList.map fun x => (⟨st.tab.sortAt x, ⟨x⟩⟩ : Σ s, Tm s))).length := by
        simp [dens]
      have hti : T.den M i = .ctor e k (T.dens M (xs.toList.map fun x => (⟨st.tab.sortAt x, ⟨x⟩⟩ : Σ s, Tm s))) := by
        rw [den_get (hle _ _ hn)]; simp [dens, Op.eval]
      rw [dens_append, hu, hw, params_append_left, params_append_right, dens_append,
        show T.dens M [⟨SmtSort.dt e, ⟨i⟩⟩] = [T.den M i] from rfl, hti]
    · exact dflt
  · exact dflt

theorem Arms.dispatch_made {s : SmtSort} {body : Tm s} {pre : List SmtSort} {e : Nat} {A : Arms body pre e}
    {as : List (Σ s, Tm s)} (hpre : as.map (·.1) = pre) {t : Tm (.dt e)} (hA : A.Ok st.tab)
    (has : st.tab.AllValid as) (ht : t.Valid st.tab) :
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
    {A : LastArms ss out fits} (hA : A.Ok st.tab) {args : List (Σ s, Tm s)} (h : args.map (·.1) = ss)
    (has : st.tab.AllValid args) :
    Made st (A.callOut args h st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) out.id := by
  obtain ⟨h1, h2⟩ := lastOf_eq A.pre args (h.trans A.sorts)
  unfold LastArms.callOut
  have has' : st.tab.AllValid ((lastOf A.pre args (h.trans A.sorts)).1 ++
      [⟨_, (lastOf A.pre args (h.trans A.sorts)).2⟩]) := h1 ▸ has
  refine (A.out.dispatch_made h2 hA.1 (fun x hx => has' x (List.mem_append_left _ hx))
    (has' _ (List.mem_append_right _ List.mem_cons_self))).mono fun T r _ hr => ⟨hr.1, fun M => ?_⟩
  rw [hr.2, ← h1]

theorem LastArms.callFits_made {s : SmtSort} {ss : List SmtSort} {out : Tm s} {fits : Tm .bool}
    {A : LastArms ss out fits} (hA : A.Ok st.tab) {args : List (Σ s, Tm s)} (h : args.map (·.1) = ss)
    (has : st.tab.AllValid args) :
    Made st (A.callFits args h st) fun T r => r.Valid T ∧ ∀ M, T.den M r.id = T.den (M.at (T.dens M args)) fits.id := by
  obtain ⟨h1, h2⟩ := lastOf_eq A.pre args (h.trans A.sorts)
  unfold LastArms.callFits
  split
  · rename_i b hl
    exact Made.pure' fun T hT => ⟨hA.2.1.le hT, fun M => by rw [B.litAt?_den hT hl, B.litAt?_den hT hl]⟩
  · have has' : st.tab.AllValid ((lastOf A.pre args (h.trans A.sorts)).1 ++
        [⟨_, (lastOf A.pre args (h.trans A.sorts)).2⟩]) := h1 ▸ has
    refine (A.fits.dispatch_made h2 hA.2 (fun x hx => has' x (List.mem_append_left _ hx))
      (has' _ (List.mem_append_right _ List.mem_cons_self))).mono fun T r _ hr => ⟨hr.1, fun M => ?_⟩
    rw [hr.2, ← h1]

end

end Tazuna.Smt
