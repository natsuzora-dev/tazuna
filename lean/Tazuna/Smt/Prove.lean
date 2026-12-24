import Tazuna.Smt.Step
import Tazuna.Smt.Solver
import Tazuna.Smt.Names
import Tazuna.Smt.Shape
import Tazuna.Semantics.FaultTarget

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

namespace TermTable

/-- The id of field `j` of constructor `k` of datatype `d` at `i`, read through selectors of known constructors. -/
def fieldAt (t : TermTable) (d k j : Nat) (i : Nat) (hi : i < t.size) : Option {r : Nat // r < i} :=
  match h : t.node i hi with
  | .ctor d' k' as =>
    if d' = d ∧ k' = k then
      if hj : j < as.size then some ⟨as[j], t.node_below hi (by simp [h, NodeF.kids])⟩ else none
    else none
  | .sel _ d2 k2 j2 b =>
    have hb : b < i := t.node_below hi (by simp [h, NodeF.kids])
    match t.fieldAt d2 k2 j2 b (Nat.lt_trans hb hi) with
    | some y => (t.fieldAt d k j y.1 (Nat.lt_trans (Nat.lt_trans y.2 hb) hi)).map fun x =>
        ⟨x.1, Nat.lt_trans x.2 (Nat.lt_trans y.2 hb)⟩
    | none => none
  | _ => none
termination_by i
decreasing_by
  · exact hb
  · exact Nat.lt_trans y.2 hb

/-- The value of the node `n` at `i` where it is a constant, the parameters' constants `ps`, reading a child `j` of
`n` through `rec`: one step of `constAt`. -/
def constOf (t : TermTable) (ps : List (Option Val)) (i : Nat) (hi : i < t.size) (n : Node)
    (hk : ∀ j ∈ n.kids, j < i) (rec : List (Option Val) → (j : Nat) → j < i → Option Val) : Option Val :=
  let kid (r : Nat) (hr : r ∈ n.kids) : Option Val := rec ps r (hk r hr)
  match h : n with
  | .lit l => some l.val
  | .not a => (kid a (by simp [h, NodeF.kids])).map fun w => .bool !w.toBool
  | .and a b => match kid a (by simp [h, NodeF.kids]), kid b (by simp [h, NodeF.kids]) with
    | some x, some y => some (.bool (x.toBool && y.toBool))
    | some x, none => if x.toBool then none else some (.bool false)
    | none, some y => if y.toBool then none else some (.bool false)
    | none, none => none
  | .or a b => match kid a (by simp [h, NodeF.kids]), kid b (by simp [h, NodeF.kids]) with
    | some x, some y => some (.bool (x.toBool || y.toBool))
    | some x, none => if x.toBool then some (.bool true) else none
    | none, some y => if y.toBool then some (.bool true) else none
    | none, none => none
  | .ite _ c a b => match kid c (by simp [h, NodeF.kids]) with
    | some w => if w.toBool then kid a (by simp [h, NodeF.kids]) else kid b (by simp [h, NodeF.kids])
    | none => match kid a (by simp [h, NodeF.kids]), kid b (by simp [h, NodeF.kids]) with
      | some (.bool x), some (.bool y) => if x = y then some (.bool x) else none
      | _, _ => none
  | .ctor d k as => ((as.toList.attach.map fun r => kid r.1 (by rw [h]; exact r.2)).mapM id).map (.ctor d k)
  | .sel _ d k j a =>
    have ha : a < i := hk a (by simp [NodeF.kids])
    (t.fieldAt d k j a (Nat.lt_trans ha hi)).bind fun x => rec ps x.1 (Nat.lt_trans x.2 ha)
  | .param _ p => (ps[p]?).join
  | .call _ b as =>
    rec (as.toList.attach.map fun r => kid r.1 (by rw [h]; exact List.mem_cons_of_mem _ r.2)) b
      (hk b (by simp [NodeF.kids]))
  | _ => none

/-- The value of the node at `i` where it is a constant, the parameters' constants `ps`; none past the table. -/
def constAt (t : TermTable) (ps : List (Option Val)) (i : Nat) : Option Val :=
  if hi : i < t.size then t.constOf ps i hi (t.node i hi) (fun _ => t.node_below hi) fun ps j _ => t.constAt ps j
  else none
termination_by i

theorem constAt_node {t : TermTable} {ps : List (Option Val)} {i : Nat} (hi : i < t.size) {n : Node}
    (hn : t.node i hi = n) :
    t.constAt ps i = t.constOf ps i hi n (fun _ hj => t.node_below hi (hn ▸ hj)) fun ps j _ => t.constAt ps j := by
  subst hn; rw [constAt]; simp only [hi, ↓reduceDIte]

theorem constAt_of_ge {t : TermTable} {ps : List (Option Val)} {i : Nat} (hi : ¬ i < t.size) :
    t.constAt ps i = none := by
  rw [constAt]; simp only [hi, ↓reduceDIte]

mutual
/-- `constAt ps i`, read through the memo `m` and recorded in it: a shared node is read once. -/
def constAtM (t : TermTable) (ps : List (Option Val)) (i : Nat) (hi : i < t.size) (m : EqMemo (t.constAt ps)) :
    {r // r = t.constAt ps i} × EqMemo (t.constAt ps) :=
  match m.find? i with
  | some r => (r, m)
  | none =>
    let kid (r : Nat) (hr : r < i) (m : EqMemo (t.constAt ps)) : {x // x = t.constAt ps r} × EqMemo (t.constAt ps) :=
      t.constAtM ps r (Nat.lt_trans hr hi) m
    let r : {r // r = t.constAt ps i} × EqMemo (t.constAt ps) := match hv : t.node i hi with
      | .lit l => (⟨some l.val, by rw [constAt_node hi hv]; rfl⟩, m)
      | .not a =>
        let (x, m) := kid a (t.node_below hi (by simp [hv, NodeF.kids])) m
        (⟨x.1.map fun w => .bool !w.toBool, by rw [constAt_node hi hv, x.2]; rfl⟩, m)
      | .and a b =>
        let (x, m) := kid a (t.node_below hi (by simp [hv, NodeF.kids])) m
        let (y, m) := kid b (t.node_below hi (by simp [hv, NodeF.kids])) m
        (⟨match x.1, y.1 with
          | some x, some y => some (.bool (x.toBool && y.toBool))
          | some x, none => if x.toBool then none else some (.bool false)
          | none, some y => if y.toBool then none else some (.bool false)
          | none, none => none, by rw [constAt_node hi hv, x.2, y.2]; rfl⟩, m)
      | .or a b =>
        let (x, m) := kid a (t.node_below hi (by simp [hv, NodeF.kids])) m
        let (y, m) := kid b (t.node_below hi (by simp [hv, NodeF.kids])) m
        (⟨match x.1, y.1 with
          | some x, some y => some (.bool (x.toBool || y.toBool))
          | some x, none => if x.toBool then some (.bool true) else none
          | none, some y => if y.toBool then some (.bool true) else none
          | none, none => none, by rw [constAt_node hi hv, x.2, y.2]; rfl⟩, m)
      | .ite _ c a b =>
        have ha : a < i := t.node_below hi (by simp [hv, NodeF.kids])
        have hb : b < i := t.node_below hi (by simp [hv, NodeF.kids])
        let (cv, m) := kid c (t.node_below hi (by simp [hv, NodeF.kids])) m
        match hcv : cv.1 with
        | some w =>
          let (x, m) := kid (if w.toBool then a else b) (by split <;> assumption) m
          (⟨x.1, by
            rw [constAt_node hi hv, x.2]; simp only [constOf]; rw [← cv.2, hcv]
            dsimp only
            cases w.toBool <;> simp⟩, m)
        | none =>
          let (x, m) := kid a ha m
          let (y, m) := kid b hb m
          (⟨match x.1, y.1 with
            | some (.bool x), some (.bool y) => if x = y then some (.bool x) else none
            | _, _ => none, by rw [constAt_node hi hv]; simp only [constOf]; rw [← cv.2, hcv, x.2, y.2]⟩, m)
      | .ctor d k as =>
        let (xs, m) := t.constsM ps i hi (as.toList.attachWith _ fun _ h => t.node_below hi (by simp [hv, NodeF.kids, h])) m
        (⟨(xs.1.mapM id).map (.ctor d k), by
          rw [constAt_node hi hv, xs.2, List.attachWith_map_val]; simp only [constOf, List.attach_map_val]⟩, m)
      | .sel _ d k j a =>
        have ha : a < i := t.node_below hi (by simp [hv, NodeF.kids])
        match hf : t.fieldAt d k j a (Nat.lt_trans ha hi) with
        | some x =>
          let (r, m) := t.constAtM ps x.1 (Nat.lt_trans (Nat.lt_trans x.2 ha) hi) m
          (⟨r.1, by rw [constAt_node hi hv]; simp only [constOf, hf, Option.bind_some]; exact r.2⟩, m)
        | none => (⟨none, by rw [constAt_node hi hv]; simp only [constOf, hf, Option.bind_none]⟩, m)
      | .param _ p => (⟨(ps[p]?).join, by rw [constAt_node hi hv]; rfl⟩, m)
      | .call _ b as =>
        have hb : b < i := t.node_below hi (by simp [hv, NodeF.kids])
        let (xs, m) := t.constsM ps i hi (as.toList.attachWith _ fun _ h => t.node_below hi (by simp [hv, NodeF.kids, h])) m
        (⟨(t.constAtM xs.1 b (Nat.lt_trans hb hi) .empty).1.1, by
          rw [constAt_node hi hv]; simp only [constOf, List.attach_map_val]
          rw [(t.constAtM xs.1 b (Nat.lt_trans hb hi) .empty).1.2, xs.2, List.attachWith_map_val]⟩, m)
      | .var .. | .eq .. | .lt .. | .le .. | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .len _ | .cat ..
      | .slt .. | .is .. | .app .. => (⟨none, by rw [constAt_node hi hv]; rfl⟩, m)
    (r.1, r.2.set i r.1.1 r.1.2)
termination_by (i, 1, 0)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one)
    | exact Prod.Lex.left _ _ hr
    | exact Prod.Lex.left _ _ hb
    | exact Prod.Lex.left _ _ (Nat.lt_trans x.2 ha)

/-- `constAtM` of each of `xs`, left to right. -/
def constsM (t : TermTable) (ps : List (Option Val)) (i : Nat) (hi : i < t.size) (xs : List {r // r < i})
    (m : EqMemo (t.constAt ps)) : {rs // rs = xs.map fun x => t.constAt ps x.1} × EqMemo (t.constAt ps) :=
  match xs with
  | [] => (⟨[], rfl⟩, m)
  | x :: xs =>
    let (r, m) := t.constAtM ps x.1 (Nat.lt_trans x.2 hi) m
    let (rs, m) := t.constsM ps i hi xs m
    (⟨r.1 :: rs.1, by rw [r.2, rs.2]; rfl⟩, m)
termination_by (i, 0, xs.length)
decreasing_by
  · exact Prod.Lex.left _ _ x.2
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

theorem fieldAt_den {t : TermTable} {d k j : Nat} : ∀ {i : Nat} {hi : i < t.size} {x : {r // r < i}},
    t.fieldAt d k j i hi = some x → ∀ M, t.den M x.1 = M.sel d k j (t.den M i) := by
  intro i
  induction i using Nat.strongRecOn generalizing d k j with
  | _ i ih =>
    intro hi x h M
    rw [fieldAt] at h
    rw [den_node hi M]
    split at h
    · rename_i d' k' as hn
      rw [hn]
      split at h
      · rename_i hdk
        obtain ⟨rfl, rfl⟩ := hdk
        split at h
        · rename_i hj
          cases h
          simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map]
          rw [SolverModel.sel_self M (by simpa using hj)]
          simp
        · cases h
      · cases h
    · rename_i s d2 k2 j2 b hn
      have hb : b < i := t.node_below hi (by simp [hn, NodeF.kids])
      rw [hn]
      dsimp only at h
      split at h
      · rename_i y hy
        obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h
        rw [ih y.1 (Nat.lt_trans y.2 hb) hx' M, ih b hb hy M]
        rfl
      · cases h
    · cases h

theorem den_of_constAt {t : TermTable} : ∀ {i : Nat} (M : SolverModel) {ps : List (Option Val)} {w : Val},
    (∀ p w, ps[p]? = some (some w) → M.params p = w) → t.constAt ps i = some w → t.den M i = w := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro M ps w hps h
    by_cases hi : i < t.size
    case neg => rw [constAt_of_ge hi] at h; cases h
    obtain ⟨n, hn⟩ : ∃ n, t.node i hi = n := ⟨_, rfl⟩
    rw [constAt_node hi hn] at h
    rw [den_node hi M, hn]
    have hk : ∀ j ∈ n.kids, j < i := fun _ hj => t.node_below hi (hn ▸ hj)
    have kid : ∀ r ∈ n.kids, ∀ w, t.constAt ps r = some w → t.den M r = w :=
      fun r hr w hw => ih r (hk r hr) M hps hw
    have mapM_vals : ∀ (l : List Nat) (vs : List Val), (∀ r ∈ l, ∀ w, t.constAt ps r = some w → t.den M r = w) →
        (l.map (t.constAt ps)).mapM id = some vs → vs = l.map (t.den M) := by
      intro l
      induction l with
      | nil => intro vs _ h; simpa using h.symm
      | cons r rs ihl =>
        intro vs hk h
        simp only [List.map_cons, List.mapM_cons, id] at h
        cases hw : t.constAt ps r with
        | none => simp [hw] at h
        | some w =>
        cases hws : (rs.map (t.constAt ps)).mapM id with
        | none => simp [hw, hws] at h
        | some ws =>
        simp [hw, hws] at h
        subst h
        rw [List.map_cons, hk r List.mem_cons_self w hw,
          ihl ws (fun r' hr' => hk r' (List.mem_cons_of_mem _ hr')) hws]
    unfold constOf at h
    cases n <;> simp only [reduceCtorEq] at h
    case lit l => cases h; simp [NodeF.map, NodeF.eval]
    case not a =>
      obtain ⟨w0, h0, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [NodeF.map, NodeF.eval, kid a (by simp [NodeF.kids]) w0 h0]
    case and a b | or a b =>
      simp only [NodeF.map, NodeF.eval]
      cases ha : t.constAt ps a <;> cases hb' : t.constAt ps b <;> rw [ha, hb'] at h <;> dsimp only at h
      · cases h
      all_goals first
        | (rename_i y; rw [kid b (by simp [NodeF.kids]) y hb']; split at h <;> simp_all)
        | (rename_i x; rw [kid a (by simp [NodeF.kids]) x ha]; split at h <;> simp_all)
        | (rename_i x y; rw [kid a (by simp [NodeF.kids]) x ha, kid b (by simp [NodeF.kids]) y hb']; cases h; rfl)
    case ite s c a b =>
      simp only [NodeF.map, NodeF.eval]
      cases hc : t.constAt ps c with
      | some wc =>
        rw [hc] at h
        dsimp only at h
        rw [kid c (by simp [NodeF.kids]) wc hc]
        split at h
        · rename_i hw; simp only [hw, ite_true]; exact kid a (by simp [NodeF.kids]) w h
        · rename_i hw; simp only [hw, ite_false, Bool.false_eq_true]; exact kid b (by simp [NodeF.kids]) w h
      | none =>
        rw [hc] at h
        dsimp only at h
        split at h
        · rename_i x y hx hy
          split at h
          · rename_i hxy
            cases h; subst hxy
            rw [kid a (by simp [NodeF.kids]) _ hx, kid b (by simp [NodeF.kids]) _ hy]
            split <;> rfl
          · cases h
        · cases h
    case ctor d k as =>
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [List.attach_map_val] at hvs
      rw [mapM_vals _ vs (fun r hr w hw => kid r (by simp [NodeF.kids, hr]) w hw) hvs]
      simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map]
      rfl
    case sel s d k j a =>
      obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 h
      simp only [NodeF.map, NodeF.eval]
      rw [← fieldAt_den hx M]
      exact ih x.1 (Nat.lt_trans x.2 (hk a (by simp [NodeF.kids]))) M hps hw
    case param s p =>
      simp only [Option.join_eq_some_iff] at h
      exact hps p w h
    case call s b as =>
      simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map]
      simp only [List.attach_map_val] at h
      refine ih b (hk b (by simp [NodeF.kids])) _ (fun p w hp => ?_) h
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hp
      obtain ⟨r, hr, hw⟩ := hp
      refine SolverModel.at_params M ?_
      simp only [List.getElem?_map, hr, Option.map_some, Function.comp_apply,
        kid r (List.mem_cons_of_mem _ (List.mem_of_getElem? hr)) w hw]

/-- Whether `g`, a node of `t`, folds to `false` with no parameters. -/
def foldsFalse (t : TermTable) (g : Tm .bool) (hg : g.Valid t) : Bool :=
  ((t.constAtM [] g.id hg.1 .empty).1.1.map Val.toBool) == some false

/-- Whether each of `gs`, nodes of `t`, folds to `false` with no parameters, shared nodes read once for all. -/
def falses (t : TermTable) (gs : List (Tm .bool)) (h : ∀ g ∈ gs, g.Valid t) : List Bool :=
  (gs.attach.foldl (fun (acc : List Bool × EqMemo (t.constAt [])) g =>
    let (r, m) := t.constAtM [] g.1.id (h g.1 g.2).1 acc.2
    ((r.1.map Val.toBool == some false) :: acc.1, m)) ([], .empty)).1.reverse

theorem foldsFalse_eq (t : TermTable) (g : Tm .bool) (hg : g.Valid t) :
    t.foldsFalse g hg = ((t.constAt [] g.id).map Val.toBool == some false) := by
  simp only [foldsFalse, (t.constAtM [] g.id hg.1 .empty).1.2]

theorem falses_eq (t : TermTable) (gs : List (Tm .bool)) (hgs : ∀ g ∈ gs, g.Valid t) :
    t.falses gs hgs = gs.map fun g => (t.constAt [] g.id).map Val.toBool == some false := by
  have h : ∀ (xs : List {g // g ∈ gs}) (acc : List Bool) (m : EqMemo (t.constAt [])),
      (xs.foldl (fun (acc : List Bool × EqMemo (t.constAt [])) g =>
        let (r, m) := t.constAtM [] g.1.id (hgs g.1 g.2).1 acc.2
        ((r.1.map Val.toBool == some false) :: acc.1, m)) (acc, m)).1 =
        (xs.map fun g => (t.constAt [] g.1.id).map Val.toBool == some false).reverse ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc m; rfl
    | cons g xs ih =>
      intro acc m
      simp only [List.foldl_cons, (t.constAtM [] g.1.id (hgs g.1 g.2).1 m).1.2, ih, List.map_cons, List.reverse_cons,
        List.append_assoc, List.cons_append, List.nil_append]
  simp only [falses, h, List.append_nil, List.reverse_reverse]
  exact List.map_attach_eq_pmap.trans (List.pmap_eq_map (f := fun g : Tm .bool => (t.constAt [] g.id).map Val.toBool == some false) _)

/-- A node that folds to `false` with no parameters holds in no model. -/
theorem not_holds_of_folds {t : TermTable} {g : Tm .bool}
    (h : ((t.constAt [] g.id).map Val.toBool == some false) = true) (M : SolverModel) : ¬ t.Holds M g := by
  cases hc : t.constAt [] g.id with
  | none => simp [hc] at h
  | some w =>
    simp only [hc, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    simp only [Holds, den_of_constAt M (fun p w hp => by simp at hp) hc, h, Bool.false_eq_true, not_false_eq_true]

end TermTable

/-- `q`, none where it folds to `false` in its table. -/
def TmIn.unlessFalse {t : TermTable} (q : TmIn t .bool) : Option (TmIn t .bool) :=
  if t.foldsFalse q.tm q.valid then none else some q

theorem TmIn.unlessFalse_none {t : TermTable} {q : TmIn t .bool} (h : q.unlessFalse = none) (M : SolverModel) :
    ¬ (q.den M).toBool = true := by
  unfold TmIn.unlessFalse at h
  split at h
  · rename_i hf
    exact TermTable.not_holds_of_folds (TermTable.foldsFalse_eq _ _ q.valid ▸ hf) M
  · cases h

theorem TmIn.unlessFalse_some {t : TermTable} {q q' : TmIn t .bool} (h : q.unlessFalse = some q') : q' = q := by
  unfold TmIn.unlessFalse at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

def ruleNames (rules : List (String × Tm .bool)) : List String := dedupBy (· == ·) (rules.map (·.1))

/-- The bound question's assertion: the side conditions fail, or the invariants hold and the condition does not. -/
def boundT {t : TermTable} (side held cond : TmIn t .bool) : Build t (TmIn · .bool) :=
  (G.not side).bind fun h1 ns =>
  (G.not (cond.lift h1)).bind fun h2 nc =>
  (G.andT (held.lift (by le_chain)) nc).bind fun h3 a =>
  G.or (ns.lift (by le_chain)) a

def instHoldT {t : TermTable} (checks : InstanceChecks)
    (hv : AllIn InstanceCheck.Valid t checks.slots) : Build t (TmIn · .bool) :=
  G.allMap checks.slots fun hle c hc =>
    (G.not ⟨c.occupied.id, (hv c hc).occupied.le hle⟩).bind fun h1 n =>
    (RulesIn.all ⟨c.rules, fun p hp => ((hv c hc).rules p hp).le (by le_chain)⟩).bind fun h2 a =>
    G.or (n.lift h2) a

theorem PerMachine.mem_toList {β : Type} {d e : Ty} :
    {ms : List (MachineV T d e)} → (xs : PerMachine (fun _ => β) ms) → ∀ b ∈ xs.toList, ∃ p ∈ xs.toSigma, p.2 = b
  | _, .nil, _, h => by simp at h
  | _, .cons (m := m) x xs, b, h => by
    rcases List.mem_cons.1 h with he | h
    · exact ⟨⟨m, x⟩, by rw [PerMachine.toSigma_cons]; exact List.mem_cons_self, he.symm⟩
    · obtain ⟨p, hp, he⟩ := PerMachine.mem_toList xs b h
      exact ⟨p, by simp [hp], he⟩

/-- Whether no machine's instance checks are broken. -/
def ChecksIn.holdT {d e : Ty} {ms : List (MachineV T d e)} {t : TermTable} (cs : ChecksIn ms t) : Build t (TmIn · .bool) :=
  G.allMap cs.val.toList fun hle ic hic => instHoldT ic <| by
    obtain ⟨p, hp, rfl⟩ := PerMachine.mem_toList cs.val ic hic
    exact (cs.valid p hp).le hle

def invariantTargets {v : ServiceV T} (rules : List (String × Tm .bool)) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List FaultTarget :=
  (ruleNames rules).map (.invariant none) ++
    checks.toSigma.flatMap fun ⟨m, cs⟩ => (ruleNames (cs.slots.flatMap (·.rules))).map (.invariant (some m.name))

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

theorem _root_.Tazuna.Ir.StepKind.sorts_eq (h : InputsCoded L lf) (k : StepKind v) :
    (k.tys lf).mapM L.sort? = some (k.sorts h) := by
  cases k <;> simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil,
    h.caller.sort_eq, (h.command _).sort_eq, (h.query _).sort_eq, (h.response _).sort_eq, (h.event _).sort_eq,
    (h.key _).sort_eq] <;> rfl

theorem _root_.Tazuna.Ir.StepKind.tys_isStructureFree (hc : v.caller.isStructureFree T = true) (k : StepKind v) :
    ∀ t ∈ k.tys lf, t.isStructureFree T = true := by
  cases k <;> simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨hc, CommandEntry.payload_isStructureFree _⟩
  · exact ⟨hc, QueryEntry.payload_isStructureFree _⟩
  · exact ⟨rfl, (lf.shape _).response_isStructureFree⟩
  · exact SubscriptionV.event_isStructureFree _
  · rfl
  · exact MachineV.key_isStructureFree _

theorem _root_.Tazuna.Ir.StepKind.tys_within (k : StepKind v) : ∀ t ∈ k.tys lf, t.within T.has = true := by
  cases k <;> simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  · exact ⟨lf.tys.caller, lf.command_within (List.get_mem _ _)⟩
  · exact ⟨lf.tys.caller, lf.query_within (List.get_mem _ _)⟩
  · exact ⟨rfl, (lf.shapesWithin _ (List.getElem_mem _)).2⟩
  · exact lf.tys.subscriptions _ (List.get_mem _ _)
  · rfl
  · exact (lf.tys.machines _ (List.get_mem _ _)).1

/-- The types of a step's values but its request's id and its clock's advance. -/
def _root_.Tazuna.Ir.StepKind.valueTys (lf : LayoutFacts v) (k : StepKind v) : List Ty :=
  ((k.values lf).filter (·.2 == .value)).map (·.1)

theorem _root_.Tazuna.Ir.StepKind.mem_tys_of_valueTys {k : StepKind v} {t : Ty} (h : t ∈ k.valueTys lf) : t ∈ k.tys lf := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_filter.1 hx).1

/-- In the order questions are asked. -/
def _root_.Tazuna.Ir.StepKind.all (lf : LayoutFacts v) : List (StepKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++
    (List.finRange lf.shapes.length).map (fun k => .response (k.cast lf.length_shapes)) ++
    (List.finRange _).map .event ++ .clock :: (List.finRange _).filterMap fun j =>
      if h : (v.machines.get j).timers.isSome = true then some (.timer j h) else none

theorem _root_.Tazuna.Ir.StepKind.mem_all (k : StepKind v) : k ∈ StepKind.all lf := by
  cases k with
  | response k => simp [StepKind.all]; exact ⟨lf.shapeAt k, rfl⟩
  | timer j h => simp [StepKind.all]; exact h
  | _ => simp [StepKind.all]

def _root_.Tazuna.Ir.StepKind.cases (n : Nat) : StepKind v → List (StepCase v n)
  | .response k => (List.finRange n).map fun j => ⟨.response k, j⟩
  | .command i => [⟨.command i, ()⟩]
  | .query i => [⟨.query i, ()⟩]
  | .event i => [⟨.event i, ()⟩]
  | .clock => [⟨.clock, ()⟩]
  | .timer j h => [⟨.timer j h, ()⟩]

theorem StepCase.mem_cases {c : StepCase v n} {k : StepKind v} : c ∈ k.cases n ↔ c.kind = k := by
  obtain ⟨kd, slot⟩ := c
  constructor
  · intro h
    cases k <;> simp only [StepKind.cases, List.mem_map, List.mem_singleton] at h
    case response => obtain ⟨_, -, h⟩ := h; exact (congrArg StepCase.kind h).symm
    all_goals exact congrArg StepCase.kind h
  · rintro rfl
    cases kd <;> simp [StepKind.cases]

/-- The steps prove and the search's last step ask about, their values from the variable `b` on: every case of every kind
that can change the state. -/
def stepInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput lf n) :=
  ((StepKind.all lf).filter (·.writes)).flatMap fun k => (k.cases n).map (⟨·, b⟩)

theorem mem_stepInputs {n b : Nat} {inp : SymInput lf n} :
    inp ∈ stepInputs v lf n b ↔ inp.kind.writes = true ∧ inp.base = b := by
  simp only [stepInputs, List.mem_flatMap, List.mem_filter, List.mem_map, StepCase.mem_cases]
  constructor
  · rintro ⟨_, ⟨-, hw⟩, _, rfl, rfl⟩; exact ⟨hw, rfl⟩
  · rintro ⟨hw, rfl⟩; exact ⟨_, ⟨inp.kind.mem_all, hw⟩, _, rfl, rfl⟩

def StepCase.atFirst : StepCase v n → Bool
  | ⟨.response _, j⟩ => j.1 == 0
  | ⟨.command _, _⟩ | ⟨.query _, _⟩ | ⟨.event _, _⟩ | ⟨.clock, _⟩ | ⟨.timer .., _⟩ => true

def _root_.Tazuna.Ir.StepKind.firstSlot (n : Nat) : (k : StepKind v) → Option (k.Slot n)
  | .response _ => if h : 0 < n then some ⟨0, h⟩ else none
  | .command _ | .query _ | .event _ | .clock | .timer .. => some ()

theorem _root_.Tazuna.Ir.StepKind.atFirst_firstSlot {k : StepKind v} {slot : k.Slot n} (h : k.firstSlot n = some slot) :
    StepCase.atFirst ⟨k, slot⟩ = true := by
  cases k with
  | response =>
    simp only [StepKind.firstSlot, Option.dite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rfl
  | _ => rfl

/-- The steps prove asks about: one per input, a response's at the first pending slot. -/
def proveInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput lf n) :=
  (stepInputs v lf n b).filter (·.atFirst)

end

def StepOutIn.reached {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} {t : TermTable}
    (o : StepOutIn L v lf k t) : Build t (TmIn · .bool) :=
  match o.val, o.valid with
  | .command co, ho =>
    (RulesIn.all ⟨co.decided.ensures, ho.decided.ensures⟩).bind fun h1 al =>
    (G.andT ⟨co.decided.ok.id, ho.decided.ok.le h1⟩ al).bind fun h2 b =>
    AdmitIn.admittedAnd ⟨co.toAdmitOut, ho.admit.le (by le_chain)⟩ b
  | .response r, ho => .pure ⟨r.holds.id, ho.holds⟩
  | .clock c, ho | .timer c, ho => ClockIn.taken ⟨c, ho⟩
  | .query _, _ | .event _, _ => G.lit true

def StepOut.finish? {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} : StepOut L v lf k → Option (FinishOut L v lf)
  | .command o => some o.finish
  | .response o => some o.finish
  | .event o => some o
  | .clock o | .timer o => some o.finish
  | .query _ => none

def machineChecks {v : ServiceV T} (name : String) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List InstanceChecks :=
  checks.toSigma.filterMap fun ⟨m, cs⟩ => if m.name = name then some cs else none

def StepOut.invTargets {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} (o : StepOut L v lf k) : List FaultTarget :=
  match o.finish? with
  | some fo => invariantTargets fo.invariants fo.checks
  | none => []

section
variable {L : Layout T} {v : ServiceV T}

def OwnKindOut.targets {L : Layout T} {lf : LayoutFacts v} : OwnKindOut L v lf → List FaultTarget
  | .command name o => (ruleNames o.decided.ensures).map (.ensures name) ++ [.ownRequest name]
  | .query name _ => [.ownRequest name]

def SettleOut.targets {L : Layout T} {lf : LayoutFacts v} (o : SettleOut L v lf) : List FaultTarget :=
  o.steps.flatMap (fun st => st.2.kinds.flatMap (·.2.targets)) ++ [.cascade]

def StepOut.topTargets {L : Layout T} {lf : LayoutFacts v} {k : StepKind v} (o : StepOut L v lf k) : List FaultTarget :=
  match o with
  | .command co => (ruleNames co.decided.ensures).map (.ensures co.name)
  | .query _ | .response _ | .event _ | .clock _ | .timer _ => []

def StepOut.targets {L : Layout T} {lf : LayoutFacts v} {k : StepKind v} (o : StepOut L v lf k) : List FaultTarget :=
  o.invTargets ++ o.topTargets ++ match o.finish? with
    | some fo => fo.settle.targets
    | none => []

end

section
open TermTable

theorem instBroken_nil (X : TermTable) (M : SolverModel) (ic : InstanceChecks) :
    instBroken X M ic = [] ↔ ∀ c ∈ ic.slots, X.Holds M c.occupied → ∀ q ∈ c.rules, X.Holds M q.2 := by
  simp only [instBroken, List.flatMap_eq_nil_iff, List.mem_mergeSort, List.mem_filter, brokenIn_nil, and_imp, Holds]

theorem instHoldT_holds {t : TermTable} (ic : InstanceChecks)
    (hv : AllIn InstanceCheck.Valid t ic.slots) :
    (instHoldT ic hv).Keeps fun X h => ∀ M, (X.Holds M h.tm ↔ instBroken X M ic = []) := by
  unfold instHoldT
  refine (G.allMap_iff (fun (c : InstanceCheck ic.s) X M => X.Holds M c.occupied → ∀ q ∈ c.rules, X.Holds M q.2) _ _
    fun c hc _ hle => ?_).mono fun X _ h M => (h M).trans (instBroken_nil _ _ _).symm
  refine Build.Keeps.bind (G.not_holds _) fun h1 n hn => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h2 a ha => ?_
  refine (G.or_holds _ _).mono fun X hX hr M => ?_
  have x2 := (G.or _ _).le.trans hX
  refine (hr M).trans ?_
  rw [TmIn.lift_tm, hn X (by le_chain) M, TmIn.tm_mk, ha X x2 M]
  simp only [Holds]
  exact Decidable.imp_iff_not_or.symm

theorem ChecksIn.holdT_holds {d e : Ty} {ms : List (MachineV T d e)} {t : TermTable} (cs : ChecksIn ms t) :
    cs.holdT.Keeps fun X h => ∀ M, (X.Holds M h.tm ↔ ∀ ic ∈ cs.val.toList, instBroken X M ic = []) :=
  G.allMap_iff (fun ic X M => instBroken X M ic = []) _ _ fun ic _ _ _ => instHoldT_holds ic _

theorem boundT_holds {t : TermTable} (side held cond : TmIn t .bool) :
    (boundT side held cond).Keeps fun X b =>
      ∀ M, (X.Holds M b.tm ↔ ¬ X.Holds M side.tm ∨ (X.Holds M held.tm ∧ ¬ X.Holds M cond.tm)) := by
  unfold boundT
  refine Build.Keeps.bind (G.not_holds _) fun h1 ns hns => ?_
  refine Build.Keeps.bind (G.not_holds _) fun h2 nc hnc => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h3 a ha => ?_
  refine (G.or_holds _ _).mono fun X hX hb M => ?_
  have x3 := (G.or _ _).le.trans hX
  rw [hb M, TmIn.lift_tm, hns X (by le_chain) M, ha X x3 M, TmIn.lift_tm, hnc X (by le_chain) M, TmIn.lift_tm]

def brokenT (sel : String) (rules : List (String × Tm .bool)) {t : TermTable} (hr : ∀ p ∈ rules, p.2.Valid t) :
    Build t (TmIn · .bool) :=
  (G.mapT TmIn.plain (rules.filter fun r => r.1 = sel) fun hle p hp =>
    G.not ⟨p.2.id, (hr p (List.mem_filter.1 hp).1).le hle⟩).bind fun _ ns =>
  G.anyT ns.val ns.valid

theorem brokenT_keeps (sel : String) (rules : List (String × Tm .bool)) {t : TermTable}
    (hr : ∀ p ∈ rules, p.2.Valid t) :
    (brokenT sel rules hr).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ ∃ p ∈ rules, p.1 = sel ∧ ¬ X.Holds M p.2) := by
  unfold brokenT
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (p : String × Tm .bool) X n => ∀ M,
      (X.Holds M n ↔ ¬ X.Holds M p.2)) _ _ fun p _ _ _ => (G.not_holds _).mono fun _ _ h M => h M) fun h1 ns hns => ?_
  refine (G.anyT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, forall2_exists_iff (fun p n h => h M) (hns X ((G.anyT _ _).le.trans hX))]
  simp [List.mem_filter, and_assoc]

def instBrokenT (sel : String) (checks : List InstanceChecks) {t : TermTable}
    (hv : ∀ cs ∈ checks, AllIn InstanceCheck.Valid t cs.slots) : Build t (TmIn · .bool) :=
  have hv' : ∀ pr ∈ checks.flatMap (fun cs => cs.slots.map fun c => (c.occupied, c.rules)),
      pr.1.Valid t ∧ ∀ q ∈ pr.2, q.2.Valid t := fun pr hpr => by
    obtain ⟨cs, hcs, hpr⟩ := List.mem_flatMap.1 hpr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpr
    exact ⟨(hv cs hcs c hc).occupied, (hv cs hcs c hc).rules⟩
  (G.mapT TmIn.plain (checks.flatMap fun cs => cs.slots.map fun c => (c.occupied, c.rules)) fun hle pr hpr =>
    (brokenT sel pr.2 fun q hq => ((hv' pr hpr).2 q hq).le hle).bind fun h1 b =>
    G.and ⟨pr.1.id, (hv' pr hpr).1.le (by le_chain)⟩ b).bind fun _ cs =>
  G.anyT cs.val cs.valid

theorem instBrokenT_keeps (sel : String) (checks : List InstanceChecks) {t : TermTable}
    (hv : ∀ cs ∈ checks, AllIn InstanceCheck.Valid t cs.slots) :
    (instBrokenT sel checks hv).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      ∃ cs ∈ checks, ∃ c ∈ cs.slots, X.Holds M c.occupied ∧ ∃ p ∈ c.rules, p.1 = sel ∧ ¬ X.Holds M p.2) := by
  unfold instBrokenT
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (pr : Tm .bool × List (String × Tm .bool)) X a => ∀ M,
      (X.Holds M a ↔ X.Holds M pr.1 ∧ ∃ p ∈ pr.2, p.1 = sel ∧ ¬ X.Holds M p.2)) _ _ fun pr hpr _ hle => ?_)
    fun h1 cs hcs => ?_
  · refine Build.Keeps.bind (brokenT_keeps _ _ _) fun h1 b hb => ?_
    refine (G.and_holds _ _).mono fun X hX ha M => ?_
    rw [ha M, TmIn.tm_mk, hb X ((G.and _ _).le.trans hX) M]
  refine (G.anyT_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, forall2_exists_iff (fun pr a h => h M) (hcs X ((G.anyT _ _).le.trans hX))]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨cs, hm, c, hc, rfl⟩, h⟩; exact ⟨cs, hm, c, hc, h⟩
  · rintro ⟨cs, hm, c, hc, h⟩; exact ⟨_, ⟨cs, hm, c, hc, rfl⟩, h⟩

/-- An invariant rule of the service, or of an occupied instance of the machine, named `rule` fails. -/
def InvariantBroken {v : ServiceV T} (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool))
    (checks : PerMachine (fun _ => InstanceChecks) v.machines) : Option String → String → Prop
  | none, rule => ∃ p ∈ rules, p.1 = rule ∧ ¬ X.Holds M p.2
  | some m, rule => ∃ cs ∈ machineChecks m checks, ∃ c ∈ cs.slots, X.Holds M c.occupied ∧
      ∃ p ∈ c.rules, p.1 = rule ∧ ¬ X.Holds M p.2

def invariantBrokenT {v : ServiceV T} {t : TermTable} (rules : RulesIn t) (checks : ChecksIn v.machines t) :
    Option String → String → Build t (TmIn · .bool)
  | none, rule => brokenT rule rules.val rules.valid
  | some m, rule => instBrokenT rule (machineChecks m checks.val) fun cs hcs => by
    obtain ⟨⟨m', cs'⟩, hp, he⟩ := List.mem_filterMap.1 hcs
    dsimp only at he
    split at he
    · cases he
      exact checks.valid _ hp
    · cases he

theorem invariantBrokenT_keeps {v : ServiceV T} {t : TermTable} (rules : RulesIn t) (checks : ChecksIn v.machines t)
    (mach : Option String) (rule : String) : (invariantBrokenT rules checks mach rule).Keeps fun X c =>
      ∀ M, (X.Holds M c.tm ↔ InvariantBroken X M rules.val checks.val mach rule) := by
  unfold invariantBrokenT
  cases mach with
  | none => exact brokenT_keeps _ _ _
  | some m => exact instBrokenT_keeps _ _ _

/-- Where the invariants hold, none of them is broken. -/
theorem InvariantBroken.not_of_held {v : ServiceV T} {X : TermTable} {M : SolverModel} {rules : List (String × Tm .bool)}
    {checks : PerMachine (fun _ => InstanceChecks) v.machines} (hr : ∀ p ∈ rules, X.Holds M p.2)
    (hc : ∀ cs ∈ checks.toList, instBroken X M cs = []) (mach : Option String) (rule : String) :
    ¬ InvariantBroken X M rules checks mach rule := by
  cases mach with
  | none => exact fun ⟨p, hp, _, hn⟩ => hn (hr p hp)
  | some m =>
    rintro ⟨cs, hcs, c, hc', ho, p, hp, -, hn⟩
    obtain ⟨⟨m', cs'⟩, hs, he⟩ := List.mem_filterMap.1 hcs
    dsimp only at he
    split at he
    · cases he
      have hb := hc cs (PerMachine.toList_of_toSigma checks hs)
      simp only [instBroken, List.flatMap_eq_nil_iff, List.mem_mergeSort, List.mem_filter] at hb
      exact hn ((brokenIn_nil ..).1 (hb c ⟨hc', ho⟩) p hp)
    · cases he

theorem AdmitIn.admittedAnd_keeps {t : TermTable} (a : AdmitIn t) (rest : TmIn t .bool) :
    (a.admittedAnd rest).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔
      X.Holds M a.val.callerOk ∧ (∀ p ∈ a.val.rules, X.Holds M p.2) ∧ X.Holds M rest.tm) := by
  unfold AdmitIn.admittedAnd
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h1 al hal => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h2 b hb => ?_
  refine (G.andT_holds _ _).mono fun X hX hc M => ?_
  have x2 := (G.andT _ _).le.trans hX
  rw [hc M, TmIn.tm_mk, hb X x2 M, TmIn.lift_tm, hal X (by le_chain) M]; rfl

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}

/-- What `StepOutIn.reached` builds means: the step got past its admission, decision and ensures, or its response's
case or its clock's advance. -/
def StepOut.Reached (X : TermTable) (M : SolverModel) {k : StepKind v} : StepOut L v lf k → Prop
  | .command o => X.Holds M o.callerOk ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧ X.Holds M o.decided.ok ∧
      ∀ p ∈ o.decided.ensures, X.Holds M p.2
  | .response o => X.Holds M o.holds
  | .clock o | .timer o => X.Holds M o.timely ∧ X.Holds M o.found
  | .query _ | .event _ => True

theorem StepOutIn.reached_keeps {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t) :
    o.reached.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Reached X M) := by
  have htrue : (G.lit (t := t) true).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ True) :=
    (G.lit_holds true).mono fun _ _ h M => iff_of_true ((h M).2 rfl) trivial
  obtain ⟨o, ho⟩ := o
  unfold StepOutIn.reached
  cases o with
  | command co =>
    refine Build.Keeps.bind (RulesIn.all_holds _) fun h1 al hal => ?_
    refine Build.Keeps.bind (G.andT_holds _ _) fun h2 b hb => ?_
    refine (AdmitIn.admittedAnd_keeps _ _).mono fun X hX hc M => ?_
    have x2 := (AdmitIn.admittedAnd _ _).le.trans hX
    rw [hc M, hb X x2 M, TmIn.tm_mk, hal X (by le_chain) M]
    rfl
  | query => exact htrue
  | response r => exact fun _ _ _ => Iff.rfl
  | event => exact htrue
  | clock c | timer c =>
    exact ClockIn.taken_holds _

/-- What `OwnKindOut.breaks` builds means: the own request named by the target got past its rules and decision and
broke the ensures rule, or was inadmissible. -/
def OwnKindOut.Breaks (X : TermTable) (M : SolverModel) : OwnKindOut L v lf → FaultTarget → Prop
  | .command name o, .ensures c rule => name = c ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧ X.Holds M o.decided.ok ∧
      ∃ p ∈ o.decided.ensures, p.1 = rule ∧ ¬ X.Holds M p.2
  | .command name o, .ownRequest c => name = c ∧ (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2)
  | .query name o, .ownRequest c => name = c ∧ (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2)
  | _, _ => False

def OwnKindOut.breaks {t : TermTable} : (k : OwnKindOut L v lf) → k.Valid t → FaultTarget → Build t (TmIn · .bool)
  | .command name o, hk, .ensures c rule =>
    if name = c then
      (RulesIn.all ⟨o.rules, hk.admit.rules⟩).bind fun h1 al =>
      (brokenT rule o.decided.ensures fun p hp => (hk.decided.ensures p hp).le h1).bind fun h2 br =>
      (G.andT ⟨o.decided.ok.id, hk.decided.ok.le (by le_chain)⟩ br).bind fun h3 b =>
      G.andT (al.lift (by le_chain)) b
    else G.lit false
  | .command name o, hk, .ownRequest c =>
    if name = c then
      AdmitIn.inadmissible ⟨o.toAdmitOut, hk.admit⟩
    else G.lit false
  | .query name o, hk, .ownRequest c =>
    if name = c then
      AdmitIn.inadmissible ⟨o.toAdmitOut, hk.admit⟩
    else G.lit false
  | _, _, _ => G.lit false

theorem OwnKindOut.breaks_keeps {t : TermTable} (k : OwnKindOut L v lf) (hk : k.Valid t) (g : FaultTarget) :
    (k.breaks hk g).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ k.Breaks X M g) := by
  have lf0 : ∀ {P : TermTable → SolverModel → Prop}, (∀ X M, ¬ P X M) →
      (G.lit (t := t) false).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ P X M) :=
    fun hP => (G.lit_holds false).mono fun X _ h M => by rw [h M]; exact iff_of_false Bool.false_ne_true (hP X M)
  cases k with
  | command name o =>
    cases g with
    | ensures c rule =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine Build.Keeps.bind (RulesIn.all_holds _) fun h1 al hal => ?_
        refine Build.Keeps.bind (brokenT_keeps _ _ _) fun h2 br hbr => ?_
        refine Build.Keeps.bind (G.andT_holds _ _) fun h3 b hb => ?_
        refine (G.andT_holds _ _).mono fun X hX hr M => ?_
        have l3 := (G.andT _ _).le.trans hX
        rw [hr M, TmIn.lift_tm, hal X (by le_chain) M, hb X l3 M, TmIn.tm_mk,
          hbr X (by le_chain) M]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | ownRequest c =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine (AdmitIn.inadmissible_keeps _).mono fun X _ hr M => ?_
        rw [(hr M).2]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | _ => exact lf0 fun _ _ h => by simp [OwnKindOut.Breaks] at h
  | query name o =>
    cases g with
    | ownRequest c =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine (AdmitIn.inadmissible_keeps _).mono fun X _ hr M => ?_
        rw [(hr M).2]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | _ => exact lf0 fun _ _ h => by simp [OwnKindOut.Breaks] at h

/-- What `SettleOut.breaks` builds means: the cascade went over its limit, or some own step taken ran a kind that
breaks the target. -/
def SettleOut.Breaks (X : TermTable) (M : SolverModel) (o : SettleOut L v lf) : FaultTarget → Prop
  | .cascade => X.Holds M o.over
  | g => ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g

def SettleOut.breaks {t : TermTable} (o : SettleOut L v lf) (ho : o.Valid t) (g : FaultTarget) :
    Build t (TmIn · .bool) :=
  match g with
  | .cascade => .pure ⟨o.over.id, ho.over⟩
  | _ =>
    (G.mapT TmIn.plain o.steps fun hle s hs =>
      (G.mapT TmIn.plain s.2.kinds fun hle' k hk =>
        (k.2.breaks (((ho.steps s hs).2.1 k hk).2.le (by le_chain)) g).bind fun h1 b =>
        G.andT ⟨k.1.id, ((ho.steps s hs).2.1 k hk).1.le (by le_chain)⟩ b).bind fun h2 bs =>
      (G.anyT bs.val bs.valid).bind fun h3 y =>
      G.andT ⟨s.1.id, (ho.steps s hs).1.le (by le_chain)⟩ y).bind fun _ as =>
    G.anyT as.val as.valid

theorem SettleOut.breaks_keeps {t : TermTable} (o : SettleOut L v lf) (ho : o.Valid t) (g : FaultTarget) :
    (o.breaks ho g).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.Breaks X M g) := by
  unfold SettleOut.breaks
  split
  · intro X _ M; exact Iff.rfl
  rename_i hne
  have hb : ∀ X M, o.Breaks X M g ↔
      ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g := by
    intro X M; cases g <;> first | exact absurd rfl hne | exact Iff.rfl
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (s : Tm .bool × OwnStepOut L v lf) X a => ∀ M,
      (X.Holds M a ↔ X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g)) _ _
    fun s hs _ hle => ?_) fun h1 as has => ?_
  · refine Build.Keeps.bind (G.mapT_keeps (R := fun (k : Tm .bool × OwnKindOut L v lf) X a => ∀ M,
        (X.Holds M a ↔ X.Holds M k.1 ∧ k.2.Breaks X M g)) _ _ fun k hk _ hle' => ?_) fun h2 bs hbs => ?_
    · refine Build.Keeps.bind (OwnKindOut.breaks_keeps _ _ g) fun h1 b hb => ?_
      refine (G.andT_holds _ _).mono fun X hX ha M => ?_
      rw [ha M, TmIn.tm_mk, hb X ((G.andT _ _).le.trans hX) M]
    refine Build.Keeps.bind (G.anyT_holds _ _) fun h3 y hy => ?_
    refine (G.andT_holds _ _).mono fun X hX ha M => ?_
    have l3 := (G.andT _ _).le.trans hX
    rw [ha M, TmIn.tm_mk, hy X l3 M, forall2_exists_iff (fun k b h => h M) (hbs X (by le_chain))]
  refine (G.anyT_holds _ _).mono fun X hX hr M => ?_
  rw [hr M, forall2_exists_iff (fun s a h => h M) (has X ((G.anyT _ _).le.trans hX)), hb]

theorem StepOut.finish?_valid {k : StepKind v} {o : StepOut L v lf k} {X : TermTable} (ho : o.Valid X)
    {fo : FinishOut L v lf} (h : o.finish? = some fo) : fo.Valid X := by
  cases o with
  | command o => cases h; exact ho.finish
  | query o => cases h
  | response o => cases h; exact ho.finish
  | event o => cases h; exact ho
  | clock o | timer o => cases h; exact ho.finish

/-- What `FinishIn.broken` builds means (`InvariantBroken`). -/
def FinishOut.Broken (X : TermTable) (M : SolverModel) (fo : FinishOut L v lf) : Option String → String → Prop :=
  InvariantBroken X M fo.invariants fo.checks

def FinishIn.broken {t : TermTable} (fo : FinishIn L v lf t) : Option String → String → Build t (TmIn · .bool) :=
  invariantBrokenT ⟨fo.val.invariants, fo.valid.invariants⟩ ⟨fo.val.checks, fo.valid.checks⟩

theorem FinishIn.broken_keeps {t : TermTable} (fo : FinishIn L v lf t) (mach : Option String) (rule : String) :
    (fo.broken mach rule).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ fo.val.Broken X M mach rule) :=
  invariantBrokenT_keeps _ _ _ _

def AdmitIn.ensuresBroken {rej : Ty} {t : TermTable} (a : AdmitIn t) (d : DecideOut L v lf rej) (rule : String)
    (hd : d.ok.Valid t) (hen : ∀ p ∈ d.ensures, p.2.Valid t) : Build t (TmIn · .bool) :=
  (brokenT rule d.ensures hen).bind fun h1 br =>
  (G.andT ⟨d.ok.id, hd.le h1⟩ br).bind fun h2 b =>
  AdmitIn.admittedAnd (a.lift (by le_chain)) b

theorem AdmitIn.ensuresBroken_keeps {rej : Ty} {t : TermTable} (a : AdmitIn t) (d : DecideOut L v lf rej)
    (rule : String) (hd : d.ok.Valid t) (hen : ∀ p ∈ d.ensures, p.2.Valid t) :
    (a.ensuresBroken d rule hd hen).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ X.Holds M a.val.callerOk ∧
      (∀ p ∈ a.val.rules, X.Holds M p.2) ∧ X.Holds M d.ok ∧ ∃ p ∈ d.ensures, p.1 = rule ∧ ¬ X.Holds M p.2) := by
  unfold AdmitIn.ensuresBroken
  refine Build.Keeps.bind (brokenT_keeps _ _ _) fun h1 br hbr => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h2 b hb => ?_
  refine (AdmitIn.admittedAnd_keeps _ _).mono fun X hX hr M => ?_
  rw [hr M, hb X ((AdmitIn.admittedAnd _ _).le.trans hX) M, TmIn.tm_mk,
    hbr X (h2.trans ((AdmitIn.admittedAnd _ _).le.trans hX)) M, In.lift_val]

/-- The top-level target the command's own ensures rule names: the command ran past its admission and decision and
broke it. -/
def StepOut.TopBreaks (X : TermTable) (M : SolverModel) {k : StepKind v} (o : StepOut L v lf k) :
    FaultTarget → Prop
  | .ensures c rule => match o with
    | .command co => co.name = c ∧ X.Holds M co.callerOk ∧ (∀ p ∈ co.rules, X.Holds M p.2) ∧
        X.Holds M co.decided.ok ∧ ∃ p ∈ co.decided.ensures, p.1 = rule ∧ ¬ X.Holds M p.2
    | .query _ | .response _ | .event _ | .clock _ | .timer _ => False
  | _ => False

/-- What `StepOut.breaks` builds means. -/
def StepOut.Breaks (X : TermTable) (M : SolverModel) {k : StepKind v} (o : StepOut L v lf k) :
    FaultTarget → Prop
  | .invariant mach rule => ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧
      ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧ fo.Broken X M mach rule
  | g => o.TopBreaks X M g ∨ ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧ fo.settle.Breaks X M g

def StepOutIn.topBreaks {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t) :
    FaultTarget → Build t GoalsIn
  | .ensures c rule => match o.val, o.valid with
    | .command co, ho =>
      if co.name = c then
        (AdmitIn.ensuresBroken ⟨co.toAdmitOut, ho.admit⟩ co.decided rule ho.decided.ok ho.decided.ensures).bind fun _ x =>
        .pure ⟨[x.tm], fun _ hy => (List.mem_singleton.1 hy) ▸ x.valid⟩
      else .pure ⟨[], fun _ h => nomatch h⟩
    | .query _, _ | .response _, _ | .event _, _ | .clock _, _ | .timer _, _ => .pure ⟨[], fun _ h => nomatch h⟩
  | _ => .pure ⟨[], fun _ h => nomatch h⟩

theorem StepOutIn.topBreaks_keeps {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t)
    (g : FaultTarget) :
    (o.topBreaks g).Keeps fun X l => ∀ M, ((∃ x ∈ l.val, X.Holds M x) ↔ o.val.TopBreaks X M g) := by
  have none0 : ∀ {P : TermTable → SolverModel → Prop}, (∀ X M, ¬ P X M) →
      (Build.pure (F := GoalsIn) (t := t) ⟨[], fun _ h => nomatch h⟩).Keeps fun X l =>
        ∀ M, ((∃ x ∈ l.val, X.Holds M x) ↔ P X M) :=
    fun hP X _ M => iff_of_false (fun ⟨_, h, _⟩ => nomatch h) (hP X M)
  obtain ⟨o, ho⟩ := o
  cases g with
  | ensures c rule =>
    cases o with
    | command co =>
      unfold StepOutIn.topBreaks
      dsimp only
      split
      · rename_i hc
        refine Build.Keeps.bind (AdmitIn.ensuresBroken_keeps _ _ _ _ _) fun _ x hx X hX M => ?_
        simp only [Build.pure, List.mem_singleton, exists_eq_left, StepOut.TopBreaks, hc, true_and]
        exact hx X hX M
      · rename_i hc
        exact none0 fun _ _ h => hc h.1
    | _ => exact none0 fun _ _ h => h
  | _ => exact none0 fun _ _ h => h

/-- The terms whose truth is that the step breaks `g`. -/
def StepOutIn.breaks {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t) :
    FaultTarget → Build t (TmIn · .bool)
  | .invariant mach rule => match h : o.val.finish? with
    | some fo =>
      have hfv := StepOut.finish?_valid o.valid h
      o.reached.bind fun h1 r =>
      (SettleIn.faultT ⟨fo.settle, hfv.settle.le h1⟩).bind fun h2 f =>
      (G.not f).bind fun h3 nf =>
      (FinishIn.broken ⟨fo, hfv.le (by le_chain)⟩ mach rule).bind fun h4 b =>
      (G.andT (nf.lift h4) b).bind fun h5 a =>
      G.andT (r.lift (by le_chain)) a
    | none => G.lit false
  | g =>
    (o.topBreaks g).bind fun {t1} h1 top =>
    match h : o.val.finish? with
    | some fo =>
      have hfv := (StepOut.finish?_valid o.valid h).le h1
      (StepOutIn.reached (o.lift h1)).bind fun h2 r =>
      (fo.settle.breaks (hfv.settle.le h2) g).bind fun h3 b =>
      (G.andT (r.lift h3) b).bind fun h4 a =>
      G.anyT (top.val ++ [a.tm]) fun x hx => (List.mem_append.1 hx).elim
        (fun hx => (top.valid x hx).le (by le_chain))
        fun hx => (List.mem_singleton.1 hx) ▸ a.valid
    | none => G.anyT (top.val ++ []) fun x hx => top.valid x (by simpa using hx)

theorem StepOutIn.breaks_keeps {k : StepKind v} {t : TermTable} (o : StepOutIn L v lf k t)
    (g : FaultTarget) : (o.breaks g).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Breaks X M g) := by
  cases g
  case invariant mach rule =>
    simp only [StepOutIn.breaks]
    split
    · rename_i fo hfo
      refine Build.Keeps.bind (StepOutIn.reached_keeps _) fun h1 r hr => ?_
      refine Build.Keeps.bind (SettleIn.faultT_holds _) fun h2 f hf => ?_
      refine Build.Keeps.bind (G.not_holds _) fun h3 nf hnf => ?_
      refine Build.Keeps.bind (FinishIn.broken_keeps _ _ _) fun h4 b hb => ?_
      refine Build.Keeps.bind (G.andT_holds _ _) fun h5 a ha => ?_
      refine (G.andT_holds _ _).mono fun X hX hx M => ?_
      have l5 := (G.andT _ _).le.trans hX
      rw [hx M, TmIn.lift_tm, ha X l5 M, TmIn.lift_tm, hnf X (by le_chain) M,
        hf X (by le_chain) M, hb X (by le_chain) M,
        hr X (by le_chain) M]
      simp only [StepOut.Breaks, hfo, Option.some.injEq, exists_eq_left']
    · rename_i hfo
      intro X hX M
      rw [G.lit_holds false X hX M]
      simp [StepOut.Breaks, hfo]
  all_goals
    simp only [StepOutIn.breaks]
    refine Build.Keeps.bind (StepOutIn.topBreaks_keeps _ _) fun h1 top htop => ?_
    split
    · rename_i fo hfo
      refine Build.Keeps.bind (StepOutIn.reached_keeps _) fun h2 r hr => ?_
      refine Build.Keeps.bind (SettleOut.breaks_keeps _ _ _) fun h3 b hb => ?_
      refine Build.Keeps.bind (G.andT_holds _ _) fun h4 a ha => ?_
      refine (G.anyT_holds _ _).mono fun X hX hx M => ?_
      have l4 := (G.anyT _ _).le.trans hX
      rw [hx M]
      simp only [StepOut.Breaks, ← htop X (by le_chain) M, List.mem_append,
        List.mem_singleton, or_and_right, exists_or, exists_eq_left, hfo, Option.some.injEq, exists_eq_left',
        ha X l4 M, TmIn.lift_tm, In.lift_val, hr X (by le_chain) M, hb X (by le_chain) M]
    · rename_i hfo
      refine (G.anyT_holds _ _).mono fun X hX hx M => ?_
      rw [hx M]
      simp only [StepOut.Breaks, ← htop X ((G.anyT _ _).le.trans hX) M, List.append_nil, hfo, reduceCtorEq,
        false_and, exists_false, or_false]

end

end

/-- A question's assertions as nodes of `t`: its context, then its own. -/
structure AskedRoots (t : TermTable) where
  context : List (Tm .bool)
  asserts : List (Tm .bool)
  valid : ∀ x ∈ context ++ asserts, x.Valid t

/-- A question's assertions with their table. -/
abbrev Asked := Rooted AskedRoots

structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  asked : Asked

namespace TypedScript
variable (q : TypedScript)

/-- The question's script: its assertions as nodes of its table. -/
def script : Script q.asked.tab :=
  { datatypes := q.datatypes, vars := q.vars, shows := List.range q.tys.length,
    asserts := q.asked.val.context ++ q.asked.val.asserts, valid := q.asked.val.valid }

/-- The prefix the question's own assertions are asked after. -/
def contextScript : Script q.asked.tab :=
  { q.script with asserts := q.asked.val.context, valid := fun x hx => q.asked.val.valid x (List.mem_append_left _ hx) }

/-- The question's own assertions, as goals after its context. -/
def goals : Goals q.asked.tab :=
  ⟨q.asked.tab, .refl _, q.asked.val.asserts, fun x hx => q.asked.val.valid x (List.mem_append_right _ hx)⟩

/-- The question sent after its context. -/
def prefixed (header : List String) : Prefixed := (q.contextScript.sharedPrefix header).ask q.goals

/-- One of the question's assertions fails in `M`, read in its table. -/
def Refuted (M : SolverModel) : Prop :=
  ∃ x ∈ q.asked.val.context ++ q.asked.val.asserts, ¬ q.asked.tab.Holds M x

/-- The question with one more variable, of type `ty` and sort `srt`. -/
def addVar (ty : Ty) (srt : SmtSort) : TypedScript := { q with tys := q.tys ++ [ty], vars := q.vars ++ [srt] }

end TypedScript

/-- A question that says less than `q`, over the same variables: what refutes it refutes `q`, so where it is unsat `q`
need not be asked. -/
structure First (q : TypedScript) where
  ask : TypedScript
  datatypes : ask.datatypes = q.datatypes
  tys : ask.tys = q.tys
  vars : ask.vars = q.vars
  narrows : ∀ M, ask.Refuted M → q.Refuted M

/-- A question as prove poses it: the question, and the one asked before it, if any. The first is chosen from the spec
alone, so which of the two answered does not rest on what an earlier run kept. -/
structure Posed where
  full : TypedScript
  first? : Option (First full)

def Posed.addVar (p : Posed) (ty : Ty) (srt : SmtSort) : Posed :=
  ⟨p.full.addVar ty srt, p.first?.map fun f =>
    ⟨f.ask.addVar ty srt, f.datatypes, congrArg (· ++ [ty]) f.tys, congrArg (· ++ [srt]) f.vars, f.narrows⟩⟩

inductive KindRequest where
  | bound
  | target (j : Nat)

structure Question (L : Layout T) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  input : SymInput lf n
  target : Option FaultTarget
  /-- Which of the step's questions it is (`QuestionEnv.script`), and so the prefix it is sent after. -/
  request : KindRequest
  ask : Posed
  goalFalse : Bool

def stateTys (v : ServiceV T) : List Ty :=
  StateField.all.map (StateField.ty v) ++ v.machines.map (·.table)

def stateWidth (v : ServiceV T) : Nat := (stateTys v).length

theorem stateWidth_eq (v : ServiceV T) : stateWidth v = StateField.all.length + v.machines.length := by
  simp [stateWidth, stateTys]

structure StateContext (t : TermTable) where
  wf : TmIn t .bool
  below : TmIn t .bool
  names : TmIn t .bool

section
variable {L : Layout T} {v : ServiceV T}

theorem stateTys_sorted (lf : LayoutFacts v) (coded : StateCoded L lf) : ∀ t ∈ stateTys v, (L.sort? t).isSome = true := by
  obtain ⟨⟨her, -⟩, hms, hep, -, -⟩ := stateTysOk_iff.1 coded.ok
  intro t ht
  simp only [stateTys, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨f, -, rfl⟩ | ⟨m, hm, rfl⟩
  · cases f
    · exact sort?_of_has _ (coded.has _ (by simp [stepTys, StateField.ty])) (lf.sorted_state data_mem_stateTys her)
    · rfl
    · rfl
    · rfl
    · exact sort?_of_has _ (coded.has _ (by simp [stepTys, StateField.ty]))
        (sorted_of_embeddable _ (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1)))
  · exact sort?_of_has _ (coded.has _ (table_mem_stepTys hm)) (lf.sorted_state (table_mem_stateTys hm) (hms m hm).1)

/-- The sorts of the state's terms. -/
def stateSorts (lf : LayoutFacts v) (coded : StateCoded L lf) : List SmtSort :=
  ((stateTys v).mapM L.sort?).get ((mapM_isSome_iff _ _).2 (stateTys_sorted lf coded))

theorem stateSorts_eq (lf : LayoutFacts v) (coded : StateCoded L lf) :
    (stateTys v).mapM L.sort? = some (stateSorts (L := L) lf coded) :=
  (Option.some_get _).symm

theorem namesStateT_isSome (lf : LayoutFacts v) (coded : StateCoded L lf) {t : TermTable} (S : StateIn L v t) :
    (namesStateT L S).isSome := by
  obtain ⟨⟨her, -⟩, hms, -, -, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := .names S.fresh) v.data
    (lf.has_state data_mem_stateTys (coded.has _ (by simp [stepTys]))) her fun h => by simp [AtomCheck.names] at h)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (W := .names S.fresh) v.machines
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (coded.has _ (table_mem_stepTys hm)), (hms m hm).1,
      fun h => by simp [AtomCheck.names] at h⟩))
  simp [namesStateT, hf, hr]

theorem pendingBelowT_isSome {lf : LayoutFacts v} (coded : StateCoded L lf) {t : TermTable}
    (pending : TmIn t (L.sort pendingTable)) (nextId : TmIn t .int) : (pendingBelowT L pending nextId).isSome := by
  obtain ⟨x, hx⟩ := collD_of_has_table (coded.has pendingTable (by simp [stepTys]))
  simp only [pendingBelowT, Option.isSome_map]
  exact Option.isSome_iff_exists.2 ⟨x, collD_coll hx⟩

def stateContext (lf : LayoutFacts v) (coded : StateCoded L lf) {t : TermTable} (S : StateIn L v t) :
    Build t StateContext :=
  ((S.wf L lf).get (wf_isSome lf coded S)).bind fun h1 wf =>
  ((pendingBelowT L (S.pending.lift h1) (S.nextId.lift h1)).get (pendingBelowT_isSome coded _ _)).bind fun h2 below =>
  ((namesStateT L (S.lift (by le_chain))).get (namesStateT_isSome lf coded _)).bind fun h3 names =>
  .pure ⟨wf.lift (by le_chain), below.lift h3, names⟩

/-- The state's context: where the state terms decode to a state whose names stay below its counter, it holds, and
where its checks hold of terms in their sorts, the state decodes. -/
theorem stateContext_keeps (chk : Checked v) {lf : LayoutFacts v} (coded : StateCoded L lf) {t : TermTable}
    (S : StateIn L v t) : (stateContext lf coded S).Keeps fun X c =>
      (∀ M s, S.val.decode X M L lf = some s → Step.StateBelowCounter s →
        X.Holds M c.wf.tm ∧ X.Holds M c.below.tm ∧ X.Holds M c.names.tm) ∧
      ∀ M, Sorted L T v.data (X.den M S.val.data.id) →
        PendingSorted L lf (X.den M S.val.pending.id) → MachinesSorted X M L v.machines S.val.machines →
        (∃ n, X.den M S.val.now.id = .int n) → (∃ n, X.den M S.val.fresh.id = .int n) →
        (∃ n, X.den M S.val.nextId.id = .int n) →
        X.Holds M c.wf.tm → X.Holds M c.below.tm → ∃ s, S.val.decode X M L lf = some s := by
  unfold stateContext
  refine Build.Keeps.bind (StateIn.wf_keeps (Option.some_get _).symm) fun h1 w hw => ?_
  refine Build.Keeps.bind (pendingBelowT_keeps (lf := lf) (Option.some_get _).symm) fun h2 b hb => ?_
  refine Build.Keeps.bind (stateBelowCounter_names (lf := lf) chk.dataComparable chk.machinesComparable
    (Option.some_get _).symm) fun h3 n hn X hX => ⟨fun M s hs hsupp => ?_,
    fun M hd hp hm hnow hfr hnx hW hB => ?_⟩
  · have hR := decode_state hs
    exact ⟨SymState.wf_of_decode (hw X (by le_chain)) hs,
      (hb X (by le_chain) M s.pending s.nextId hR.pending hR.nextId).2 s.pending_lt, hn X hX M s hR hsupp⟩
  · exact Option.isSome_iff_exists.1 ((hw X (by le_chain) M hd hp hm hnow hfr hnx fun ps hps k hk =>
      (hb X (by le_chain) M ps k (decode_pending lf hps) hk).1 hB).1 hW)
end

/-- A step's questions as nodes of `t`: its context, its side conditions, its held invariants, its condition, the
bound question's assertion, and each target with its goal, in the targets' order. For the first questions (`First`):
what is left of the side conditions and of the condition without the invariants', and each invariant target with that
invariant held before the step. -/
structure KindRoots (t : TermTable) where
  context : List (Tm .bool)
  side : Tm .bool
  held : Tm .bool
  cond : Tm .bool
  bound : Tm .bool
  goals : List (FaultTarget × Tm .bool)
  codes : Tm .bool
  free : Tm .bool
  owns : List (FaultTarget × Tm .bool)
  valid_context : AllIn Tm.Valid t context
  valid_side : side.Valid t
  valid_held : held.Valid t
  valid_cond : cond.Valid t
  valid_bound : bound.Valid t
  valid_goals : AllIn RuleValid t goals
  valid_codes : codes.Valid t
  valid_free : free.Valid t
  valid_owns : AllIn RuleValid t owns

/-- Each part of a first question's context holds in `X` wherever the full question's part it stands for does. -/
structure KindRoots.Narrows {t : TermTable} (K : KindRoots t) (X : TermTable) : Prop where
  codes : ∀ M, X.Holds M K.side → X.Holds M K.codes
  free : ∀ M, X.Holds M K.cond → X.Holds M K.free
  owns : ∀ p ∈ K.owns, ∀ M, X.Holds M K.held → X.Holds M p.2

/-- A step's questions with their table. -/
abbrev KindTable := Rooted KindRoots

namespace KindTable
variable (K : KindTable)

/-- The context with the side conditions, the held invariants and the condition: what the questions about targets
are asked after. -/
def targetsContext : List (Tm .bool) := K.val.context ++ [K.val.side, K.val.held, K.val.cond]

/-- What the first questions about targets are asked after: the context with what is left of the side conditions and
of the condition without the invariants'. -/
def firstContext : List (Tm .bool) := K.val.context ++ [K.val.codes, K.val.free]

/-- What the first question about the `j`th target asserts: the target's own invariant held before the step, if it is
one, and its goal. -/
def firstAsserts (j : Nat) : List (Tm .bool) :=
  match K.val.goals[j]? with
  | some p => (K.val.owns.filter (·.1 == p.1)).map (·.2) ++ [p.2]
  | none => []

/-- Whether each goal folds to `false` with no parameters (`TermTable.falses`). -/
def falses : List Bool := K.tab.falses (K.val.goals.map (·.2)) fun _ h =>
  have ⟨p, hp, e⟩ := List.mem_map.1 h; e ▸ K.val.valid_goals p hp

theorem valid_targetsContext {x : Tm .bool} (h : x ∈ K.targetsContext) : x.Valid K.tab := by
  simp only [targetsContext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl
  · exact K.val.valid_context _ h
  · exact K.val.valid_side
  · exact K.val.valid_held
  · exact K.val.valid_cond

theorem mem_firstAsserts {j : Nat} {x : Tm .bool} (h : x ∈ K.firstAsserts j) :
    ∃ p, K.val.goals[j]? = some p ∧ ((∃ o ∈ K.val.owns, o.2 = x) ∨ p.2 = x) := by
  unfold firstAsserts at h
  cases hg : K.val.goals[j]? with
  | none => simp [hg] at h
  | some p =>
    simp only [hg, List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton] at h
    exact ⟨p, rfl, h.imp (fun ⟨o, ho, e⟩ => ⟨o, ho.1, e⟩) Eq.symm⟩

theorem valid_firstAsserts {j : Nat} {x : Tm .bool} (h : x ∈ K.firstAsserts j) : x.Valid K.tab := by
  obtain ⟨p, hp, ⟨o, ho, rfl⟩ | rfl⟩ := K.mem_firstAsserts h
  · exact K.val.valid_owns o ho
  · exact K.val.valid_goals p (List.mem_of_getElem? hp)

theorem valid_firstContext {x : Tm .bool} (h : x ∈ K.firstContext) : x.Valid K.tab := by
  simp only [firstContext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl
  · exact K.val.valid_context _ h
  · exact K.val.valid_codes
  · exact K.val.valid_free

end KindTable

/-- What a step's questions declare: the datatypes, and the variables with their types. -/
structure QuestionVars where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort

/-- What a step's questions are built from. It holds no part of the encoded step, so a question built from it where
it is sent, on a pool thread, cannot keep the service's IR alive and make every later walk of the IR count references
atomically. -/
structure QuestionEnv extends QuestionVars where
  /-- The step's questions' nodes, in a fork of the service's table. -/
  kind : KindTable
  narrows : kind.val.Narrows kind.tab

section
variable (L : Layout T) (v : ServiceV T) {lf : LayoutFacts v}
    (senv : ServiceEnv L v lf)

structure StepAsk (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind v) extends QuestionEnv where
  t : EncodedIn L v lf k kind.tab
  /-- The state the step starts from: the solver variables from 0. -/
  S : StateIn L v kind.tab

def StepAsk.ofNodes {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind v} {t : TermTable} (vars : QuestionVars)
    (E : Build t fun u => StateIn L v u × EncodedIn L v lf k u × KindRoots u) (h : E.val.2.2.Narrows E.tab) : StepAsk L v lf k :=
  ⟨⟨vars, .of E.tab E.val.2.2, h⟩, E.val.2.1, E.val.1⟩

/-- The targets a step's questions are about, in their order. -/
def stepTargets {lf : LayoutFacts v} {n : Nat} {inp : SymInput lf n} (t : EncodedStep L v lf inp.kind) :
    List FaultTarget :=
  dedupBy (· == ·) t.out.targets

/-- The target's own invariant holds; for a target that is no invariant, `true`. -/
def ownHeldT {v : ServiceV T} {t : TermTable} (rules : RulesIn t) (checks : ChecksIn v.machines t) :
    FaultTarget → Build t (TmIn · .bool)
  | .invariant mach rule => (invariantBrokenT rules checks mach rule).bind fun _ b => G.not b
  | _ => G.lit true

theorem ownHeldT_holds {v : ServiceV T} {t : TermTable} (rules : RulesIn t) (checks : ChecksIn v.machines t)
    (g : FaultTarget) : (ownHeldT rules checks g).Keeps fun X c => ∀ M, (∀ p ∈ rules.val, X.Holds M p.2) →
      (∀ cs ∈ checks.val.toList, instBroken X M cs = []) → X.Holds M c.tm := by
  unfold ownHeldT
  split
  · refine Build.Keeps.bind (invariantBrokenT_keeps _ _ _ _) fun h b hb => (G.not_holds _).mono fun X hX hn M hr hc => ?_
    rw [hn M, hb X ((G.not _).le.trans hX) M]
    exact InvariantBroken.not_of_held hr hc _ _
  · exact (G.lit_holds true).mono fun _ _ h M _ _ => (h M).2 rfl

theorem kindContext_valid {X : TermTable} {wf iwf below names case shape : Tm .bool} {asked : List (Tm .bool)}
    (h1 : wf.Valid X) (h2 : iwf.Valid X) (h3 : below.Valid X) (h4 : names.Valid X) (h5 : case.Valid X)
    (h6 : shape.Valid X) (ha : ∀ x ∈ asked, x.Valid X) :
    AllIn Tm.Valid X ([wf, iwf, below, names, case, shape] ++ asked) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact ha x hx

/-- The step's questions' nodes: the state's variables, the step encoded at them, its context, side conditions, held
invariants, condition, bound and each target's goal, built from `t`. -/
-- Irreducible: a type that names a step's questions (`{p // questions .. = p}`) would otherwise make the elaborator
-- run the whole encoder while it unfolds the type.
@[irreducible] def kindNodes [Runnable v] (chk : Checked v) (coded : StateCoded L lf)
    (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) :
    Build t fun u => StateIn L v u × EncodedIn L v lf inp.kind u × KindRoots u :=
  have hok := senv.ok
  have hc := chk.callerStructureFree
  (StateIn.vars (L := L) (v := v) (t := t) 0).bind fun {t1} h1 S =>
  (encodeStep L v senv inp (by le_chain) S).bind fun {t2} h2 es =>
  have he := es.valid
  (stateContext lf coded (S.lift h2)).bind fun {t3} h3 ctx =>
  (inp.wfT senv.inputs).bind fun {t4} h4 iwf =>
  (StepOutIn.case ⟨es.val.out, he.out.le (by le_chain)⟩).bind fun {t5} h5 case =>
  (shapesT v.machines senv.machines hok.machines (by le_chain) (S.tables.lift (by le_chain))
    (S.data.lift (by le_chain))).bind fun {t6} h6 shape =>
  (boundsT L (S.data.lift (by le_chain)) (S.tables.lift (by le_chain))).bind fun {t7} h7 bc =>
  (inputT L inp).bind fun {t8} h8 ic =>
  let asked := asking [bc.lift h8, ic]
  have hrc : RulesCode.Ok senv.tab v.invariants senv.code.service.invariants := hok.code.service.invariants
  (RulesCode.applyIn senv.tys.data hrc (by le_chain) (S.data.lift (by le_chain))).bind fun {t10} h10 ri =>
  (encodeInstChecks L v.machines senv.machines hok.machines (by le_chain)
    (S.tables.lift (by le_chain)) (S.data.lift (by le_chain)) (S.now.lift (by le_chain))).bind fun {t11} h11 rc =>
  have hfits : senv.code.service.invariantsFits.Valid t11 :=
    hok.code.service.fits.1.le (by le_chain)
  (G.andT (ri.2.lift h11) rc.2).bind fun {t12} h12 a1 =>
  (G.andT ⟨senv.code.service.invariantsFits.id, hfits.le h12⟩ a1).bind fun {t13} h13 a2 =>
  (G.andT ⟨es.val.sites.id, he.sites.le (by le_chain)⟩ a2).bind fun {t14} h14 a3 =>
  (G.andT ⟨es.val.codes.id, he.codes.le (by le_chain)⟩ a3).bind fun {t15} h15 side =>
  (RulesIn.all ⟨ri.1.val, fun p hp => (ri.1.valid p hp).le (by le_chain)⟩).bind fun {t16} h16 hr =>
  (ChecksIn.holdT ⟨rc.1.val, fun p hp c hc =>
    let h := rc.1.valid p hp c hc; ⟨h.occupied.le (by le_chain), h.key.le (by le_chain), fun q hq => (h.rules q hq).le (by le_chain)⟩⟩).bind
    fun {t18} h18 hc2 =>
  (G.andT (hr.lift h18) hc2).bind fun {t19} h19 held =>
  (boundT (side.lift (by le_chain)) held ⟨es.val.cond.id, he.cond.le (by le_chain)⟩).bind fun {t20} h20 bound =>
  have hout := he.out.le (by le_chain)
  (G.mapT (V := RuleValid) id (stepTargets L v es.val) fun hle g _ =>
    (StepOutIn.breaks ⟨es.val.out, hout.le hle⟩ g).bind fun _ x => .pure ⟨(g, x.tm), x.valid⟩).bind
    fun {t21} h21 goals =>
  (G.andT ⟨es.val.codes.id, he.codes.le (by le_chain)⟩ ⟨es.val.sites.id, he.sites.le (by le_chain)⟩).bind fun {t22} h22 codes =>
  have hrules : AllIn RuleValid t22 ri.1.val := fun p hp => (ri.1.valid p hp).le (by le_chain)
  have hchecks : ChecksValid t22 rc.1.val := fun p hp c hc =>
    let h := rc.1.valid p hp c hc; ⟨h.occupied.le (by le_chain), h.key.le (by le_chain), fun q hq => (h.rules q hq).le (by le_chain)⟩
  (G.mapT (V := RuleValid) id (invariantTargets ri.1.val rc.1.val) fun hle g _ =>
    (ownHeldT (v := v) ⟨ri.1.val, fun p hp => (hrules p hp).le hle⟩ ⟨rc.1.val, fun p hp => AllIn.le (hchecks p hp) hle⟩ g).bind
      fun _ x => .pure ⟨(g, x.tm), x.valid⟩).bind fun {t23} h23 owns =>
  .pure ⟨S.lift (by le_chain), es.lift (by le_chain),
    ⟨[ctx.wf.tm, iwf.tm, ctx.below.tm, ctx.names.tm, case.tm, shape.tm] ++ asked.map (·.tm), side.tm, held.tm,
      es.val.cond, bound.tm, goals.val, codes.tm, es.val.free, owns.val,
      kindContext_valid (ctx.wf.lift (by le_chain)).valid (iwf.lift (by le_chain)).valid (ctx.below.lift (by le_chain)).valid
        (ctx.names.lift (by le_chain)).valid (case.lift (by le_chain)).valid
        (shape.valid.le (by le_chain))
        (fun x hx => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact (c.lift (by le_chain)).valid),
      (side.lift (by le_chain)).valid, (held.lift (by le_chain)).valid, he.cond.le (by le_chain),
      (bound.lift (by le_chain)).valid, goals.valid.le (by le_chain), (codes.lift (by le_chain)).valid,
      he.free.le (by le_chain), owns.valid⟩⟩

open TermTable in
/-- What a step's question nodes mean in `X` (`kindNodes_keeps`), at the state variables `S`: the step's terms
(`StepMeans`), each context node, the side conditions, the held invariants, the condition, the bound and each
target's goal. -/
structure KindMeans [Runnable v] (chk : Checked v) (X : TermTable) (S : SymState L v)
    (inp : SymInput lf senv.nT) (t : EncodedStep L v lf inp.kind) {u : TermTable} (K : KindRoots u) : Prop where
  vars : S.IsVars X 0
  step : StepMeans X S inp t
  hit : ∀ M, t.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.pending.id) = true
  condEq : K.cond = t.cond
  contextMeans : ∃ wf iwf below names case shape bc ic asked,
    K.context = [wf, iwf, below, names, case, shape] ++ asked ∧ (∀ c ∈ asked, c = bc ∨ c = ic) ∧
    (∀ M s, S.decode X M L lf = some s → Step.StateBelowCounter s →
      X.Holds M wf ∧ X.Holds M below ∧ X.Holds M names) ∧
    (∀ M, Sorted L T v.data (X.den M S.data.id) → PendingSorted L lf (X.den M S.pending.id) →
      MachinesSorted X M L v.machines S.machines → (∃ n, X.den M S.now.id = .int n) →
      (∃ n, X.den M S.fresh.id = .int n) → (∃ n, X.den M S.nextId.id = .int n) →
      X.Holds M wf → X.Holds M below → ∃ s, S.decode X M L lf = some s) ∧
    (∀ M x, inp.decode M L chk.callerStructureFree = some x → X.Holds M iwf) ∧
    (∀ M, Forall2 (fun t x => Sorted L T t (M.vars x)) inp.tys inp.vars → X.Holds M iwf →
      ∃ x, inp.decode M L chk.callerStructureFree = some x) ∧
    (∀ M, X.Holds M case ↔ t.out.Hit X M) ∧
    (∀ M (dat : v.data.den0 T) (sms : Step.Machines v.machines), (∀ m ∈ v.machines, m.key.orderable T = true) →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M S.data.id) →
      MachinesRel X M L v.machines S.machines sms →
      (∀ sm ∈ sms.toSigma, sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt dat).map (Ty.erl sm.1.key)) →
      X.Holds M shape) ∧
    (∀ M (r : v.data.den0 T) (sms : Step.Machines v.machines),
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree r) (X.den M S.data.id) →
      MachinesRel X M L v.machines S.machines sms →
      (X.Holds M bc ↔ (L.written.data v.data r && L.written.instances v.machines sms) = true)) ∧
    (∀ M (x : Input v), inp.decode M L chk.callerStructureFree = some x →
      (X.Holds M ic ↔ L.written.input x = true))
  sideMeans : ∃ (rules : List (String × Tm .bool)) (ci : Tm .bool) (checks : PerMachine (fun _ => InstanceChecks) v.machines)
      (ck : Tm .bool),
    ci.Valid X ∧ (∀ p ∈ rules, p.2.Valid X) ∧
    (∀ p ∈ checks.toSigma, AllIn InstanceCheck.Valid X p.2.slots) ∧
    ck.Valid X ∧
    (∀ M, X.Holds M K.side ↔ X.Holds M t.codes ∧ X.Holds M t.sites ∧ RuleV.fits L.count v.invariants ∧
      X.Holds M ci ∧ X.Holds M ck) ∧
    (∀ M, X.Holds M K.held ↔ (∀ p ∈ rules, X.Holds M p.2) ∧ ∀ cs ∈ checks.toList, instBroken X M cs = []) ∧
    (∀ M, RuleV.fits L.count v.invariants → ∀ dat, RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat)
        (X.den M S.data.id) →
      (X.Holds M ci ↔ RuleV.appFits L.count v.invariants dat) ∧
      (X.Holds M ci → brokenIn X M rules = Step.broken (rulesAt v.invariants dat))) ∧
    (∀ M (dat : v.data.den0 T) (tnow : Int) (sms : Step.Machines v.machines),
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree dat) (X.den M S.data.id) →
      X.den M S.now.id = .int tnow → MachinesRel X M L v.machines S.machines sms →
      (X.Holds M ck ↔ instChecksFit L.count dat tnow sms) ∧
      ((∀ m ∈ v.machines, m.key.comparable T = true) → X.Holds M ck →
        checksBroken X M v.machines checks = instancesBroken dat tnow sms))
  boundMeans : ∀ M, X.Holds M K.bound ↔ ¬ X.Holds M K.side ∨ (X.Holds M K.held ∧ ¬ X.Holds M K.cond)
  goalsMean : Forall2 (fun g p => p.1 = g ∧ ∀ M, X.Holds M p.2 ↔ t.out.Breaks X M g) (stepTargets L v t) K.goals
  narrows : K.Narrows X


open TermTable in
theorem kindNodes_keeps [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) :
    (kindNodes L v senv chk coded inp h0).Keeps fun X r =>
      KindMeans L v senv chk X r.1.val inp r.2.1.val r.2.2 := by
  have hok := senv.ok
  unfold kindNodes
  refine Build.Keeps.bind (StateIn.vars_keeps 0) fun h1 S hS => ?_
  refine Build.Keeps.bind (encodeStep_keeps chk _ _ _ _) fun h2 es hes => ?_
  refine Build.Keeps.bind (stateContext_keeps chk coded _) fun h3 ctx hctx => ?_
  refine Build.Keeps.bind (SymInput.wfT_keeps senv.inputs (hc := chk.callerStructureFree) inp) fun h4 iwf hiwf => ?_
  refine Build.Keeps.bind (StepOutIn.case_keeps _) fun h5 case hcase => ?_
  refine Build.Keeps.bind (shapesT_keeps _ _ _ _ _ _) fun h6 shape hshape => ?_
  refine Build.Keeps.bind (boundsT_keeps _ _) fun h7 bc hbc => ?_
  refine Build.Keeps.bind (inputT_keeps (hc := chk.callerStructureFree) inp) fun h8 ic hic => ?_
  refine Build.Keeps.bind (RulesCode.applyIn_keeps v.data_isStructureFree _ _ _) fun h10 ri hri => ?_
  refine Build.Keeps.bind (encodeInstChecks_keeps _ _ _ _ _ _ _) fun h11 rc hrc => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h12 a1 ha1 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h13 a2 ha2 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h14 a3 ha3 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h15 side hside => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h16 hr hhr => ?_
  refine Build.Keeps.bind (ChecksIn.holdT_holds _) fun h18 hc2 hhc2 => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h19 held hheld => ?_
  refine Build.Keeps.bind (boundT_holds _ _ _) fun h20 bound hbound => ?_
  refine Build.Keeps.bind (G.mapT_keeps (R := fun g X p => p.1 = g ∧ ∀ M, (X.Holds M p.2 ↔ es.val.out.Breaks X M g))
    _ _ fun g _ _ hle => Build.Keeps.bind (StepOutIn.breaks_keeps _ g) fun _ _ hx X hX => ⟨rfl, hx X hX⟩) fun h21 goals hgoals => ?_
  refine Build.Keeps.bind (G.andT_holds _ _) fun h22 codes hcodes => ?_
  refine Build.Keeps.bind (G.mapT_keeps (R := fun _ X p => ∀ M, (∀ p ∈ ri.1.val, X.Holds M p.2) →
      (∀ cs ∈ rc.1.val.toList, instBroken X M cs = []) → X.Holds M p.2)
    _ _ fun g _ _ hle => Build.Keeps.bind (ownHeldT_holds _ _ g) fun _ _ hx X hX => hx X hX) fun h23 owns howns => ?_
  intro X hX
  dsimp only [Build.pure, In.lift_val]
  have e22 := h23.trans hX
  have e21 := h22.trans e22
  have e20 := h21.trans e21
  have e19 := h20.trans e20
  have e18 := h19.trans e19
  have e16 := h18.trans e18
  have e15 := h16.trans e16
  have e14 := h15.trans e15
  have e13 := h14.trans e14
  have e12 := h13.trans e13
  have e11 := h12.trans e12
  have e10 := h11.trans e11
  have e8 := h10.trans e10
  have e7 := h8.trans e8
  have e6 := h7.trans e7
  have e5 := h6.trans e6
  have e4 := h5.trans e5
  have e3 := h4.trans e4
  have e2 := h3.trans e3
  have e1 := h2.trans e2
  have htX := hes X e2
  have hctxX := hctx X e3
  have hiwfX := hiwf X e4
  have hriX := hri X e10
  have hckX := hrc X e11
  have hsideX : ∀ M, X.Holds M side.tm ↔ X.Holds M es.val.codes ∧ X.Holds M a3.tm := fun M => hside X e15 M
  have hheldX : ∀ M, X.Holds M held.tm ↔ (∀ p ∈ ri.1.val, X.Holds M p.2) ∧ ∀ cs ∈ rc.1.val.toList, instBroken X M cs = [] :=
    fun M => by rw [hheld X e19 M, TmIn.lift_tm, hhr X e16 M, hhc2 X e18 M]
  refine ⟨hS X e1, htX.1, htX.2, rfl, ?_, ?_, hbound X e20, ?_, ?_⟩
  · refine ⟨ctx.wf.tm, iwf.tm, ctx.below.tm, ctx.names.tm, case.tm, shape.tm, bc.tm, ic.tm, _, rfl,
      fun c hc => ?_, hctxX.1, hctxX.2, fun M => (hiwfX M).1, fun M => (hiwfX M).2, hcase X e5, hshape X e6, hbc X e7,
      hic X e8⟩
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    rcases List.mem_cons.1 (List.mem_filter.1 hc').1 with rfl | h
    · exact .inl rfl
    · exact .inr (congrArg TmIn.tm (List.mem_singleton.1 h))
  · have hfitsX : ∀ M, X.Holds M senv.code.service.invariantsFits ↔ RuleV.fits L.count v.invariants :=
      (hok.code.service.le (by le_chain)).fits.2
    refine ⟨ri.1.val, ri.2.tm, rc.1.val, rc.2.tm, (ri.2.lift e10).valid, fun p hp => (ri.1.valid p hp).le e10,
      fun p hp => (rc.1.valid p hp).le e11,
      (rc.2.lift e11).valid, fun M => ?_, fun M => ?_, hriX, hckX⟩
    · rw [hsideX M, ha3 X e14 M, TmIn.tm_mk, ha2 X e13 M, TmIn.tm_mk, hfitsX M, ha1 X e12 M,
        TmIn.lift_tm]
    · exact hheldX M
  · exact hgoals X e21
  · refine ⟨fun M h => ?_, fun M => es.valid.frees X e2 M, fun p hp M h => ?_⟩
    · obtain ⟨hc, h3⟩ := (hsideX M).1 h
      exact (hcodes X e22 M).2 ⟨hc, ((ha3 X e14 M).1 h3).1⟩
    · obtain ⟨g, -, hg⟩ := forall2_mem_right (howns X hX) p hp
      exact hg M ((hheldX M).1 h).1 ((hheldX M).1 h).2

theorem kindNodes_narrows [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT)
    {t : TermTable} (h0 : senv.tab.Le t) :
    (kindNodes L v senv chk coded inp h0).val.2.2.Narrows (kindNodes L v senv chk coded inp h0).tab :=
  (kindNodes_keeps L v senv chk coded inp h0 _ (TermTable.Le.refl _)).narrows

/-- The step's questions, its nodes built in a fork of the service's table. -/
def stepAsk [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    StepAsk L v lf inp.kind :=
  .ofNodes L ⟨senv.datatypes, stateTys v ++ inp.tys, stateSorts lf coded ++ inp.kind.sorts senv.inputs⟩
    (kindNodes L v senv chk coded inp (TermTable.le_fork _)) (kindNodes_narrows L v senv chk coded inp (TermTable.le_fork _))
end

namespace QuestionEnv
variable (q : QuestionEnv)

/-- The question whether the step's side conditions fail, or its invariants hold and its condition does not. -/
def bound : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars,
    .of q.kind.tab ⟨q.kind.val.context, [q.kind.val.bound], fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact q.kind.val.valid_context _ hx
      · exact q.kind.val.valid_bound⟩⟩

/-- The question of the goal `r`, built from the step's table, after the step's targets' prefix and `ctx`, built with
it. -/
def askWith (ctx : List (Tm .bool)) (r : Build q.kind.tab (TmIn · .bool)) (hv : ∀ x ∈ ctx, x.Valid r.tab) :
    TypedScript :=
  ⟨q.datatypes, q.tys, q.vars, .of r.tab ⟨q.kind.targetsContext ++ ctx, [r.val.tm], fun x hx => by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact (q.kind.valid_targetsContext hx).le r.le
    · exact hv x hx
    · exact r.val.valid⟩⟩

/-- The question of the goal `r`, built from the step's table, after the step's targets' prefix. -/
def ask (r : Build q.kind.tab (TmIn · .bool)) : TypedScript := q.askWith [] r fun _ h => nomatch h

/-- Where a part of the first questions' context fails, a part of the targets' does. -/
theorem firstContext_refutes {M : SolverModel} {x : Tm .bool} (hx : x ∈ q.kind.firstContext) (hn : ¬ q.kind.tab.Holds M x) :
    ∃ y ∈ q.kind.targetsContext, ¬ q.kind.tab.Holds M y := by
  simp only [KindTable.firstContext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl
  · exact ⟨x, List.mem_append_left _ hx, hn⟩
  · exact ⟨q.kind.val.side, by simp [KindTable.targetsContext], fun h => hn (q.narrows.codes M h)⟩
  · exact ⟨q.kind.val.cond, by simp [KindTable.targetsContext], fun h => hn (q.narrows.free M h)⟩

/-- `askWith`'s question, with no invariant held in its first question. -/
def poseWith (ctx : List (Tm .bool)) (r : Build q.kind.tab (TmIn · .bool)) (hv : ∀ x ∈ ctx, x.Valid r.tab) : Posed :=
  ⟨q.askWith ctx r hv, some
    { ask := ⟨q.datatypes, q.tys, q.vars, .of r.tab ⟨q.kind.firstContext ++ ctx, [r.val.tm], fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · exact (q.kind.valid_firstContext hx).le r.le
        · exact hv x hx
        · exact r.val.valid⟩⟩
      datatypes := rfl, tys := rfl, vars := rfl
      narrows := fun M ⟨x, hx, hn⟩ => by
        simp only [Rooted.of_val, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · obtain ⟨y, hy, hny⟩ := q.firstContext_refutes hx fun h =>
            hn ((TermTable.Holds.le r.le (q.kind.valid_firstContext hx).1).2 h)
          exact ⟨y, List.mem_append_left _ (List.mem_append_left _ hy),
            fun h => hny ((TermTable.Holds.le r.le (q.kind.valid_targetsContext hy).1).1 h)⟩
        · exact ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), hn⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hn⟩ }⟩

/-- `ask`'s question, with no invariant held in its first question. -/
def pose (r : Build q.kind.tab (TmIn · .bool)) : Posed := q.poseWith [] r fun _ h => nomatch h

/-- The question of the `j`th target's goal after the step's targets' prefix. -/
def target (j : Nat) : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars,
    .of q.kind.tab ⟨q.kind.targetsContext, (q.kind.val.goals[j]?.map (·.2)).toList, fun x hx => by
      simp only [List.mem_append, Option.mem_toList] at hx
      rcases hx with hx | hx
      · exact q.kind.valid_targetsContext hx
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact q.kind.val.valid_goals p (List.mem_of_getElem? hp)⟩⟩

/-- The first question of the `j`th target: its own invariant held, if it is one, and no other. -/
def targetFirst (j : Nat) : First (q.target j) where
  ask := ⟨q.datatypes, q.tys, q.vars, .of q.kind.tab ⟨q.kind.firstContext, q.kind.firstAsserts j, fun x hx =>
    (List.mem_append.1 hx).elim q.kind.valid_firstContext q.kind.valid_firstAsserts⟩⟩
  datatypes := rfl
  tys := rfl
  vars := rfl
  narrows := fun M ⟨x, hx, hn⟩ => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, hny⟩ := q.firstContext_refutes hx hn
      exact ⟨y, List.mem_append_left _ hy, hny⟩
    · obtain ⟨p, hp, ⟨o, ho, rfl⟩ | rfl⟩ := q.kind.mem_firstAsserts hx
      · exact ⟨q.kind.val.held, List.mem_append_left _ (show _ ∈ q.kind.targetsContext by simp [KindTable.targetsContext]), fun h => hn (q.narrows.owns o ho M h)⟩
      · exact ⟨p.2, List.mem_append_right _ (show p.2 ∈ (q.kind.val.goals[j]?.map (·.2)).toList by simp [hp]), hn⟩

/-- The step's question that `r` names. -/
def script : KindRequest → Posed
  | .bound => ⟨q.bound, none⟩
  | .target j => ⟨q.target j, some (q.targetFirst j)⟩

/-- The prefixes the step's questions about targets share, the full ones' and the first ones', each built where one of
its questions is sent first. -/
structure Prefixes where
  full : Thunk (SharedPrefix q.kind.tab)
  first : Thunk (SharedPrefix q.kind.tab)

def prefixes (header : List String) : q.Prefixes :=
  let after (context : {xs : List (Tm .bool) // ∀ x ∈ xs, x.Valid q.kind.tab}) := Thunk.mk fun _ =>
    Script.sharedPrefix { datatypes := q.datatypes, vars := q.vars, shows := List.range q.tys.length,
                          asserts := context.1, valid := context.2 } header
  ⟨after ⟨_, fun _ => q.kind.valid_targetsContext⟩, after ⟨_, fun _ => q.kind.valid_firstContext⟩⟩

/-- The step's question that `r` names as sent: the bound's after its own context, every other after the step's
targets' prefix. -/
def sent (ps : q.Prefixes) (header : List String) : KindRequest → Prefixed
  | .bound => q.bound.prefixed header
  | .target j => ps.full.get.ask (q.target j).goals

/-- The first question of the one `r` names as sent, after the step's first questions' prefix. -/
def sentFirst (ps : q.Prefixes) : KindRequest → Option Prefixed
  | .bound => none
  | .target j => some (ps.first.get.ask (q.targetFirst j).ask.goals)

end QuestionEnv

/-- A question for the solver pool, as data: what to build, built where it is sent. Its only closures are the targets'
prefixes' memos, which hold the step's scripts alone, so nothing a pool thread reaches through it is the service's IR. -/
inductive Request where
  /-- A step's question, with the prefixes of its targets' questions, shared by reference by every request made with them. -/
  | kind (q : QuestionEnv) (header : List String) (targets : {p : q.Prefixes // p = q.prefixes header}) (r : KindRequest)
  /-- A question sent after its own context, and its first after its own. -/
  | own (s : Posed) (header : List String)

namespace Request

def posed : Request → Posed
  | .kind q _ _ r => q.script r
  | .own s _ => s

def header : Request → List String
  | .kind _ header _ _ | .own _ header => header

def prefixed : Request → Prefixed
  | .kind q header targets r => q.sent targets.1 header r
  | .own s header => s.full.prefixed header

def first? : Request → Option Prefixed
  | .kind q _ targets r => q.sentFirst targets.1 r
  | .own s header => s.first?.map (·.ask.prefixed header)

end Request

section
variable (L : Layout T) (v : ServiceV T) {lf : LayoutFacts v}
    (senv : ServiceEnv L v lf)

def questionsOf (inp : SymInput lf senv.nT) (a : StepAsk L v lf inp.kind) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  (a.kind.val.goals.map (·.1), ⟨inp, none, .bound, a.script .bound, false⟩ ::
    (a.kind.val.goals.zip a.kind.falses).mapIdx fun j (g, f) => ⟨inp, some g.1, .target j, a.script (.target j), f⟩)

/-- Each step question of the input `inp`, its nodes built in a fork of the service's table. -/
def questions [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  questionsOf L v senv inp (stepAsk L v senv chk coded inp)

theorem stepAsk_fields [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    (stepAsk L v senv chk coded inp).datatypes = senv.datatypes ∧
      (stepAsk L v senv chk coded inp).tys = stateTys v ++ inp.tys ∧
      (stepAsk L v senv chk coded inp).vars = stateSorts lf coded ++ inp.kind.sorts senv.inputs :=
  ⟨rfl, rfl, rfl⟩

/-- What the step's questions' nodes mean, in the table they are built in (`KindMeans`). -/
theorem stepAsk_means [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT)
    {X : TermTable} (hX : (stepAsk L v senv chk coded inp).kind.tab.Le X) :
    KindMeans L v senv chk X (stepAsk L v senv chk coded inp).S.val inp
      (stepAsk L v senv chk coded inp).t.val (stepAsk L v senv chk coded inp).kind.val :=
  kindNodes_keeps L v senv chk coded inp (TermTable.le_fork _) X hX

/-- The step's questions' nodes are built in a fork of the service's table. -/
theorem stepAsk_le [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (inp : SymInput lf senv.nT) :
    senv.tab.Le (stepAsk L v senv chk coded inp).kind.tab :=
  (TermTable.le_fork _).trans (kindNodes L v senv chk coded inp (TermTable.le_fork _)).le

variable {L v senv} in
theorem mem_questions [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) {q : Question L v lf senv.nT} (h : q ∈ qs) :
    q = ⟨inp, none, .bound, (stepAsk L v senv chk coded inp).script .bound, false⟩ ∨
      ∃ j g f, ((stepAsk L v senv chk coded inp).kind.val.goals.zip (stepAsk L v senv chk coded inp).kind.falses)[j]? =
          some (g, f) ∧
        q = ⟨inp, some g.1, .target j, (stepAsk L v senv chk coded inp).script (.target j), f⟩ := by
  simp only [questions, questionsOf, Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl rfl
  · obtain ⟨j, hj, he⟩ := List.mem_mapIdx.1 h
    exact .inr ⟨j, _, _, List.getElem?_eq_getElem hj, he.symm⟩

variable {L v senv} in
/-- Each of a step's questions is the one its request names. -/
theorem questions_script [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask = (stepAsk L v senv chk coded inp).script q.request := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, -, rfl⟩ <;> rfl

variable {L v senv} in
theorem questions_ask [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask.full.datatypes = senv.datatypes ∧ q.ask.full.tys = stateTys v ++ inp.tys ∧
      q.ask.full.vars = stateSorts lf coded ++ inp.kind.sorts senv.inputs := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, -, rfl⟩ <;> exact stepAsk_fields L v senv chk coded inp

variable {L v senv} in
theorem questions_dts [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, L.datatypes? lf.table = some q.ask.full.datatypes :=
  fun q hq' => (questions_ask hq q hq').1 ▸ senv.hdatatypes

variable {L v senv} in
theorem questions_vars [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.full.tys.mapM L.sort? = some q.ask.full.vars := by
  intro q hq'
  obtain ⟨-, ht, hv⟩ := questions_ask hq q hq'
  rw [ht, hv, List.mapM_append, stateSorts_eq, show inp.tys.mapM L.sort? = _ from inp.kind.sorts_eq senv.inputs]
  rfl

variable {L v senv} in
theorem questions_tys [Runnable v] {chk : Checked v} {coded : StateCoded L lf} {inp : SymInput lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.full.tys = stateTys v ++ inp.tys :=
  fun q hq' => (questions_ask hq q hq').2.1

end

end Tazuna.Smt
