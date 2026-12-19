import Tazuna.Smt.Step
import Tazuna.Smt.Solver
import Tazuna.Smt.Names
import Tazuna.Smt.Shape
import Tazuna.Semantics.FaultTarget

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- The value `x` builds, which it has at every state. -/
def B.getO {α : Type} (x : OptionT B α) (h : ∀ st, ((x.run st).1).isSome = true) : B α := fun st =>
  match hr : x.run st with
  | (some a, st') => (a, st')
  | (none, _) => absurd (h st) (by simp [hr])

/-- The value `x` builds, which it has at every state. -/
def B.getE {α : Type} (x : EncM α) (h : ∀ st, ((x.run st).1).toOption.isSome = true) : B α := fun st =>
  match hr : x.run st with
  | (.ok a, st') => (a, st')
  | (.error _, _) => absurd (h st) (by simp [hr, Except.toOption])

namespace TermTable

/-- The id of field `j` of constructor `k` of datatype `d` at `i`, read through selectors of known constructors. -/
def fieldAt (t : TermTable) (d k j : Nat) (i : Nat) : Option {r : Nat // r < i} :=
  match h : t.get? i with
  | some n =>
    match n.op, hk : n.kids.toList with
    | .ctor d' k', ks =>
      if d' = d ∧ k' = k then
        match hx : ks[j]? with
        | some r => some ⟨r, (t.wf.fits i n h).below r (Array.mem_toList_iff.1 (hk ▸ List.mem_of_getElem? hx))⟩
        | none => none
      else none
    | .sel d2 k2 j2, b :: _ =>
      have hb : b < i := (t.wf.fits i n h).below b (Array.mem_toList_iff.1 (by rw [hk]; exact List.mem_cons_self))
      match t.fieldAt d2 k2 j2 b with
      | some y =>
        have := y.2
        (t.fieldAt d k j y.1).map fun x => ⟨x.1, by have := x.2; omega⟩
      | none => none
    | _, _ => none
  | none => none
termination_by i

/-- The value of node `n` at `i` where it is a constant, the parameters' constants `ps`, reading a node `j` below `i`
through `rec`: one step of `constAt`. -/
def constOf (t : TermTable) (ps : List (Option Val)) (i : Nat) (n : Node) (h : t.get? i = some n)
    (rec : List (Option Val) → (j : Nat) → j < i → Option Val) : Option Val :=
  let below {r : Nat} (hr : r ∈ n.kids.toList) : r < i := (t.wf.fits i n h).below r (Array.mem_toList_iff.1 hr)
  let kid (j : Nat) : Option Val :=
    (n.kids.toList[j]?).pbind fun r hr => rec ps r (below (List.mem_of_getElem? (Option.mem_def.1 hr)))
  let kids : List (Option Val) := n.kids.toList.attach.map fun r => rec ps r.1 (below r.2)
  match n.op with
  | .int x => some (.int x)
  | .str x => some (.str x)
  | .bool b => some (.bool b)
  | .not => (kid 0).map fun w => .bool !w.toBool
  | .and => match kid 0, kid 1 with
    | some x, some y => some (.bool (x.toBool && y.toBool))
    | some x, none => if x.toBool then none else some (.bool false)
    | none, some y => if y.toBool then none else some (.bool false)
    | none, none => none
  | .or => match kid 0, kid 1 with
    | some x, some y => some (.bool (x.toBool || y.toBool))
    | some x, none => if x.toBool then some (.bool true) else none
    | none, some y => if y.toBool then some (.bool true) else none
    | none, none => none
  | .ite => match kid 0 with
    | some w => if w.toBool then kid 1 else kid 2
    | none => match kid 1, kid 2 with
      | some (.bool x), some (.bool y) => if x = y then some (.bool x) else none
      | _, _ => none
  | .ctor d k => (kids.mapM id).map (.ctor d k)
  | .sel d k j => n.kids.toList.head?.pbind fun a ha =>
      (t.fieldAt d k j a).bind fun x => rec ps x.1 (Nat.lt_trans x.2 (below (List.mem_of_mem_head? ha)))
  | .param p => (ps[p]?).join
  | .call => n.kids.toList.head?.pbind fun b hb => rec kids.tail b (below (List.mem_of_mem_head? hb))
  | _ => none

/-- The value of the node at `i` where it is a constant, the parameters' constants `ps`. -/
def constAt (t : TermTable) (ps : List (Option Val)) (i : Nat) : Option Val :=
  match h : t.get? i with
  | none => none
  | some n => t.constOf ps i n h fun ps j _ => t.constAt ps j
termination_by i

theorem constAt_of_get {t : TermTable} {ps : List (Option Val)} {i : Nat} {n : Node} (h : t.get? i = some n) :
    t.constAt ps i = t.constOf ps i n h fun ps j _ => t.constAt ps j := by
  rw [constAt]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i n' h'
    rw [h] at h'
    cases h'
    rfl

theorem constAt_of_none {t : TermTable} {ps : List (Option Val)} {i : Nat} (h : t.get? i = none) :
    t.constAt ps i = none := by
  rw [constAt]
  split
  · rfl
  · rename_i h'; rw [h] at h'; cases h'

mutual
/-- `constAt ps i`, read through the memo `m` and recorded in it: a shared node is read once. -/
def constAtM (t : TermTable) (ps : List (Option Val)) (i : Nat) (m : EqMemo (t.constAt ps)) :
    {r // r = t.constAt ps i} × EqMemo (t.constAt ps) :=
  match m.find? i with
  | some r => (r, m)
  | none =>
    let r : {r // r = t.constAt ps i} × EqMemo (t.constAt ps) := match h : t.get? i with
      | none => (⟨none, (constAt_of_none h).symm⟩, m)
      | some n =>
        let kid (j : Nat) (m : EqMemo (t.constAt ps)) :
            {x // x = (n.kids.toList[j]?).bind (t.constAt ps)} × EqMemo (t.constAt ps) :=
          match hx : n.kids.toList[j]? with
          | some r =>
            have : r < i := (t.wf.fits i n h).below r (Array.mem_toList_iff.1 (List.mem_of_getElem? hx))
            let (x, m) := t.constAtM ps r m
            (⟨x.1, x.2⟩, m)
          | none => (⟨none, rfl⟩, m)
        let below : List {r // r < i} := n.kids.toList.attach.map fun r =>
          ⟨r.1, (t.wf.fits i n h).below r.1 (Array.mem_toList_iff.1 r.2)⟩
        have hbel : below.map Subtype.val = n.kids.toList := by simp [below]
        have hbmap : below.map (fun x => t.constAt ps x.1) = n.kids.toList.map (t.constAt ps) := by
          simp [below, Function.comp_def]
        have hc := constAt_of_get (ps := ps) h
        match hop : n.op with
        | .int x => (⟨some (.int x), by rw [hc]; simp only [constOf, hop]⟩, m)
        | .str x => (⟨some (.str x), by rw [hc]; simp only [constOf, hop]⟩, m)
        | .bool b => (⟨some (.bool b), by rw [hc]; simp only [constOf, hop]⟩, m)
        | .not => let (x, m) := kid 0 m; (⟨x.1.map fun w => .bool !w.toBool, by rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, x.2]⟩, m)
        | .and =>
          let (x, m) := kid 0 m
          let (y, m) := kid 1 m
          (⟨match x.1, y.1 with
            | some x, some y => some (.bool (x.toBool && y.toBool))
            | some x, none => if x.toBool then none else some (.bool false)
            | none, some y => if y.toBool then none else some (.bool false)
            | none, none => none, by rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, x.2, y.2]⟩, m)
        | .or =>
          let (x, m) := kid 0 m
          let (y, m) := kid 1 m
          (⟨match x.1, y.1 with
            | some x, some y => some (.bool (x.toBool || y.toBool))
            | some x, none => if x.toBool then some (.bool true) else none
            | none, some y => if y.toBool then some (.bool true) else none
            | none, none => none, by rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, x.2, y.2]⟩, m)
        | .ite =>
          let (c, m) := kid 0 m
          match hcv : c.1 with
          | some w =>
            let (x, m) := kid (if w.toBool then 1 else 2) m
            (⟨x.1, by
              rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind]; rw [← c.2, hcv, x.2]
              dsimp only
              cases w.toBool <;> simp⟩, m)
          | none =>
            let (x, m) := kid 1 m
            let (y, m) := kid 2 m
            (⟨match x.1, y.1 with
              | some (.bool x), some (.bool y) => if x = y then some (.bool x) else none
              | _, _ => none, by rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind]; rw [← c.2, hcv, x.2, y.2]⟩, m)
        | .ctor d k =>
          let (xs, m) := t.constsM ps i below m
          (⟨(xs.1.mapM id).map (.ctor d k), by rw [hc]; simp only [constOf, hop, List.map_attach_eq_pmap, List.pmap_eq_map, xs.2, hbmap]⟩, m)
        | .sel d k j => match hb : below with
          | a :: _ => match hf : t.fieldAt d k j a.1 with
            | some x =>
              have := x.2
              have := a.2
              let (r, m) := t.constAtM ps x.1 m
              (⟨r.1, by
                rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, ← hbel, hb, List.map_cons, List.head?_cons, Option.bind_some, hf]
                exact r.2⟩, m)
            | none => (⟨none, by
                rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, ← hbel, hb, List.map_cons, List.head?_cons, Option.bind_some, hf, Option.bind_none]⟩, m)
          | [] => (⟨none, by rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, ← hbel, hb, List.map_nil, List.head?_nil, Option.bind_none]⟩, m)
        | .param p => (⟨(ps[p]?).join, by rw [hc]; simp only [constOf, hop]⟩, m)
        | .call => match hb : below with
          | b :: args =>
            let (xs, m) := t.constsM ps i args m
            have := b.2
            (⟨(t.constAtM xs.1 b.1 .empty).1.1, by
              rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, List.map_attach_eq_pmap, List.pmap_eq_map, ← hbel, hb, List.map_cons, List.head?_cons, Option.bind_some, List.tail_cons, List.map_map]
              rw [(t.constAtM xs.1 b.1 .empty).1.2, xs.2]
              rfl⟩, m)
          | [] => (⟨none, by rw [hc]; simp only [constOf, hop, Option.pbind_eq_bind, ← hbel, hb, List.map_nil, List.head?_nil, Option.bind_none]⟩, m)
        | .var _ | .eq | .lt | .le | .add | .sub | .mul | .div | .mod | .len | .cat | .slt | .is _ _ | .app _ =>
          (⟨none, by rw [hc]; simp only [constOf, hop]⟩, m)
    (r.1, r.2.set i r.1.1 r.1.2)
termination_by (i, 1, 0)

/-- `constAtM` of each of `xs`, left to right. -/
def constsM (t : TermTable) (ps : List (Option Val)) (i : Nat) (xs : List {r // r < i}) (m : EqMemo (t.constAt ps)) :
    {rs // rs = xs.map fun x => t.constAt ps x.1} × EqMemo (t.constAt ps) :=
  match xs with
  | [] => (⟨[], rfl⟩, m)
  | x :: xs =>
    have := x.2
    let (r, m) := t.constAtM ps x.1 m
    let (rs, m) := t.constsM ps i xs m
    (⟨r.1 :: rs.1, by rw [r.2, rs.2]; rfl⟩, m)
termination_by (i, 0, xs.length)
end

theorem fieldAt_den {t : TermTable} {d k j : Nat} : ∀ {i : Nat} {x : {r // r < i}}, t.fieldAt d k j i = some x →
    ∀ M, t.den M x.1 = M.sel d k j (t.den M i) := by
  intro i
  induction i using Nat.strongRecOn generalizing d k j with
  | _ i ih =>
    intro x h M
    rw [fieldAt] at h
    split at h
    · rename_i n hn
      have hb : ∀ r ∈ n.kids.toList, r < i := fun r hr => (t.wf.fits i n hn).below r (Array.mem_toList_iff.1 hr)
      have ht := (t.wf.fits i n hn).typed
      split at h
      · rename_i _ d' k' hop
        split at h
        · rename_i hdk
          obtain ⟨rfl, rfl⟩ := hdk
          split at h
          · rename_i r hx
            cases h
            rw [den_get hn (M := M), hop]
            simp only [Op.eval, List.map_map]
            have hj : j < n.kids.toList.length := (List.getElem?_eq_some_iff.1 hx).1
            rw [SolverModel.sel_self M (by simpa using hj)]
            simp [(List.getElem?_eq_some_iff.1 hx).2]
          · cases h
        · cases h
      · rename_i _ d2 k2 j2 b rest hop hk
        rw [hop] at ht
        simp only [Op.fits, hk, List.map_cons, List.cons.injEq, beq_iff_eq] at ht
        have hrest : rest = [] := List.map_eq_nil_iff.1 ht.2
        subst hrest
        dsimp only at h
        split at h
        · rename_i y hy
          obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h
          have hbi : b < i := hb b (by simp [hk])
          rw [ih y.1 (Nat.lt_trans y.2 hbi) hx' M, ih b hbi hy M, den_get hn (M := M), hop, hk]
          rfl
        · cases h
      · cases h
    · cases h

theorem den_of_constAt {t : TermTable} : ∀ {i : Nat} (M : SolverModel) {ps : List (Option Val)} {w : Val},
    (∀ p w, ps[p]? = some (some w) → M.params p = w) → t.constAt ps i = some w → t.den M i = w := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro M ps w hps h
    cases hn : t.get? i with
    | none => rw [constAt_of_none hn] at h; cases h
    | some n =>
      have hb : ∀ r ∈ n.kids.toList, r < i := fun r hr => (t.wf.fits i n hn).below r (Array.mem_toList_iff.1 hr)
      have ht := (t.wf.fits i n hn).typed
      rw [constAt_of_get hn] at h
      rw [den_get hn]
      unfold constOf at h
      simp only [Option.pbind_eq_bind, List.map_attach_eq_pmap, List.pmap_eq_map] at h
      have kid : ∀ r ∈ n.kids.toList, ∀ w, t.constAt ps r = some w → t.den M r = w :=
        fun r hr w hw => ih r (hb r hr) M hps hw
      generalize n.kids.toList = l at hb ht h kid ⊢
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
      cases hop : n.op <;> rw [hop] at h ht <;> simp only [Op.fits] at ht <;> simp only at h
      all_goals first
        | (simp only [reduceCtorEq] at h; done)
        | skip
      case int x | str x | bool x => cases h; rfl
      case not =>
        obtain _ | ⟨a, _ | ⟨_, _⟩⟩ := l <;> simp at ht
        simp only [List.getElem?_cons_zero, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨w0, h0, rfl⟩ := h
        simp only [List.map_cons, List.map_nil, Op.eval, kid a List.mem_cons_self w0 h0]
      case and | or =>
        obtain _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ := l <;> simp at ht
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at h
        simp only [List.map_cons, List.map_nil, Op.eval]
        cases ha : t.constAt ps a <;> cases hb' : t.constAt ps b <;> rw [ha, hb'] at h <;> dsimp only at h
        · cases h
        all_goals first
          | (rename_i y; rw [kid b (by simp) y hb']; split at h <;> simp_all)
          | (rename_i x; rw [kid a (by simp) x ha]; split at h <;> simp_all)
          | (rename_i x y; rw [kid a (by simp) x ha, kid b (by simp) y hb']; cases h; rfl)
      case ite =>
        obtain _ | ⟨c, _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩⟩ := l <;> simp at ht
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at h
        simp only [List.map_cons, List.map_nil, Op.eval]
        cases hc : t.constAt ps c with
        | some wc =>
          rw [hc] at h
          dsimp only at h
          rw [kid c (by simp) wc hc]
          split at h
          · rename_i hw; simp only [hw, ite_true]; exact kid a (by simp) w h
          · rename_i hw; simp only [hw, ite_false, Bool.false_eq_true]; exact kid b (by simp) w h
        | none =>
          rw [hc] at h
          dsimp only at h
          split at h
          · rename_i x y hx hy
            split at h
            · rename_i hxy
              cases h; subst hxy
              rw [kid a (by simp) _ hx, kid b (by simp) _ hy]
              split <;> rfl
            · cases h
          · cases h
      case ctor d k =>
        obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [mapM_vals l vs kid hvs]
        simp only [Op.eval, List.map_map]
        rfl
      case sel d k j =>
        obtain _ | ⟨a, _ | ⟨_, _⟩⟩ := l <;> simp at ht
        simp only [List.head?_cons, Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨x, hx, hw⟩ := h
        have hai : a < i := hb a (by simp)
        simp only [List.map_cons, List.map_nil, Op.eval]
        rw [← fieldAt_den hx M]
        exact ih x.1 (Nat.lt_trans x.2 hai) M hps hw
      case param p =>
        simp only [Option.join_eq_some_iff] at h
        exact hps p w h
      case call =>
        obtain _ | ⟨b, as⟩ := l
        · simp at h
        simp only [List.head?_cons, Option.bind_some, List.map_cons, List.tail_cons] at h
        simp only [List.map_cons, Op.eval, List.map_map]
        refine ih b (hb b (by simp)) _ (fun p w hp => ?_) h
        simp only [List.getElem?_map, Option.map_eq_some_iff] at hp
        obtain ⟨r, hr, hw⟩ := hp
        refine SolverModel.at_params M ?_
        simp only [List.getElem?_map, hr, Option.map_some, Function.comp_apply,
          kid r (List.mem_cons_of_mem _ (List.mem_of_getElem? hr)) w hw]

/-- Whether `g` folds to `false` with no parameters. -/
def foldsFalse (t : TermTable) (g : Tm .bool) : Bool := ((t.constAtM [] g.id .empty).1.1.map Val.toBool) == some false

/-- Whether each of `gs` folds to `false` with no parameters, shared nodes read once for all. -/
def falses (t : TermTable) (gs : List (Tm .bool)) : List Bool :=
  (gs.foldl (fun (acc : List Bool × EqMemo (t.constAt [])) g =>
    let (r, m) := t.constAtM [] g.id acc.2
    ((r.1.map Val.toBool == some false) :: acc.1, m)) ([], .empty)).1.reverse

theorem foldsFalse_eq (t : TermTable) (g : Tm .bool) :
    t.foldsFalse g = ((t.constAt [] g.id).map Val.toBool == some false) := by
  simp only [foldsFalse, (t.constAtM [] g.id .empty).1.2]

theorem falses_eq (t : TermTable) (gs : List (Tm .bool)) :
    t.falses gs = gs.map fun g => (t.constAt [] g.id).map Val.toBool == some false := by
  have h : ∀ (gs : List (Tm .bool)) (acc : List Bool) (m : EqMemo (t.constAt [])),
      (gs.foldl (fun (acc : List Bool × EqMemo (t.constAt [])) g =>
        let (r, m) := t.constAtM [] g.id acc.2
        ((r.1.map Val.toBool == some false) :: acc.1, m)) (acc, m)).1 =
        (gs.map fun g => (t.constAt [] g.id).map Val.toBool == some false).reverse ++ acc := by
    intro gs
    induction gs with
    | nil => intro acc m; rfl
    | cons g gs ih =>
      intro acc m
      simp only [List.foldl_cons, (t.constAtM [] g.id m).1.2, ih, List.map_cons, List.reverse_cons,
        List.append_assoc, List.cons_append, List.nil_append]
  simp only [falses, h, List.append_nil, List.reverse_reverse]

/-- A node that folds to `false` with no parameters holds in no model. -/
theorem not_holds_of_folds {t : TermTable} {g : Tm .bool}
    (h : ((t.constAt [] g.id).map Val.toBool == some false) = true) (M : SolverModel) : ¬ t.Holds M g := by
  cases hc : t.constAt [] g.id with
  | none => simp [hc] at h
  | some w =>
    simp only [hc, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    simp only [Holds, den_of_constAt M (fun p w hp => by simp at hp) hc, h, Bool.false_eq_true, not_false_eq_true]

end TermTable

/-- `q`, none where it folds to `false` in the table it is built in. -/
def B.unlessFalse (q : Tm .bool) : B (Option (Tm .bool)) := fun st => (if st.foldsFalse q then none else some q, st)

/-- `unlessFalse` gives `q` itself, or none where `q` holds in no model. -/
theorem B.unlessFalse_made {st : TermTable} {q : Tm .bool} (hq : q.Valid st) :
    Made st (B.unlessFalse q st) fun X o => (o = none → ∀ M, ¬ X.Holds M q) ∧ ∀ q', o = some q' → q' = q := by
  refine ⟨TermTable.Le.refl _, fun X hX => ?_⟩
  unfold B.unlessFalse
  split
  · rename_i h
    exact ⟨fun _ M hh => TermTable.not_holds_of_folds (TermTable.foldsFalse_eq _ _ ▸ h) M
      ((TermTable.Holds.le hX hq.1).1 hh), fun _ h => nomatch h⟩
  · exact ⟨fun h => (nomatch h), fun _ h => (Option.some.inj h).symm⟩

def ruleNames (rules : List (String × Tm .bool)) : List String := dedupBy (· == ·) (rules.map (·.1))

def brokenT (sel : String) (rules : List (String × Tm .bool)) : B (Tm .bool) := do
  B.anyT (← (rules.filter fun r => r.1 = sel).mapM fun r => B.not r.2)

def instBrokenT (sel : String) (checks : List InstanceChecks) : B (Tm .bool) := do
  B.anyT (← (checks.flatMap fun cs => cs.slots.map fun c => (c.occupied, c.rules)).mapM fun (o, rs) => do
    B.and o (← brokenT sel rs))

/-- The bound question's assertion: the side conditions fail, or the invariants hold and the condition does not. -/
def boundT (side held cond : Tm .bool) : B (Tm .bool) := do
  B.or (← B.not side) (← B.andT held (← B.not cond))

def instHoldT (checks : InstanceChecks) : B (Tm .bool) := do
  B.allT (← checks.slots.mapM fun c => do B.or (← B.not c.occupied) (← B.allT (c.rules.map (·.2))))

def invariantTargets {v : ServiceV T} (rules : List (String × Tm .bool)) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List FaultTarget :=
  (ruleNames rules).map (.invariant none) ++
    checks.toSigma.flatMap fun ⟨m, cs⟩ => (ruleNames (cs.slots.flatMap (·.rules))).map (.invariant (some m.name))

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

theorem SymInput.sorts_eq (h : InputsCoded L lf) : (inp : SymInput L v lf n) → inp.tys.mapM L.sort? = some (inp.sorts h)
  | .command i .. => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, h.caller.sort_eq, (h.command i).sort_eq]; rfl
  | .query i .. => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, h.caller.sort_eq, (h.query i).sort_eq]; rfl
  | .response k .. => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, (h.response k).sort_eq]; rfl
  | .event i _ => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, (h.event i).sort_eq]; rfl
  | .clock _ => rfl
  | .timer j _ => by simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, (h.key j).sort_eq]; rfl

def SymInput.valueTys (inp : SymInput L v lf n) : List Ty := (inp.slots.filter (·.2 == .value)).map (·.1)

theorem SymInput.mem_tys_of_valueTys {inp : SymInput L v lf n} {t : Ty} (h : t ∈ inp.valueTys) : t ∈ inp.tys := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_filter.1 hx).1

def PickKind.all (v : ServiceV T) : List (PickKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++ [.response] ++ (List.finRange _).map .event ++
    .clock :: (List.finRange _).map .timer

theorem PickKind.mem_all {v : ServiceV T} (k : PickKind v) : k ∈ PickKind.all v := by
  cases k <;> simp [PickKind.all]

def PickKind.inputs {L : Layout} {v : ServiceV T} (lf : LayoutFacts v) (n : Nat) (responses : Bool) :
    PickKind v → List (Nat → SymInput L v lf n)
  | .command i => [fun b => .command i b (b + 1)]
  | .query i => [fun b => .query i b (b + 1)]
  | .response => if responses then (List.finRange lf.shapes.length).flatMap fun k => (List.finRange n).map fun j =>
      fun b => .response k j b (b + 1) else []
  | .event i => [fun b => .event i b]
  | .clock => [fun b => .clock b]
  | .timer j => if (v.machines.get j).timers.isSome then [fun b => .timer j b] else []

def PickKind.writes {v : ServiceV T} : PickKind v → Bool
  | .query _ => false
  | .command _ | .response | .event _ | .clock | .timer _ => true

def stepInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput L v lf n) :=
  ((PickKind.all v).filter PickKind.writes).flatMap fun k => (k.inputs lf n true).map (· b)

theorem mem_stepInputs {n b : Nat} {inp : SymInput L v lf n} :
    inp ∈ stepInputs v lf n b ↔
      (((∃ i, i ∈ List.finRange v.commands.length ∧ .command i b (b + 1) = inp) ∨
          ∃ k, k ∈ List.finRange lf.shapes.length ∧ ∃ j, j ∈ List.finRange n ∧ .response k j b (b + 1) = inp) ∨
        ∃ i, i ∈ List.finRange v.subscriptions.length ∧ .event i b = inp) ∨
        inp = .clock b ∨ ∃ j, j ∈ v.timed ∧ .timer j b = inp := by
  have mem (k : PickKind v) (f : Nat → SymInput L v lf n) (hw : k.writes = true) (hf : f ∈ k.inputs lf n true) :
      f b ∈ stepInputs v lf n b :=
    List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨k.mem_all, hw⟩, List.mem_map.2 ⟨f, hf, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨k, hk, f, hf, rfl⟩ : ∃ k ∈ (PickKind.all v).filter PickKind.writes, ∃ f ∈ k.inputs lf n true, f b = inp := by
      simpa [stepInputs] using h
    cases k <;> simp [PickKind.inputs, PickKind.writes, ServiceV.timed] at hf hk ⊢
    · subst hf; exact .inl (.inl (.inl ⟨_, rfl⟩))
    · obtain ⟨k, j, rfl⟩ := hf; exact .inl (.inl (.inr ⟨k, j, rfl⟩))
    · subst hf; exact .inl (.inr ⟨_, rfl⟩)
    · subst hf; exact .inr (.inl rfl)
    · obtain ⟨ht, rfl⟩ := hf; exact .inr (.inr ⟨_, ht, rfl⟩)
  · rintro (((⟨i, -, rfl⟩ | ⟨k, -, j, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl | ⟨j, hj, rfl⟩)
    · exact mem (.command i) (fun b => .command i b (b + 1)) rfl (List.mem_singleton_self _)
    · exact mem .response (fun b => .response k j b (b + 1)) rfl
        (List.mem_flatMap.2 ⟨k, List.mem_finRange k, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)
    · exact mem (.event i) (fun b => .event i b) rfl (List.mem_singleton_self _)
    · exact mem .clock (fun b => .clock b) rfl (List.mem_singleton_self _)
    · exact mem (.timer j) (fun b => .timer j b) rfl (by simp only [PickKind.inputs, (List.mem_filter.1 hj).2, ite_true, List.mem_singleton])

def SymInput.atFirst : SymInput L v lf n → Bool
  | .response _ j _ _ => j.1 == 0
  | .command .. | .query .. | .event .. | .clock .. | .timer .. => true

/-- The steps prove asks about: one per input, a response's at the first pending slot. -/
def proveInputs (v : ServiceV T) (lf : LayoutFacts v) (n b : Nat) : List (SymInput L v lf n) :=
  (stepInputs v lf n b).filter (·.atFirst)

theorem proveInputs_sub {n b : Nat} {inp : SymInput L v lf n}
    (h : inp ∈ proveInputs v lf n b) : inp ∈ stepInputs v lf n b :=
  (List.mem_filter.1 h).1

end

def StepOut.reached {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} : StepOut L v lf k → B (Tm .bool)
  | .command o => do o.admittedAnd (← B.andT o.decided.ok (← B.allT (o.decided.ensures.map (·.2))))
  | .response o => pure o.holds
  | .clock o => o.taken
  | _ => tt

def AdmitOut.ensuresBroken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {rej : Ty} (a : AdmitOut)
    (d : DecideOut L v lf rej) (rule : String) : B (Tm .bool) := do
  a.admittedAnd (← B.andT d.ok (← brokenT rule d.ensures))

def StepOut.finish? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} : StepOut L v lf k → Option (FinishOut L v lf)
  | .command o => some o.finish
  | .response o => some o.finish
  | .event o => some o
  | .clock o => some o.finish
  | _ => none

def machineChecks {v : ServiceV T} (name : String) (checks : PerMachine (fun _ => InstanceChecks) v.machines) :
    List InstanceChecks :=
  checks.toSigma.filterMap fun ⟨m, cs⟩ => if m.name = name then some cs else none

def FinishOut.broken {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (fo : FinishOut L v lf) (mach : Option String) (rule : String) : B (Tm .bool) :=
  match mach with
  | none => brokenT rule fo.invariants
  | some m => instBrokenT rule (machineChecks m fo.checks)

def StepOut.invTargets {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) : List FaultTarget :=
  match o.finish? with
  | some fo => invariantTargets fo.invariants fo.checks
  | none => []

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

def OwnKindOut.targets {L : Layout} {lf : LayoutFacts v} : OwnKindOut L v lf → List FaultTarget
  | .command name o => (ruleNames o.decided.ensures).map (.ensures name) ++ [.ownRequest name]
  | .query name _ => [.ownRequest name]

def OwnKindOut.breaks {L : Layout} {lf : LayoutFacts v} : OwnKindOut L v lf → FaultTarget → B (Tm .bool)
  | .command name o, .ensures c rule =>
    if name = c then do B.andT (← B.allT (o.rules.map (·.2))) (← B.andT o.decided.ok (← brokenT rule o.decided.ensures))
    else B.lit false
  | .command name o, .ownRequest c => if name = c then o.inadmissible else B.lit false
  | .query name o, .ownRequest c => if name = c then o.inadmissible else B.lit false
  | _, _ => B.lit false

def SettleOut.targets {L : Layout} {lf : LayoutFacts v} (o : SettleOut L v lf) : List FaultTarget :=
  o.steps.flatMap (fun st => st.2.kinds.flatMap (·.2.targets)) ++ [.cascade]

def SettleOut.breaks {L : Layout} {lf : LayoutFacts v} (o : SettleOut L v lf) : FaultTarget → B (Tm .bool)
  | .cascade => pure o.over
  | g => do
    B.anyT (← o.steps.mapM fun st => do
      B.andT st.1 (← B.anyT (← st.2.kinds.mapM fun k => do B.andT k.1 (← k.2.breaks g))))

def StepOut.topTargets {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) : List FaultTarget :=
  match o, cmd with
  | .command co, some c => (ruleNames co.decided.ensures).map (.ensures c)
  | _, _ => []

def StepOut.topBreaks {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) :
    FaultTarget → B (List (Tm .bool))
  | .ensures c rule => match o with
    | .command co => if cmd = some c then do
        pure [← co.ensuresBroken co.decided rule]
      else pure []
    | _ => pure []
  | _ => pure []

def StepOut.targets {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) : List FaultTarget :=
  o.invTargets ++ o.topTargets cmd ++ match o.finish? with
    | some fo => fo.settle.targets
    | none => []

def StepOut.breaks {L : Layout} {lf : LayoutFacts v} {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) :
    FaultTarget → B (Tm .bool)
  | .invariant mach rule => match o.finish? with
    | some fo => do B.andT (← o.reached) (← B.andT (← B.not (← fo.settle.faultT)) (← fo.broken mach rule))
    | none => B.lit false
  | g => do
    let top ← o.topBreaks cmd g
    let rest ← match o.finish? with
      | some fo => do pure [← B.andT (← o.reached) (← fo.settle.breaks g)]
      | none => pure []
    B.anyT (top ++ rest)

end

theorem forall2_all_iff {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop} (h : ∀ a b, R a b → (Q b ↔ P a)) :
    {as : List α} → {bs : List β} → Forall2 R as bs → ((∀ b ∈ bs, Q b) ↔ ∀ a ∈ as, P a)
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨hab, hr⟩ => by
    simp only [List.mem_cons, forall_eq_or_imp]; rw [h a b hab, forall2_all_iff h hr]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_exists_iff {α β : Type} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (h : ∀ a b, R a b → (Q b ↔ P a)) :
    {as : List α} → {bs : List β} → Forall2 R as bs → ((∃ b ∈ bs, Q b) ↔ ∃ a ∈ as, P a)
  | [], [], _ => by simp
  | a :: as, b :: bs, ⟨hab, hr⟩ => by
    simp only [List.mem_cons, exists_eq_or_imp]; rw [h a b hab, forall2_exists_iff h hr]
  | [], _ :: _, h | _ :: _, [], h => h.elim

section
open TermTable

theorem holds_anyT_iff {X : TermTable} {M : SolverModel} {as : List (Tm .bool)} {b : Tm .bool}
    (h : X.den M b.id = .bool (as.any fun a => (X.den M a.id).toBool)) : X.Holds M b ↔ ∃ a ∈ as, X.Holds M a := by
  simp [Holds, h, Val.toBool, List.any_eq_true]

theorem instBroken_nil (X : TermTable) (M : SolverModel) (ic : InstanceChecks) :
    instBroken X M ic = [] ↔ ∀ c ∈ ic.slots, X.Holds M c.occupied → ∀ q ∈ c.rules, X.Holds M q.2 := by
  simp only [instBroken, List.flatMap_eq_nil_iff, List.mem_mergeSort, List.mem_filter, brokenIn_nil, and_imp, Holds]

theorem instHoldT_made {st : TermTable} {ic : InstanceChecks}
    (hv : ∀ c ∈ ic.slots, c.occupied.Valid st ∧ ∀ q ∈ c.rules, q.2.Valid st) :
    Made st (instHoldT ic st) fun X h => h.Valid X ∧ ∀ M, (X.Holds M h ↔ instBroken X M ic = []) := by
  unfold instHoldT
  refine Made.bind' (Made.mapM (R := fun (c : InstanceCheck ic.s) X a => a.Valid X ∧ ∀ M,
      (X.Holds M a ↔ (X.Holds M c.occupied → ∀ q ∈ c.rules, X.Holds M q.2))) ic.slots fun c hc st' h' => ?_)
    fun as st1 h1 has => ?_
  · refine Made.bind' (B.not_made ((hv c hc).1.le h')) fun n st2 h2 hn => ?_
    refine Made.bind' (B.allT_made (as := c.rules.map (·.2)) fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact ((hv c hc).2 p hp).le (h'.trans h2)) fun a st3 h3 ha => ?_
    have vo := B.or_made ((hn _ (Le.refl _)).1.le h3) (ha _ (Le.refl _)).1
    have h4 := vo.le
    refine vo.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
    have haX := (ha X (by le_chain)).2 M
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at haX
    have e : X.Holds M r ↔ (!(X.den M c.occupied.id).toBool || (X.den M a.id).toBool) = true := by
      simp only [Holds, hr.2 M, (hn X (by le_chain)).2 M, Val.toBool]
    rw [e, ← haX]
    simp only [Holds]
    cases (X.den M c.occupied.id).toBool <;> simp
  have has1 := has _ (Le.refl _)
  have vo := B.allT_made (st := st1) (as := as) fun a ha => by
    obtain ⟨_, _, h⟩ := forall2_mem_right has1 a ha; exact h.1
  refine vo.mono fun X h hX hh => ⟨hh.1, fun M => ?_⟩
  rw [(hh.2 M), instBroken_nil]
  exact forall2_all_iff (fun c a hr => hr.2 M) (has X (vo.le.trans hX))

theorem boundT_made {side held cond : Tm .bool} {st : TermTable} (hs : side.Valid st) (hh : held.Valid st)
    (hc : cond.Valid st) :
    Made st (boundT side held cond st) fun X b => b.Valid X ∧
      ∀ M, (X.Holds M b ↔ ¬ X.Holds M side ∨ (X.Holds M held ∧ ¬ X.Holds M cond)) := by
  unfold boundT
  refine Made.bind' (B.not_made hs) fun ns st1 h1 hns => ?_
  refine Made.bind' (B.not_made (hc.le h1)) fun nc st2 h2 hnc => ?_
  refine Made.bind' (B.andT_holds (hh.le (h1.trans h2)) (hnc _ (Le.refl _)).1) fun a st3 h3 ha => ?_
  have vo := B.or_made ((hns _ (Le.refl _)).1.le (h2.trans h3)) (ha _ (Le.refl _)).1
  have h4 := vo.le
  refine vo.mono fun X b hX hb => ⟨hb.1, fun M => ?_⟩
  have e1 : X.Holds M ns ↔ ¬ X.Holds M side := by simp [Holds, (hns X (by le_chain)).2 M, Val.toBool]
  have e2 : X.Holds M nc ↔ ¬ X.Holds M cond := by simp [Holds, (hnc X (by le_chain)).2 M, Val.toBool]
  have e3 : X.Holds M b ↔ X.Holds M ns ∨ X.Holds M a := by simp [Holds, hb.2 M, Val.toBool]
  rw [e3, e1, (ha X (by le_chain)).2 M, e2]

theorem asking_made {cs : List (Tm .bool)} {st : TermTable} : Made st (asking cs st) fun _ as => ∀ c ∈ as, c ∈ cs :=
  ⟨Le.refl _, fun _ _ _ hc => (List.mem_filter.1 hc).1⟩

theorem brokenT_made {sel : String} {rules : List (String × Tm .bool)} {st : TermTable}
    (hv : ∀ p ∈ rules, p.2.Valid st) :
    Made st (brokenT sel rules st) fun X b => b.Valid X ∧
      ∀ M, (X.Holds M b ↔ ∃ p ∈ rules, p.1 = sel ∧ ¬ X.Holds M p.2) := by
  unfold brokenT
  refine Made.bind' (Made.mapM (R := fun (p : String × Tm .bool) X n => n.Valid X ∧
      ∀ M, X.den M n.id = .bool !(X.den M p.2.id).toBool) (rules.filter fun r => r.1 = sel)
    fun p hp st' h' => B.not_made ((hv p (List.mem_filter.1 hp).1).le h')) fun ns st1 h1 hns => ?_
  have hn1 := hns _ (Le.refl _)
  have vo := B.anyT_made fun n hn => by obtain ⟨_, _, h⟩ := forall2_mem_right hn1 n hn; exact h.1
  refine vo.mono fun X b hX hb => ⟨hb.1, fun M => ?_⟩
  rw [holds_anyT_iff (hb.2 M), forall2_exists_iff (P := fun p => ¬ X.Holds M p.2)
    (fun p n h => by simp [Holds, h.2 M, Val.toBool]) (hns X (vo.le.trans hX))]
  simp [List.mem_filter, and_assoc]

theorem instBrokenT_made {sel : String} {checks : List InstanceChecks} {st : TermTable}
    (hv : ∀ cs ∈ checks, ∀ c ∈ cs.slots, c.occupied.Valid st ∧ ∀ q ∈ c.rules, q.2.Valid st) :
    Made st (instBrokenT sel checks st) fun X b => b.Valid X ∧ ∀ M, (X.Holds M b ↔
      ∃ cs ∈ checks, ∃ c ∈ cs.slots, X.Holds M c.occupied ∧ ∃ p ∈ c.rules, p.1 = sel ∧ ¬ X.Holds M p.2) := by
  unfold instBrokenT
  have hv' : ∀ pr ∈ checks.flatMap (fun cs => cs.slots.map fun c => (c.occupied, c.rules)),
      pr.1.Valid st ∧ ∀ q ∈ pr.2, q.2.Valid st := by
    intro pr hpr
    obtain ⟨cs, hcs, hpr⟩ := List.mem_flatMap.1 hpr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpr
    exact hv cs hcs c hc
  refine Made.bind' (Made.mapM (R := fun (pr : Tm .bool × List (String × Tm .bool)) X a => a.Valid X ∧ ∀ M,
      (X.Holds M a ↔ X.Holds M pr.1 ∧ ∃ p ∈ pr.2, p.1 = sel ∧ ¬ X.Holds M p.2)) _ fun pr hpr st' h' => ?_)
    fun as st1 h1 has => ?_
  · obtain ⟨o, rs⟩ := pr
    refine Made.bind' (brokenT_made fun q hq => ((hv' _ hpr).2 q hq).le h') fun b st2 h2 hb => ?_
    have vo := B.and_made ((hv' _ hpr).1.le (h'.trans h2)) (hb _ (Le.refl _)).1
    refine vo.mono fun X a hX ha => ⟨ha.1, fun M => ?_⟩
    have e : X.Holds M a ↔ X.Holds M o ∧ X.Holds M b := by simp [Holds, ha.2 M, Val.toBool]
    rw [e, (hb X (vo.le.trans hX)).2 M]
  have has1 := has _ (Le.refl _)
  have vo := B.anyT_made (st := st1) (as := as) fun a ha => by
    obtain ⟨_, _, h⟩ := forall2_mem_right has1 a ha; exact h.1
  refine vo.mono fun X b hX hb => ⟨hb.1, fun M => ?_⟩
  rw [holds_anyT_iff (hb.2 M), forall2_exists_iff (fun pr a h => h.2 M) (has X (vo.le.trans hX))]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨cs, hcs, c, hc, rfl⟩, h⟩; exact ⟨cs, hcs, c, hc, h⟩
  · rintro ⟨cs, hcs, c, hc, h⟩; exact ⟨_, ⟨cs, hcs, c, hc, rfl⟩, h⟩

theorem lit_false_made {st : TermTable} :
    Made st (B.lit false st) fun X b => b.Valid X ∧ ∀ M, (X.Holds M b ↔ False) :=
  (B.lit_made false).mono fun _ _ _ h => ⟨h.1, fun M => by simp [Holds, h.2 M, Val.toBool]⟩

theorem allT_rules_made {ps : List (String × Tm .bool)} {st : TermTable} (hv : ∀ p ∈ ps, p.2.Valid st) :
    Made st (B.allT (ps.map (·.2)) st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ ∀ p ∈ ps, X.Holds M p.2) :=
  (B.allT_made fun a ha => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact hv p hp).mono
    fun _ _ _ h => ⟨h.1, fun M => by
      rw [h.2 M]
      exact ⟨fun h' p hp => h' _ (List.mem_map_of_mem hp), fun h' a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact h' p hp⟩⟩

theorem AdmitOut.admittedAnd_made {a : AdmitOut} {rest : Tm .bool} {st : TermTable} (hok : a.callerOk.Valid st)
    (hrs : ∀ p ∈ a.rules, p.2.Valid st) (hr : rest.Valid st) :
    Made st (a.admittedAnd rest st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔
      X.Holds M a.callerOk ∧ (∀ p ∈ a.rules, X.Holds M p.2) ∧ X.Holds M rest) := by
  unfold AdmitOut.admittedAnd
  refine Made.bind' (allT_rules_made hrs) fun al st1 h1 hal => ?_
  refine Made.bind' (B.andT_holds (hal _ (Le.refl _)).1 (hr.le h1)) fun b st2 h2 hb => ?_
  have vo := B.andT_holds (hok.le (h1.trans h2)) (hb _ (Le.refl _)).1
  refine vo.mono fun X r hX hr' => ⟨hr'.1, fun M => ?_⟩
  rw [hr'.2 M, (hb X (vo.le.trans hX)).2 M, (hal X (h2.trans (vo.le.trans hX))).2 M]

section
variable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}

/-- What `StepOut.reached` builds means: the step got past its admission, decision and ensures, or its response's
case or its clock's advance. -/
def StepOut.Reached (X : TermTable) (M : SolverModel) {k : StepKind} : StepOut L v lf k → Prop
  | .command o => X.Holds M o.callerOk ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧ X.Holds M o.decided.ok ∧
      ∀ p ∈ o.decided.ensures, X.Holds M p.2
  | .response o => X.Holds M o.holds
  | .clock o => X.Holds M o.timely ∧ X.Holds M o.found
  | _ => True

theorem StepOut.reached_made {k : StepKind} {o : StepOut L v lf k} {st : TermTable} (ho : o.Valid st) :
    Made st (o.reached st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ o.Reached X M) := by
  cases o with
  | command o =>
    simp only [StepOut.reached]
    refine Made.bind' (allT_rules_made ho.2.2.2.2.1) fun al st1 h1 hal => ?_
    refine Made.bind' (B.andT_holds (ho.2.2.1.le h1) (hal _ (Le.refl _)).1) fun b st2 h2 hb => ?_
    have vo := AdmitOut.admittedAnd_made (a := o.toAdmitOut) (ho.1.le (h1.trans h2))
      (fun p hp => (ho.2.1 p hp).le (h1.trans h2)) (hb _ (Le.refl _)).1
    refine vo.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
    rw [hr.2 M, (hb X (vo.le.trans hX)).2 M, (hal X (h2.trans (vo.le.trans hX))).2 M]
    rfl
  | query o => exact tt_made.mono fun _ _ _ h => ⟨h.1, fun M => by simp [StepOut.Reached, Holds, h.2 M, Val.toBool]⟩
  | response o => exact Made.pure' fun X hX => ⟨ho.2.1.le hX, fun M => Iff.rfl⟩
  | event o => exact tt_made.mono fun _ _ _ h => ⟨h.1, fun M => by simp [StepOut.Reached, Holds, h.2 M, Val.toBool]⟩
  | clock o => exact (B.andT_holds ho.1 ho.2.1).mono fun _ _ _ h => ⟨h.1, h.2⟩

theorem SettleOut.faultT_made {o : SettleOut L v lf} {st : TermTable} (ho : o.Valid st) :
    Made st (o.faultT st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ X.Holds M o.terms.fault ∨ X.Holds M o.over) :=
  (B.or_made ho.2.2.1 ho.2.1).mono fun _ _ _ h => ⟨h.1, fun M => by simp [Holds, h.2 M, Val.toBool]⟩

/-- What `OwnKindOut.breaks` builds means: the own request named by the target got past its rules and decision and
broke the ensures rule, or was inadmissible. -/
def OwnKindOut.Breaks (X : TermTable) (M : SolverModel) : OwnKindOut L v lf → FaultTarget → Prop
  | .command name o, .ensures c rule => name = c ∧ (∀ p ∈ o.rules, X.Holds M p.2) ∧ X.Holds M o.decided.ok ∧
      ∃ p ∈ o.decided.ensures, p.1 = rule ∧ ¬ X.Holds M p.2
  | .command name o, .ownRequest c => name = c ∧ (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2)
  | .query name o, .ownRequest c => name = c ∧ (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2)
  | _, _ => False

theorem OwnKindOut.breaks_made {k : OwnKindOut L v lf} (g : FaultTarget) {st : TermTable} (hk : k.Valid st) :
    Made st (k.breaks g st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ k.Breaks X M g) := by
  have lf0 : ∀ {P : TermTable → SolverModel → Prop}, (∀ X M, ¬ P X M) →
      Made st (B.lit false st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ P X M) :=
    fun hP => by
      refine (lit_false_made (st := st)).mono ?_
      intro X r _ h
      exact ⟨h.1, fun M => by rw [h.2 M]; exact iff_of_false id (hP X M)⟩
  have inad : ∀ {name c : String} {a : AdmitOut}, a.callerOk.Valid st → (∀ p ∈ a.rules, p.2.Valid st) →
      Made st ((if name = c then a.inadmissible else B.lit false) st) fun X r => r.Valid X ∧ ∀ M,
        (X.Holds M r ↔ name = c ∧ (¬ X.Holds M a.callerOk ∨ ¬ ∀ p ∈ a.rules, X.Holds M p.2)) := by
    intro name c a h1 h2
    split
    · rename_i he
      refine (AdmitOut.inadmissible_made h1 h2).mono ?_
      intro X r _ h
      exact ⟨h.1, fun M => by rw [(h.2 M).2]; simp [he]⟩
    · rename_i he
      exact lf0 fun _ _ h => he h.1
  cases k with
  | command name o =>
    cases g with
    | ensures c rule =>
      simp only [OwnKindOut.breaks]
      split
      · rename_i he
        refine Made.bind' (allT_rules_made hk.2.1) fun al st1 h1 hal => ?_
        refine Made.bind' (brokenT_made (sel := rule) fun p hp => (hk.2.2.2 p hp).le h1) fun br st2 h2 hbr => ?_
        refine Made.bind' (B.andT_holds (hk.2.2.1.le (h1.trans h2)) (hbr _ (Le.refl _)).1) fun b st3 h3 hb => ?_
        have vo := B.andT_holds ((hal _ (Le.refl _)).1.le (h2.trans h3)) (hb _ (Le.refl _)).1
        refine vo.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
        have l3 := vo.le.trans hX
        rw [hr.2 M, (hal X (h2.trans (h3.trans l3))).2 M, (hb X l3).2 M, (hbr X (h3.trans l3)).2 M]
        simp [OwnKindOut.Breaks, he]
      · rename_i he
        exact lf0 fun _ _ h => he h.1
    | ownRequest c => exact inad hk.1 hk.2.1
    | _ => exact lf0 fun _ _ h => by simp [OwnKindOut.Breaks] at h
  | query name o =>
    cases g with
    | ownRequest c => exact inad hk.1 hk.2
    | _ => exact lf0 fun _ _ h => by simp [OwnKindOut.Breaks] at h

/-- What `SettleOut.breaks` builds means: the cascade went over its limit, or some own step taken ran a kind that
breaks the target. -/
def SettleOut.Breaks (X : TermTable) (M : SolverModel) (o : SettleOut L v lf) : FaultTarget → Prop
  | .cascade => X.Holds M o.over
  | g => ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g

theorem SettleOut.breaks_made {o : SettleOut L v lf} (g : FaultTarget) {st : TermTable} (ho : o.Valid st) :
    Made st (o.breaks g st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ o.Breaks X M g) := by
  have gen : Made st ((do
      B.anyT (← o.steps.mapM fun (s : Tm .bool × OwnStepOut L v lf) => do
        B.andT s.1 (← B.anyT (← s.2.kinds.mapM fun (k : Tm .bool × OwnKindOut L v lf) => do
          B.andT k.1 (← k.2.breaks g))))) st)
      fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔
        ∃ s ∈ o.steps, X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g) := by
    refine Made.bind' (Made.mapM (R := fun (s : Tm .bool × OwnStepOut L v lf) X a => a.Valid X ∧ ∀ M,
        (X.Holds M a ↔ X.Holds M s.1 ∧ ∃ k ∈ s.2.kinds, X.Holds M k.1 ∧ k.2.Breaks X M g)) o.steps
      fun s hs st' h' => ?_) fun as st1 h1 has => ?_
    · have hsv := ho.1 s hs
      refine Made.bind' (Made.mapM (R := fun (k : Tm .bool × OwnKindOut L v lf) X a => a.Valid X ∧ ∀ M,
          (X.Holds M a ↔ X.Holds M k.1 ∧ k.2.Breaks X M g)) s.2.kinds fun k hk st'' h'' => ?_)
        fun bs st2 h2 hbs => ?_
      · refine Made.bind' (OwnKindOut.breaks_made g ((hsv.2.1 k hk).2.le (h'.trans h''))) fun b st3 h3 hb => ?_
        have vo := B.andT_holds ((hsv.2.1 k hk).1.le (h'.trans (h''.trans h3))) (hb _ (Le.refl _)).1
        refine vo.mono fun X a hX ha => ⟨ha.1, fun M => ?_⟩
        rw [ha.2 M, (hb X (vo.le.trans hX)).2 M]
      have hbs2 := hbs _ (Le.refl _)
      refine Made.bind' (B.anyT_made fun b hb => by obtain ⟨_, _, h⟩ := forall2_mem_right hbs2 b hb; exact h.1)
        fun y st3 h3 hy => ?_
      have vo := B.andT_holds (hsv.1.le (h'.trans (h2.trans h3))) (hy _ (Le.refl _)).1
      refine vo.mono fun X a hX ha => ⟨ha.1, fun M => ?_⟩
      have l3 := vo.le.trans hX
      rw [ha.2 M, holds_anyT_iff ((hy X l3).2 M), forall2_exists_iff (fun k b h => h.2 M) (hbs X (h3.trans l3))]
    have has1 := has _ (Le.refl _)
    have vo := B.anyT_made (st := st1) (as := as) fun a ha => by
      obtain ⟨_, _, h⟩ := forall2_mem_right has1 a ha; exact h.1
    refine vo.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
    rw [holds_anyT_iff (hr.2 M), forall2_exists_iff (fun s a h => h.2 M) (has X (vo.le.trans hX))]
  cases g with
  | cascade => exact Made.pure' fun X hX => ⟨ho.2.1.le hX, fun M => Iff.rfl⟩
  | _ => exact gen

theorem FinishOut.Valid.le {fo : FinishOut L v lf} {X X' : TermTable} (h : fo.Valid X) (hle : X.Le X') :
    fo.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.1.le hle, fun p hp => (h.2.2.2.2.1 p hp).le hle,
    fun p hp c hc => ⟨(h.2.2.2.2.2 p hp c hc).1.le hle, (h.2.2.2.2.2 p hp c hc).2.1.le hle,
      fun q hq => ((h.2.2.2.2.2 p hp c hc).2.2 q hq).le hle⟩⟩

theorem StepOut.Valid.le {k : StepKind} {o : StepOut L v lf k} {X X' : TermTable} (h : o.Valid X) (hle : X.Le X') :
    o.Valid X' := by
  cases o with
  | command o =>
    exact ⟨h.1.le hle, fun p hp => (h.2.1 p hp).le hle, h.2.2.1.le hle, h.2.2.2.1.le hle,
      fun p hp => (h.2.2.2.2.1 p hp).le hle, h.2.2.2.2.2.1.le hle, h.2.2.2.2.2.2.le hle⟩
  | query o => exact ⟨h.1.le hle, fun p hp => (h.2.1 p hp).le hle, h.2.2.le hle⟩
  | response o => exact ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩
  | event o => exact FinishOut.Valid.le h hle
  | clock o => exact ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

theorem StepOut.finish?_valid {k : StepKind} {o : StepOut L v lf k} {X : TermTable} (ho : o.Valid X)
    {fo : FinishOut L v lf} (h : o.finish? = some fo) : fo.Valid X := by
  cases o with
  | command o => cases h; exact ho.2.2.2.2.2.2
  | query o => cases h
  | response o => cases h; exact ho.2.2
  | event o => cases h; exact ho
  | clock o => cases h; exact ho.2.2

/-- What `FinishOut.broken` builds means: an invariant rule of the service, or of an occupied instance of the
machine, named `rule` fails. -/
def FinishOut.Broken (X : TermTable) (M : SolverModel) (fo : FinishOut L v lf) : Option String → String → Prop
  | none, rule => ∃ p ∈ fo.invariants, p.1 = rule ∧ ¬ X.Holds M p.2
  | some m, rule => ∃ cs ∈ machineChecks m fo.checks, ∃ c ∈ cs.slots, X.Holds M c.occupied ∧
      ∃ p ∈ c.rules, p.1 = rule ∧ ¬ X.Holds M p.2

theorem FinishOut.broken_made {fo : FinishOut L v lf} (mach : Option String) (rule : String) {st : TermTable}
    (hfo : fo.Valid st) :
    Made st (fo.broken mach rule st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ fo.Broken X M mach rule) := by
  cases mach with
  | none => exact brokenT_made hfo.2.2.2.2.1
  | some m =>
    refine instBrokenT_made fun cs hcs c hc => ?_
    obtain ⟨⟨m', cs'⟩, hp, he⟩ := List.mem_filterMap.1 hcs
    dsimp only at he
    split at he
    · cases he
      have h := hfo.2.2.2.2.2 _ hp c hc
      exact ⟨h.1, h.2.2⟩
    · cases he

theorem AdmitOut.ensuresBroken_made {a : AdmitOut} {rej : Ty} {d : DecideOut L v lf rej} (rule : String)
    {st : TermTable} (hok : a.callerOk.Valid st) (hrs : ∀ p ∈ a.rules, p.2.Valid st) (hd : d.ok.Valid st)
    (hen : ∀ p ∈ d.ensures, p.2.Valid st) :
    Made st (a.ensuresBroken d rule st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ X.Holds M a.callerOk ∧
      (∀ p ∈ a.rules, X.Holds M p.2) ∧ X.Holds M d.ok ∧ ∃ p ∈ d.ensures, p.1 = rule ∧ ¬ X.Holds M p.2) := by
  unfold AdmitOut.ensuresBroken
  refine Made.bind' (brokenT_made (sel := rule) hen) fun br st1 h1 hbr => ?_
  refine Made.bind' (B.andT_holds (hd.le h1) (hbr _ (Le.refl _)).1) fun b st2 h2 hb => ?_
  have vo := AdmitOut.admittedAnd_made (rest := b) (hok.le (h1.trans h2)) (fun p hp => (hrs p hp).le (h1.trans h2))
    (hb _ (Le.refl _)).1
  refine vo.mono fun X r hX hr => ⟨hr.1, fun M => ?_⟩
  rw [hr.2 M, (hb X (vo.le.trans hX)).2 M, (hbr X (h2.trans (vo.le.trans hX))).2 M]

/-- The top-level target the command's own ensures rule names: the command ran past its admission and decision and
broke it. -/
def StepOut.TopBreaks (X : TermTable) (M : SolverModel) {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) :
    FaultTarget → Prop
  | .ensures c rule => match o with
    | .command co => cmd = some c ∧ X.Holds M co.callerOk ∧ (∀ p ∈ co.rules, X.Holds M p.2) ∧
        X.Holds M co.decided.ok ∧ ∃ p ∈ co.decided.ensures, p.1 = rule ∧ ¬ X.Holds M p.2
    | _ => False
  | _ => False

/-- What `StepOut.breaks` builds means. -/
def StepOut.Breaks (X : TermTable) (M : SolverModel) {k : StepKind} (o : StepOut L v lf k) (cmd : Option String) :
    FaultTarget → Prop
  | .invariant mach rule => ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧
      ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧ fo.Broken X M mach rule
  | g => o.TopBreaks X M cmd g ∨ ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧ fo.settle.Breaks X M g

theorem StepOut.topBreaks_made {k : StepKind} {o : StepOut L v lf k} (cmd : Option String) (g : FaultTarget)
    {st : TermTable} (ho : o.Valid st) :
    Made st (o.topBreaks cmd g st) fun X l => (∀ x ∈ l, x.Valid X) ∧
      ∀ M, ((∃ x ∈ l, X.Holds M x) ↔ o.TopBreaks X M cmd g) := by
  have none0 : ∀ {P : TermTable → SolverModel → Prop}, (∀ X M, ¬ P X M) →
      Made st ((pure [] : B (List (Tm .bool))) st) fun X l => (∀ x ∈ l, x.Valid X) ∧
        ∀ M, ((∃ x ∈ l, X.Holds M x) ↔ P X M) :=
    fun hP => Made.pure' fun X _ => ⟨(fun _ h => nomatch h), fun M => iff_of_false (by simp) (hP X M)⟩
  cases g with
  | ensures c rule =>
    cases o with
    | command co =>
      simp only [StepOut.topBreaks]
      split
      · rename_i hc
        refine Made.bind' (AdmitOut.ensuresBroken_made (a := co.toAdmitOut) rule ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.2.1)
          fun x st1 h1 hx => Made.pure' fun X hX => ⟨fun y hy => by
            rw [List.mem_singleton] at hy; subst hy; exact (hx X hX).1, fun M => ?_⟩
        simp only [List.mem_singleton, exists_eq_left, StepOut.TopBreaks, hc, true_and]
        exact (hx X hX).2 M
      · rename_i hc
        exact none0 fun _ _ h => hc h.1
    | _ => exact none0 fun _ _ h => h
  | _ => exact none0 fun _ _ h => h

theorem StepOut.breaks_made {k : StepKind} {o : StepOut L v lf k} (cmd : Option String) (g : FaultTarget)
    {st : TermTable} (ho : o.Valid st) :
    Made st (o.breaks cmd g st) fun X r => r.Valid X ∧ ∀ M, (X.Holds M r ↔ o.Breaks X M cmd g) := by
  cases g
  case invariant mach rule =>
    simp only [StepOut.breaks]
    generalize hfo : o.finish? = fr
    cases fr with
    | some fo =>
      dsimp only
      have hfv := StepOut.finish?_valid ho hfo
      refine Made.bind' (StepOut.reached_made ho) fun r st1 h1 hr => ?_
      refine Made.bind' (SettleOut.faultT_made (hfv.1.le h1)) fun f st2 h2 hf => ?_
      refine Made.bind' (B.not_made (hf _ (Le.refl _)).1) fun nf st3 h3 hnf => ?_
      refine Made.bind' (FinishOut.broken_made mach rule (hfv.le (h1.trans (h2.trans h3)))) fun b st4 h4 hb => ?_
      refine Made.bind' (B.andT_holds ((hnf _ (Le.refl _)).1.le h4) (hb _ (Le.refl _)).1) fun a st5 h5 ha => ?_
      have vo := B.andT_holds ((hr _ (Le.refl _)).1.le (h2.trans (h3.trans (h4.trans h5)))) (ha _ (Le.refl _)).1
      refine vo.mono fun X x hX hx => ⟨hx.1, fun M => ?_⟩
      have l5 := vo.le.trans hX
      have hnfX : X.Holds M nf ↔ ¬ X.Holds M f := by
        simp [Holds, (hnf X (h4.trans (h5.trans l5))).2 M, Val.toBool]
      rw [hx.2 M, (ha X l5).2 M, hnfX, (hf X (h3.trans (h4.trans (h5.trans l5)))).2 M, (hb X (h5.trans l5)).2 M,
        (hr X (h2.trans (h3.trans (h4.trans (h5.trans l5))))).2 M]
      simp only [StepOut.Breaks, hfo, Option.some.injEq, exists_eq_left']
    | none =>
      dsimp only
      refine lit_false_made.mono fun X x _ hx => ⟨hx.1, fun M => ?_⟩
      rw [hx.2 M]
      simp [StepOut.Breaks, hfo]
  all_goals
    simp only [StepOut.breaks]
    refine Made.bind' (StepOut.topBreaks_made cmd _ ho) fun top st1 h1 htop => ?_
    generalize hfo : o.finish? = fr
    cases fr with
    | some fo =>
      dsimp only
      have hfv := (StepOut.finish?_valid ho hfo).le h1
      refine Made.bind' (StepOut.reached_made (ho.le h1)) fun r st2 h2 hr => ?_
      refine Made.bind' (SettleOut.breaks_made _ (hfv.1.le h2)) fun b st3 h3 hb => ?_
      refine Made.bind' (B.andT_holds ((hr _ (Le.refl _)).1.le h3) (hb _ (Le.refl _)).1) fun a st4 h4 ha => ?_
      show Made st4 (B.anyT (top ++ [a]) st4) _
      have hv : ∀ x ∈ top ++ [a], x.Valid st4 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact (htop _ (h2.trans (h3.trans h4))).1 x hx
        · rw [List.mem_singleton] at hx; subst hx; exact (ha _ (Le.refl _)).1
      have vo := B.anyT_made hv
      refine vo.mono fun X x hX hx => ⟨hx.1, fun M => ?_⟩
      have l4 := vo.le.trans hX
      rw [holds_anyT_iff (hx.2 M)]
      simp only [StepOut.Breaks, ← (htop X (h2.trans (h3.trans (h4.trans l4)))).2 M, List.mem_append,
        List.mem_singleton, or_and_right, exists_or, exists_eq_left, hfo, Option.some.injEq, exists_eq_left',
        (ha X l4).2 M, (hr X (h3.trans (h4.trans l4))).2 M, (hb X (h4.trans l4)).2 M]
    | none =>
      dsimp only
      show Made st1 (B.anyT (top ++ []) st1) _
      have vo := B.anyT_made (st := st1) (as := top ++ []) (fun x hx => (htop _ (Le.refl _)).1 x (by simpa using hx))
      refine vo.mono fun X x hX hx => ⟨hx.1, fun M => ?_⟩
      rw [holds_anyT_iff (hx.2 M)]
      simp only [StepOut.Breaks, ← (htop X (vo.le.trans hX)).2 M, List.append_nil, hfo, reduceCtorEq, false_and,
        exists_false, or_false]

end

end

def SymInput.command? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} : SymInput L v lf n → Option String
  | .command i .. => some (v.commands.get i).name
  | _ => none

/-- A question's assertions as nodes of one table: its context, then its own. -/
structure Asked where
  tab : TermTable
  context : List (Tm .bool)
  asserts : List (Tm .bool)
  valid : ∀ x ∈ context ++ asserts, x.Valid tab

namespace Asked

def empty : Asked := ⟨.empty, [], [], by simp⟩

end Asked

structure TypedScript where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  asked : Asked

namespace TypedScript
variable (q : TypedScript)

/-- The question's script: its assertions as nodes of its table. -/
def script : Script :=
  { datatypes := q.datatypes, vars := q.vars, shows := List.range q.tys.length, tab := q.asked.tab,
    asserts := q.asked.context ++ q.asked.asserts }

/-- The prefix the question's own assertions are asked after. -/
def contextScript : Script := { q.script with asserts := q.asked.context }

/-- The context, as trees. -/
noncomputable def context : List (Term .bool) := q.asked.context.map q.asked.tab.tree

/-- The question's own assertions, as trees. -/
noncomputable def asserts : List (Term .bool) := q.asked.asserts.map q.asked.tab.tree

/-- What the question asks, as trees. -/
noncomputable def tree : TreeScript :=
  { datatypes := q.datatypes, vars := q.vars, asserts := q.context ++ q.asserts, shows := List.range q.tys.length }

theorem asserts_lt : ∀ x ∈ q.asked.asserts, x.id < q.contextScript.tab.size :=
  fun x hx => (q.asked.valid x (List.mem_append_right _ hx)).1

/-- The question's own assertions, as goals after its context. -/
def goals : Goals q.contextScript.tab := ⟨q.asked.tab, .refl _, q.asked.asserts, q.asserts_lt⟩

/-- The question sent after its context. -/
def prefixed (header : List String) : Prefixed := (q.contextScript.sharedPrefix header).ask q.goals

/-- The context holds the trees it was built from. -/
theorem contextScript_hasTrees : q.contextScript.HasTrees { q.tree with asserts := q.context } where
  datatypes := rfl
  vars := rfl
  abstract := rfl
  shows := rfl
  lt x hx := (q.asked.valid x (List.mem_append_left _ hx)).1
  asserts := by
    simp only [contextScript, script, context, List.map_map]
    exact List.map_congr_left fun x hx =>
      TermTable.unfold_tree (q.asked.valid x (List.mem_append_left _ hx))

theorem asserts_unfold :
    q.asked.asserts.map (q.asked.tab.unfold ·.id) = q.asserts.map (⟨.bool, ·⟩) := by
  simp only [asserts, List.map_map]
  exact List.map_congr_left fun x hx => TermTable.unfold_tree (q.asked.valid x (List.mem_append_right _ hx))

end TypedScript

/-- Which of a step's questions to build: the bound's, the `j`th target's, whether the step breaks a target equal to
`g`, or whether it breaks any target. -/
inductive KindRequest where
  | bound
  | target (j : Nat)
  | breaks (g : FaultTarget)
  | breaksAny

structure Question (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (n : Nat) where
  input : SymInput L v lf n
  target : Option FaultTarget
  /-- Which of the step's questions it is (`QuestionEnv.script`), and so the prefix it is sent after. -/
  request : KindRequest
  ask : TypedScript
  goalFalse : Bool

noncomputable abbrev Question.tree {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
    (q : Question L v lf n) : TreeScript :=
  q.ask.tree

def stateTys (v : ServiceV T) : List Ty :=
  StateField.all.map (StateField.ty v) ++ v.machines.map (·.table)

def stateWidth (v : ServiceV T) : Nat := (stateTys v).length

theorem stateWidth_eq (v : ServiceV T) : stateWidth v = StateField.all.length + v.machines.length := by
  simp [stateWidth, stateTys]

structure StateContext where
  wf : Tm .bool
  below : Tm .bool
  names : Tm .bool

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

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

theorem namesStateT_total (lf : LayoutFacts v) (coded : StateCoded L lf) (S : SymState L v) : OTotal (namesStateT L S) := by
  obtain ⟨⟨her, -⟩, hms, -, -, -⟩ := stateTysOk_iff.1 coded.ok
  simp only [namesStateT]
  exact OTotal.bind (atomsT_total v.data (lf.has_state data_mem_stateTys (coded.has _ (by simp [stepTys]))) her (fun h => by simp [AtomCheck.names] at h) _)
    fun _ => OTotal.bind (atomsMachinesT_total v.machines
      (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (coded.has _ (table_mem_stepTys hm)), (hms m hm).1, fun h => by simp [AtomCheck.names] at h⟩)
      S.machines) fun _ => OTotal.lift _

theorem pendingBelowT_total {lf : LayoutFacts v} (coded : StateCoded L lf) (pending : Tm (L.sort (pendingTable T)))
    (nextId : Tm .int) (st : TermTable) : (((pendingBelowT L lf pending nextId).run st).1).toOption.isSome = true := by
  obtain ⟨x, hx⟩ := collD_of_has_table (coded.has (pendingTable T) (by simp [stepTys]))
  simp only [pendingBelowT, pendingTable] at hx ⊢
  rw [hx]
  rfl

def stateContext (lf : LayoutFacts v) (coded : StateCoded L lf) (S : SymState L v) : B StateContext := do
  pure ⟨← B.getO (S.wf L lf) (wf_total lf coded S), ← B.getE (pendingBelowT L lf S.pending S.nextId)
    (pendingBelowT_total coded _ _), ← B.getO (namesStateT L S) (namesStateT_total lf coded S)⟩

theorem B.getO_made {α : Type} {x : OptionT B α} {h : ∀ st, ((x.run st).1).isSome = true} {st : TermTable}
    {P : TermTable → α → Prop} (hx : MadeO st (x.run st) P) : Made st (B.getO x h st) P := by
  unfold B.getO
  split
  · rename_i a st' hr
    rw [hr] at hx
    exact ⟨hx.1, fun X hX => hx.2 X hX a rfl⟩
  · rename_i hr
    exact absurd (h st) (by simp [hr])

theorem B.getE_made {α : Type} {x : EncM α} {h : ∀ st, ((x.run st).1).toOption.isSome = true} {st : TermTable}
    {P : TermTable → α → Prop} (hx : MadeOk st (x.run st) P) : Made st (B.getE x h st) P := by
  unfold B.getE
  split
  · rename_i a st' hr
    rw [hr] at hx
    exact ⟨hx.1, fun X hX => hx.2 X hX a rfl⟩
  · rename_i hr
    exact absurd (h st) (by simp [hr, Except.toOption])

/-- The state's context: where the state terms decode to a state whose names stay below its counter, it holds. -/
theorem stateContext_made (chk : Checked P v) {lf : LayoutFacts v} (coded : StateCoded L lf) {S : SymState L v}
    {st : TermTable} (hS : S.Valid st) :
    Made st (stateContext lf coded S st) fun X c => c.wf.Valid X ∧ c.below.Valid X ∧ c.names.Valid X ∧
      ∀ M s, S.decode X M L lf = some s → Step.StateBelowCounter s →
        X.Holds M c.wf ∧ X.Holds M c.below ∧ X.Holds M c.names := by
  simp only [stateContext]
  refine Made.bind' (B.getO_made (SymState.wf_made hS)) fun w st1 h1 hw => ?_
  refine Made.bind' (B.getE_made (pendingBelowT_made (hS.2.2.2.2.1.le h1) (hS.2.2.2.1.le h1))) fun b st2 h2 hb => ?_
  refine Made.bind' (B.getO_made (stateBelowCounter_names (lf := lf) (hS.le (h1.trans h2)) chk.dataComparable
    chk.machinesComparable)) fun n st3 h3 hn => Made.pure' fun X hX => ?_
  refine ⟨(hw X (by le_chain)).1, (hb X (by le_chain)).1, (hn X hX).1, fun M s hs hsupp => ?_⟩
  have hR := decode_state hs
  exact ⟨SymState.wf_of_decode (hw X (by le_chain)).2 hs,
    ((hb X (by le_chain)).2 M s.pending s.nextId hR.pending hR.nextId).2 s.pending_lt, (hn X hX).2 M s hR hsupp⟩


/-- The state's checks: where they hold of terms in their sorts, the state decodes. -/
theorem stateContext_total (chk : Checked P v) {lf : LayoutFacts v} (coded : StateCoded L lf) {S : SymState L v}
    {st : TermTable} (hS : S.Valid st) :
    Made st (stateContext lf coded S st) fun X c => ∀ M, Sorted L T v.data (X.den M S.data.id) →
      PendingSorted L lf (X.den M S.pending.id) → MachinesSorted X M L v.machines S.machines →
      (∃ n, X.den M S.now.id = .int n) → (∃ n, X.den M S.fresh.id = .int n) → (∃ n, X.den M S.nextId.id = .int n) →
      X.Holds M c.wf → X.Holds M c.below → ∃ s, S.decode X M L lf = some s := by
  simp only [stateContext]
  refine Made.bind' (B.getO_made (SymState.wf_made hS)) fun w st1 h1 hw => ?_
  refine Made.bind' (B.getE_made (pendingBelowT_made (hS.2.2.2.2.1.le h1) (hS.2.2.2.1.le h1))) fun b st2 h2 hb => ?_
  refine Made.bind' (B.getO_made (stateBelowCounter_names (lf := lf) (hS.le (h1.trans h2)) chk.dataComparable
    chk.machinesComparable)) fun n st3 h3 hn => Made.pure' fun X hX => ?_
  intro M hd hp hm hnow hfr hnx hW hB
  exact Option.isSome_iff_exists.1 (((hw X (by le_chain)).2 M hd hp hm hnow hfr hnx fun ps hps k hk =>
    ((hb X (by le_chain)).2 M ps k (decode_pending lf hps) hk).1 hB).1 hW)
end

/-- A step's questions as nodes of one table: its context, its side conditions, its held invariants, its condition,
the bound question's assertion, and each target's goal. -/
structure KindTable where
  tab : TermTable
  context : List (Tm .bool)
  side : Tm .bool
  held : Tm .bool
  cond : Tm .bool
  bound : Tm .bool
  goals : List (Tm .bool)
  valid : ∀ x ∈ context ++ [side, held, cond, bound] ++ goals, x.Valid tab

namespace KindTable
variable (K : KindTable)

theorem valid_context {x : Tm .bool} (h : x ∈ K.context) : x.Valid K.tab := K.valid x (by simp [h])
theorem valid_side : K.side.Valid K.tab := K.valid _ (by simp)
theorem valid_held : K.held.Valid K.tab := K.valid _ (by simp)
theorem valid_cond : K.cond.Valid K.tab := K.valid _ (by simp)
theorem valid_bound : K.bound.Valid K.tab := K.valid _ (by simp)
theorem valid_goal {x : Tm .bool} (h : x ∈ K.goals) : x.Valid K.tab := K.valid x (by simp [h])

/-- The context with the side conditions, the held invariants and the condition: what the questions about targets
are asked after. -/
def targetsContext : List (Tm .bool) := K.context ++ [K.side, K.held, K.cond]

theorem valid_targetsContext {x : Tm .bool} (h : x ∈ K.targetsContext) : x.Valid K.tab := by
  simp only [targetsContext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | rfl | rfl | rfl
  · exact K.valid_context h
  · exact K.valid_side
  · exact K.valid_held
  · exact K.valid_cond

end KindTable

/-- What a step's questions are built from. It holds no part of the encoded step, so a question built from it where
it is sent, on a pool thread, cannot keep the service's IR alive and make every later walk of the IR count references
atomically. -/
structure QuestionEnv where
  datatypes : List Datatype
  tys : List Ty
  vars : List SmtSort
  /-- The step's questions' nodes, in a fork of the service's table. -/
  kind : KindTable
  /-- The targets the step's questions are about, in their order: each goal of `kind` is its target's. -/
  targets : List FaultTarget

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

structure StepAsk (v : ServiceV T) (lf : LayoutFacts v) (k : StepKind) extends QuestionEnv where
  t : EncodedStep L v lf k
  /-- The state the step starts from: the solver variables from 0. -/
  S : SymState L v
  valid : t.out.Valid kind.tab

/-- The targets a step's questions are about, in their order. -/
def stepTargets {lf : LayoutFacts v} {n : Nat} {inp : SymInput L v lf n} (t : EncodedStep L v lf inp.stepKind) :
    List FaultTarget :=
  dedupBy (· == ·) (t.out.targets inp.command?)

/-- The step's questions' nodes: the step encoded at the state's variables, its context, side conditions, held
invariants, condition, bound and each target's goal, built in `st`. -/
-- Irreducible, as is `goal`: a type that names a step's questions (`{p // questions .. = p}`) would otherwise make the
-- elaborator run the whole encoder while it unfolds the type.
@[irreducible] def kindNodes (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    B (SymState L v × EncodedStep L v lf inp.stepKind × List (Tm .bool) × Tm .bool × Tm .bool × Tm .bool × Tm .bool ×
      List (Tm .bool)) := do
  let S : SymState L v ← SymState.vars (L := L) 0
  let t ← encodeStep L P v senv S inp
  let ctx ← stateContext lf coded S
  let iwf ← inp.wfT senv.inputs
  let case ← t.out.case
  let shape ← shapesT L senv.tys.data v.machines senv.machines S.machines S.data
  let asked ← asking [← boundsT L S.data S.machines, ← inputT L inp]
  let (rules, ci) ← encodeInvariants L senv.tys.data t.service.invariants S.data
  let (checks, ck) ← encodeInstChecks L v.machines senv.machines S.machines S.data S.now
  let side ← B.andT t.codes (← B.andT t.sites (← B.andT t.service.invariantsFits (← B.andT ci ck)))
  let held ← B.andT (← B.allT (rules.map (·.2))) (← B.allT (← checks.toList.mapM instHoldT))
  let bound ← boundT side held t.cond
  let goals ← (stepTargets L v t).mapM (t.out.breaks inp.command?)
  pure (S, t, [ctx.wf, iwf, ctx.below, ctx.names, case, shape] ++ asked, side, held, t.cond, bound, goals)

open TermTable in
/-- What a step's question nodes built in `X` mean (`kindNodes_made`), at the state variables `S`: the step's terms
(`StepMeans`), each context node, the side conditions, the held invariants, the condition, the bound and each
target's goal. -/
structure KindMeans [Runnable v] (chk : Checked P v) (X : TermTable) (S : SymState L v)
    (inp : SymInput L v lf senv.nT) (t : EncodedStep L v lf inp.stepKind) (context : List (Tm .bool))
    (side held cond bound : Tm .bool) (goals : List (Tm .bool)) : Prop where
  vars : S.Valid X ∧ S.IsVars X 0
  valid : ∀ x ∈ context ++ [side, held, cond, bound] ++ goals, x.Valid X
  out : t.out.Valid X ∧ t.codes.Valid X ∧ t.sites.Valid X
  step : StepMeans P X S inp t
  hit : ∀ M, t.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.pending.id) = true
  service : t.service = senv.code.service
  condEq : cond = t.cond
  contextMeans : ∃ wf iwf below names case shape bc ic asked,
    context = [wf, iwf, below, names, case, shape] ++ asked ∧ (∀ c ∈ asked, c = bc ∨ c = ic) ∧
    (∀ M s, S.decode X M L lf = some s → Step.StateBelowCounter s →
      X.Holds M wf ∧ X.Holds M below ∧ X.Holds M names) ∧
    (∀ M, Sorted L T v.data (X.den M S.data.id) → PendingSorted L lf (X.den M S.pending.id) →
      MachinesSorted X M L v.machines S.machines → (∃ n, X.den M S.now.id = .int n) →
      (∃ n, X.den M S.fresh.id = .int n) → (∃ n, X.den M S.nextId.id = .int n) →
      X.Holds M wf → X.Holds M below → ∃ s, S.decode X M L lf = some s) ∧
    (∀ M x, inp.decode M L chk.callerStructureFree = some x → X.Holds M iwf) ∧
    (∀ M, Forall2 (fun t x => Sorted L T t (M.vars x)) inp.tys inp.terms → X.Holds M iwf →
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
    (∀ p ∈ checks.toSigma, ∀ c ∈ p.2.slots, c.occupied.Valid X ∧ c.key.Valid X ∧ ∀ q ∈ c.rules, q.2.Valid X) ∧
    ck.Valid X ∧
    (∀ M, X.Holds M side ↔ X.Holds M t.codes ∧ X.Holds M t.sites ∧ RuleV.fits L.count v.invariants ∧
      X.Holds M ci ∧ X.Holds M ck) ∧
    (∀ M, X.Holds M held ↔ (∀ p ∈ rules, X.Holds M p.2) ∧ ∀ cs ∈ checks.toList, instBroken X M cs = []) ∧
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
  boundMeans : ∀ M, X.Holds M bound ↔ ¬ X.Holds M side ∨ (X.Holds M held ∧ ¬ X.Holds M cond)
  goalsMean : Forall2 (fun g x => ∀ M, X.Holds M x ↔ t.out.Breaks X M inp.command? g) (stepTargets L v t) goals

theorem PerMachine.mem_toList {β : Type} {d e : Ty} :
    {ms : List (MachineV T d e)} → (xs : PerMachine (fun _ => β) ms) → ∀ b ∈ xs.toList, ∃ p ∈ xs.toSigma, p.2 = b
  | _, .nil, _, h => by simp at h
  | _, .cons (m := m) x xs, b, h => by
    rcases List.mem_cons.1 h with he | h
    · exact ⟨⟨m, x⟩, by rw [PerMachine.toSigma_cons]; exact List.mem_cons_self, he.symm⟩
    · obtain ⟨p, hp, he⟩ := PerMachine.mem_toList xs b h
      exact ⟨p, by simp [hp], he⟩

open TermTable in
theorem kindNodes_made [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT)
    {st : TermTable} (hs0 : senv.tab.Le st) :
    Made st (kindNodes L P v senv coded inp st) fun X r =>
      KindMeans L P v senv chk X r.1 inp r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2 := by
  have hok := senv.ok
  unfold kindNodes
  refine Made.bind' (SymState.vars_made 0) fun S st1 h1 hS => ?_
  have hSv := (hS _ (Le.refl _)).1
  have hstep := encodeStep_made chk senv inp (hs0.trans h1) hSv
  refine Made.bind' (P := fun X t => (t.out.Valid X ∧ t.cond.Valid X ∧ t.codes.Valid X ∧ t.sites.Valid X ∧
    StepMeans P X S inp t ∧ ∀ M, (t.out.Hit X M ↔ inp.hits senv.toStepEnv M (X.den M S.pending.id) = true)) ∧
    t.service = senv.code.service)
    ⟨hstep.1, fun X hX => ⟨hstep.2 X hX, encodeStep_service senv S inp st1⟩⟩ fun t st2 h2 ht' => ?_
  have hsvc := (ht' _ (Le.refl _)).2
  have ht : ∀ X, st2.Le X → _ := fun X hX => (ht' X hX).1
  have htv := ht _ (Le.refl _)
  refine Made.bind' (Made.and (stateContext_made chk coded (hSv.le h2)) (stateContext_total chk coded (hSv.le h2)))
    fun ctx st3 h3 hctxb => ?_
  have hctx := fun X h => (hctxb X h).1
  have hcv := hctx _ (Le.refl _)
  refine Made.bind' (Made.and (SymInput.wfT_made senv.inputs (hc := chk.callerStructureFree) inp)
    (SymInput.wfT_total senv.inputs (hc := chk.callerStructureFree) inp)) fun iwf st4 h4 hiwfb => ?_
  have hiwf := fun X h => (hiwfb X h).1
  refine Made.bind' (StepOut.case_made (htv.1.le (h3.trans h4))) fun case st5 h5 hcase => ?_
  have l15 : st1.Le st5 := h2.trans (h3.trans (h4.trans h5))
  have hS5 := hSv.le l15
  have hm0 := hok.machines
  refine Made.bind' (shapesT_made (hdT := senv.tys.data) v.machines senv.machines hm0 S.machines
    ((hs0.trans h1).trans l15) hS5.1 hS5.2.2.2.2.2) fun shape st6 h6 hshape => ?_
  have hS6 := hS5.le h6
  refine Made.bind' (boundsT_made (hS6.1) hS6.2.2.2.2.2) fun bc st7 h7 hbc => ?_
  refine Made.bind' (inputT_made (hc := chk.callerStructureFree) inp) fun ic st8 h8 hic => ?_
  refine Made.bind' asking_made fun asked st9 h9 hasked => ?_
  have l59 : st5.Le st9 := h6.trans (h7.trans (h8.trans h9))
  have hS9 := hS5.le l59
  have hrc : RulesCode.Ok senv.tab v.invariants t.service.invariants := by
    rw [hsvc]; exact hok.code.1.2.1
  refine Made.bind' (encodeInvariants_made v.invariants v.data_isStructureFree hrc
    (((hs0.trans h1).trans l15).trans l59) hS9.1) fun ri st10 h10 hri => ?_
  obtain ⟨rules, ci⟩ := ri
  dsimp only
  have hS10 := hS9.le h10
  refine Made.bind' (encodeInstChecks_made v.machines senv.machines S.machines hm0
    ((((hs0.trans h1).trans l15).trans l59).trans h10) hS10.2.2.2.2.2 hS10.1 hS10.2.1)
    fun rc st11 h11 hrc' => ?_
  obtain ⟨checks, ck⟩ := rc
  dsimp only
  have hri11 := hri _ h11
  have hck11 := hrc' _ (Le.refl _)
  have l2_11 : st2.Le st11 := h3.trans (h4.trans (h5.trans (l59.trans h10 |>.trans h11)))
  have hfits : t.service.invariantsFits.Valid st11 := by
    rw [hsvc]; exact hok.code.1.2.2.1.le ((((hs0.trans h1).trans h2).trans l2_11))
  refine Made.bind' (B.andT_holds hri11.1 hck11.2.1) fun a1 st12 h12 ha1 => ?_
  refine Made.bind' (B.andT_holds (hfits.le h12) (ha1 _ (Le.refl _)).1) fun a2 st13 h13 ha2 => ?_
  refine Made.bind' (B.andT_holds ((htv.2.2.2.1.le l2_11).le (h12.trans h13)) (ha2 _ (Le.refl _)).1)
    fun a3 st14 h14 ha3 => ?_
  refine Made.bind' (B.andT_holds ((htv.2.2.1.le l2_11).le (h12.trans (h13.trans h14))) (ha3 _ (Le.refl _)).1)
    fun side st15 h15 hside => ?_
  have l11_15 : st11.Le st15 := h12.trans (h13.trans (h14.trans h15))
  refine Made.bind' (allT_rules_made fun p hp => (hri11.2.1 p hp).le l11_15) fun hr st16 h16 hhr => ?_
  have hchk16 : ∀ cs ∈ checks.toList, ∀ c ∈ cs.slots, c.occupied.Valid st16 ∧ ∀ q ∈ c.rules, q.2.Valid st16 := by
    intro cs hcs c hc
    obtain ⟨p, hp, rfl⟩ := PerMachine.mem_toList checks cs hcs
    have h := hck11.1 p hp c hc
    exact ⟨h.1.le (l11_15.trans h16), fun q hq => (h.2.2 q hq).le (l11_15.trans h16)⟩
  refine Made.bind' (Made.mapM (R := fun cs X h => h.Valid X ∧ ∀ M, (X.Holds M h ↔ instBroken X M cs = []))
    checks.toList fun cs hcs st' hle => instHoldT_made fun c hc =>
      ⟨(hchk16 cs hcs c hc).1.le hle, fun q hq => ((hchk16 cs hcs c hc).2 q hq).le hle⟩) fun hcs st17 h17 hhcs => ?_
  have hhcs17 := hhcs _ (Le.refl _)
  have hhcsv : ∀ x ∈ hcs, x.Valid st17 :=
    (forall2_all (Q := fun x => x.Valid st17) (Q' := fun _ => True) (fun _ _ h => iff_of_true h.1 trivial)
      hhcs17).2 fun _ _ => trivial
  refine Made.bind' (B.allT_made hhcsv) fun hc2 st18 h18 hhc2 => ?_
  refine Made.bind' (B.andT_holds ((hhr _ (Le.refl _)).1.le (h17.trans h18)) (hhc2 _ (Le.refl _)).1)
    fun held st19 h19 hheld => ?_
  have l15_19 : st15.Le st19 := h16.trans (h17.trans (h18.trans h19))
  have l2_19 : st2.Le st19 := l2_11.trans (l11_15.trans l15_19)
  refine Made.bind' (boundT_made ((hside _ (Le.refl _)).1.le l15_19) (hheld _ (Le.refl _)).1
    (htv.2.1.le l2_19)) fun bound st20 h20 hbound => ?_
  have hout20 := htv.1.le (l2_19.trans h20)
  refine Made.bind' (Made.mapM (R := fun g X x => x.Valid X ∧ ∀ M, (X.Holds M x ↔ t.out.Breaks X M inp.command? g))
    (stepTargets L v t) fun g _ st' hle => StepOut.breaks_made inp.command? g (hout20.le hle))
    fun goals st21 h21 hgoals => Made.pure' fun X hX => ?_
  have e20 := h21.trans hX
  have e19 := h20.trans e20
  have e18 := h19.trans e19
  have e17 := h18.trans e18
  have e16 := h17.trans e17
  have e15 := h16.trans e16
  have e14 := h15.trans e15
  have e13 := h14.trans e14
  have e12 := h13.trans e13
  have e11 := h12.trans e12
  have e10 := h11.trans e11
  have e9 := h10.trans e10
  have e8 := h9.trans e9
  have e7 := h8.trans e8
  have e6 := h7.trans e7
  have e5 := h6.trans e6
  have e4 := h5.trans e5
  have e3 := h4.trans e4
  have e2 := h3.trans e3
  have e1 := h2.trans e2
  have hgoalsX := hgoals X hX
  have hctxX := hctx X e3
  have hriX := hri X e10
  have hckX := hrc' X e11
  have hsideX := hside X e15
  have hheldX := hheld X e19
  have hhrX := hhr X e16
  have hhc2X := hhc2 X e18
  have hhcsX := hhcs X e17
  have htX := ht X e2
  have hSX := hS X e1
  have hshX := hshape X e6
  have hbcX := hbc X e7
  have hicX := hic X e8
  have hasked9 := hasked X e9
  have hcaseX := hcase X e5
  have hiwfX := hiwf X e4
  have hboundX := hbound X e20
  have ha1X := ha1 X e12
  have ha2X := ha2 X e13
  have ha3X := ha3 X e14
  refine ⟨hSX, ?_, ⟨htX.1, htX.2.2.1, htX.2.2.2.1⟩, htX.2.2.2.2.1, htX.2.2.2.2.2, hsvc, rfl, ?_, ?_, hboundX.2, ?_⟩
  · have hc : ∀ x ∈ [ctx.wf, iwf, ctx.below, ctx.names, case, shape] ++ asked, x.Valid X := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hctxX.1
        · exact hiwfX.1
        · exact hctxX.2.1
        · exact hctxX.2.2.1
        · exact hcaseX.1
        · exact hshX.1
      · rcases List.mem_cons.1 (hasked9 x hx) with rfl | hx'
        · exact hbcX.1
        · rcases List.mem_singleton.1 hx' with rfl
          exact hicX.1
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hc x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hsideX.1
        · exact hheldX.1
        · exact htX.2.1
        · exact hboundX.1
    · exact (forall2_all (Q := fun x => x.Valid X) (Q' := fun _ => True) (fun _ _ h => iff_of_true h.1 trivial)
        hgoalsX).2 (fun _ _ => trivial) x hx
  · refine ⟨ctx.wf, iwf, ctx.below, ctx.names, case, shape, bc, ic, asked, rfl, fun c hc => ?_,
      hctxX.2.2.2, (hctxb X e3).2, hiwfX.2, (hiwfb X e4).2, hcaseX.2, hshX.2, hbcX.2, hicX.2⟩
    rcases List.mem_cons.1 (hasked9 c hc) with h | h
    · exact .inl h
    · exact .inr (List.mem_singleton.1 h)
  · have hfitsX : ∀ M, X.Holds M t.service.invariantsFits ↔ RuleV.fits L.count v.invariants := by
      rw [hsvc]; exact (hok.code.1.le ((hs0.trans h1).trans e1)).2.2.2
    refine ⟨rules, ci, checks, ck, hriX.1, hriX.2.1, hckX.1, hckX.2.1, fun M => ?_, fun M => ?_, hriX.2.2,
      hckX.2.2⟩
    · rw [hsideX.2 M, ha3X.2 M, ha2X.2 M, ha1X.2 M, hfitsX M]
    · rw [hheldX.2 M, hhrX.2 M, hhc2X.2 M]
      exact and_congr_right fun _ => forall2_all (fun _ _ h => h.2 M) hhcsX
  · exact forall2_imp (fun _ _ h => h.2) hgoalsX

/-- The step's questions, its nodes built in a fork of the service's table. -/
def stepAsk [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    StepAsk L v lf inp.stepKind :=
  match h : kindNodes L P v senv coded inp senv.tab.fork with
  | ((S, t, context, side, held, cond, bound, goals), st) =>
    ⟨⟨senv.datatypes, stateTys v ++ inp.tys, stateSorts lf coded ++ inp.sorts senv.inputs,
      ⟨st, context, side, held, cond, bound, goals, by
        have hm := (kindNodes_made L P v senv chk coded inp (st := senv.tab.fork)
          (TermTable.le_fork _)).here
        rw [h] at hm
        exact hm.valid⟩, stepTargets L v t⟩, t, S, by
      have hm := (kindNodes_made L P v senv chk coded inp (st := senv.tab.fork)
        (TermTable.le_fork _)).here
      rw [h] at hm
      exact hm.out.1⟩

end

namespace StepAsk
variable {L : Layout} {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k)

/-- The step's context, as trees. -/
noncomputable def context : List (Term .bool) := a.kind.context.map a.kind.tab.tree
noncomputable def side : Term .bool := a.kind.tab.tree a.kind.side
noncomputable def held : Term .bool := a.kind.tab.tree a.kind.held
noncomputable def cond : Term .bool := a.kind.tab.tree a.kind.cond
noncomputable def boundT : Term .bool := a.kind.tab.tree a.kind.bound

end StepAsk

namespace QuestionEnv
variable (q : QuestionEnv)

/-- The question whether the step's side conditions fail, or its invariants hold and its condition does not. -/
def bound : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars,
    ⟨q.kind.tab, q.kind.context, [q.kind.bound], fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact q.kind.valid_context hx
      · exact q.kind.valid_bound⟩⟩

/-- What `g` builds, in a fork of the step's table. -/
@[irreducible] def goal {α : Type} (g : B α) : α × TermTable := g q.kind.tab.fork

/-- What `g` builds from every table that keeps the step's holds of what `goal` gives. -/
theorem goal_made {α : Type} {g : B α} {P : TermTable → α → Prop}
    (h : ∀ st : TermTable, q.kind.tab.Le st → Made st (g st) P) :
    q.kind.tab.Le (q.goal g).2 ∧ P (q.goal g).2 (q.goal g).1 := by
  have hm := h q.kind.tab.fork (TermTable.le_fork q.kind.tab)
  unfold goal
  exact ⟨(TermTable.le_fork q.kind.tab).trans hm.le, hm.here⟩

/-- The question of a goal built in a fork of the step's table (`goal`), after the step's targets' prefix and `ctx`,
built with it. -/
def askWith (ctx : List (Tm .bool)) (r : Tm .bool × TermTable) (hle : q.kind.tab.Le r.2)
    (hv : ∀ x ∈ ctx ++ [r.1], x.Valid r.2) : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars, ⟨r.2, q.kind.targetsContext ++ ctx, [r.1], fun x hx => by
    rw [List.append_assoc] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (q.kind.valid_targetsContext hx).le hle
    · exact hv x hx⟩⟩

/-- The question of a goal built in a fork of the step's table (`goal`), after the step's targets' prefix. -/
def ask (r : Tm .bool × TermTable) (hle : q.kind.tab.Le r.2) (hv : r.1.Valid r.2) : TypedScript :=
  q.askWith [] r hle fun x hx => by simp only [List.nil_append, List.mem_singleton] at hx; exact hx ▸ hv

/-- The question of the `j`th target's goal after the step's targets' prefix. -/
def target (j : Nat) : TypedScript :=
  ⟨q.datatypes, q.tys, q.vars,
    ⟨q.kind.tab, q.kind.targetsContext, q.kind.goals[j]?.toList, fun x hx => by
      simp only [List.mem_append, Option.mem_toList] at hx
      rcases hx with hx | hx
      · exact q.kind.valid_targetsContext hx
      · exact q.kind.valid_goal (List.mem_of_getElem? hx)⟩⟩

/-- The script a step's questions about targets are asked after. -/
def _root_.Tazuna.Smt.KindTable.targetsScript (K : KindTable) (datatypes : List Datatype) (tys : List Ty)
    (vars : List SmtSort) : Script :=
  { datatypes := datatypes, vars := vars, shows := List.range tys.length, tab := K.tab, asserts := K.targetsContext }

/-- The goals of the step's targets equal to `g`. -/
def goalsOf (g : FaultTarget) : List (Tm .bool) := ((q.targets.zip q.kind.goals).filter (·.1 == g)).map (·.2)

theorem goalsOf_goals (g : FaultTarget) : ∀ x ∈ q.goalsOf g, x ∈ q.kind.goals := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact (List.of_mem_zip (List.mem_filter.1 hp).1).2

/-- The goal that one of the goals `gs` holds, built in a fork of the step's table. -/
def anyGoal (gs : List (Tm .bool)) : Tm .bool × TermTable := q.goal (B.anyT gs)

theorem anyGoal_made {gs : List (Tm .bool)} (h : ∀ x ∈ gs, x ∈ q.kind.goals) :
    q.kind.tab.Le (q.anyGoal gs).2 ∧ (q.anyGoal gs).1.Valid (q.anyGoal gs).2 ∧
      ∀ M, (q.anyGoal gs).2.den M (q.anyGoal gs).1.id =
        .bool (gs.any fun a => ((q.anyGoal gs).2.den M a.id).toBool) :=
  q.goal_made fun _ hle => B.anyT_made fun x hx => (q.kind.valid_goal (h x hx)).le hle

/-- The question whether one of the goals `gs` holds, after the step's targets' prefix. -/
def askAny {gs : List (Tm .bool)} (h : ∀ x ∈ gs, x ∈ q.kind.goals) : TypedScript :=
  q.ask (q.anyGoal gs) (q.anyGoal_made h).1 (q.anyGoal_made h).2.1

/-- The step's targets' prefix holds the context of `askAny`'s question. -/
theorem targets_hasTrees {gs : List (Tm .bool)} (h : ∀ x ∈ gs, x ∈ q.kind.goals) :
    (q.kind.targetsScript q.datatypes q.tys q.vars).HasTrees
      { (q.askAny h).tree with asserts := (q.askAny h).context } where
  datatypes := rfl
  vars := rfl
  abstract := rfl
  shows := rfl
  lt x hx := (q.kind.valid_targetsContext hx).1
  asserts := by
    have e : (q.kind.targetsContext ++ []).map (fun x : Tm .bool => (q.anyGoal gs).2.unfold x.id) = (q.askAny h).context.map (⟨.bool, ·⟩) :=
      (q.askAny h).contextScript_hasTrees.asserts
    rw [List.append_nil] at e
    show q.kind.targetsContext.map (fun x : Tm .bool => q.kind.tab.unfold x.id) = _
    exact (List.map_congr_left fun x hx =>
      (TermTable.unfold_le (q.anyGoal_made h).1 (q.kind.valid_targetsContext hx).1).symm).trans e

/-- The step's question that `r` names. -/
def script : KindRequest → TypedScript
  | .bound => q.bound
  | .target j => q.target j
  | .breaks g => q.askAny (q.goalsOf_goals g)
  | .breaksAny => q.askAny fun _ h => h

/-- The prefix the step's questions about targets share, built where one of them is sent first. -/
def targetsPrefix (header : List String) : Thunk (SharedPrefix q.kind.tab) :=
  Thunk.mk fun _ => (q.kind.targetsScript q.datatypes q.tys q.vars).sharedPrefix header

/-- The goal of `askAny`, as goals after the step's targets' prefix. -/
def anyGoals {gs : List (Tm .bool)} (h : ∀ x ∈ gs, x ∈ q.kind.goals) : Goals q.kind.tab :=
  ⟨(q.anyGoal gs).2, (q.anyGoal_made h).1, [(q.anyGoal gs).1], fun x hx => by
    rw [List.mem_singleton.1 hx]; exact (q.anyGoal_made h).2.1.1⟩

/-- The step's question that `r` names as sent: the bound's after its own context, every other after the step's
targets' prefix `targets`. -/
def sent (targets : SharedPrefix q.kind.tab) (header : List String) : KindRequest → Prefixed
  | .bound => q.bound.prefixed header
  | .target j => targets.ask (q.target j).goals
  | .breaks g => targets.ask (q.anyGoals (q.goalsOf_goals g))
  | .breaksAny => targets.ask (q.anyGoals fun _ h => h)

end QuestionEnv

/-- A question for the solver pool, as data: what to build, built where it is sent. Its only closure is the targets'
prefix's memo, which holds the step's script alone, so nothing a pool thread reaches through it is the service's IR. -/
inductive Request where
  /-- A step's question, with the prefix of its targets' questions, shared by reference by every request made with it. -/
  | kind (q : QuestionEnv) (header : List String)
      (targets : {p : Thunk (SharedPrefix q.kind.tab) // p = q.targetsPrefix header}) (r : KindRequest)
  /-- A question sent after its own context. -/
  | own (s : TypedScript) (header : List String)

namespace Request

def script : Request → TypedScript
  | .kind q _ _ r => q.script r
  | .own s _ => s

def header : Request → List String
  | .kind _ header _ _ | .own _ header => header

def prefixed : Request → Prefixed
  | .kind q header targets r => q.sent targets.1.get header r
  | .own s header => s.prefixed header

end Request

namespace StepAsk
variable {L : Layout} {w : ServiceV T} {lf : LayoutFacts w} {k : StepKind} (a : StepAsk L w lf k)

theorem bound_trees : a.bound.context = a.context ∧ a.bound.asserts = [a.boundT] := ⟨rfl, rfl⟩

theorem askWith_trees (ctx : List (Tm .bool)) (r : Tm .bool × TermTable) (hle : a.kind.tab.Le r.2)
    (hv : ∀ x ∈ ctx ++ [r.1], x.Valid r.2) :
    (a.askWith ctx r hle hv).context = a.context ++ [a.side, a.held, a.cond] ++ ctx.map r.2.tree ∧
      (a.askWith ctx r hle hv).asserts = [r.2.tree r.1] := by
  refine ⟨?_, rfl⟩
  show (a.kind.targetsContext ++ ctx).map r.2.tree = _
  rw [List.map_append, List.map_congr_left fun x hx => TermTable.tree_le hle (a.kind.valid_targetsContext hx).1]
  simp [KindTable.targetsContext, context, side, held, cond]

theorem ask_trees (r : Tm .bool × TermTable) (hle : a.kind.tab.Le r.2) (hv : r.1.Valid r.2) :
    (a.ask r hle hv).context = a.context ++ [a.side, a.held, a.cond] ∧ (a.ask r hle hv).asserts = [r.2.tree r.1] := by
  have h := a.askWith_trees [] r hle
  simp only [List.map_nil, List.append_nil] at h
  exact h _

theorem target_trees (j : Nat) :
    (a.target j).context = a.context ++ [a.side, a.held, a.cond] ∧
      (a.target j).asserts = (a.kind.goals[j]?.map a.kind.tab.tree).toList := by
  refine ⟨?_, ?_⟩
  · show a.kind.targetsContext.map a.kind.tab.tree = _
    simp [KindTable.targetsContext, context, side, held, cond]
  · show a.kind.goals[j]?.toList.map a.kind.tab.tree = _
    cases a.kind.goals[j]? <;> rfl

end StepAsk

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)

def questionsOf (inp : SymInput L v lf senv.nT) (a : StepAsk L v lf inp.stepKind) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  let fs := a.kind.tab.falses a.kind.goals
  (a.targets, ⟨inp, none, .bound, a.script .bound, false⟩ ::
    (a.targets.zip fs).mapIdx fun j (g, f) => ⟨inp, some g, .target j, a.script (.target j), f⟩)

/-- Each step question of the input `inp`, its nodes built in a fork of the service's table. -/
def questions [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    List FaultTarget × List (Question L v lf senv.nT) :=
  questionsOf L P v senv inp (stepAsk L P v senv chk coded inp)

theorem stepAsk_fields [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    (stepAsk L P v senv chk coded inp).datatypes = senv.datatypes ∧
      (stepAsk L P v senv chk coded inp).tys = stateTys v ++ inp.tys ∧
      (stepAsk L P v senv chk coded inp).vars = stateSorts lf coded ++ inp.sorts senv.inputs := by
  unfold stepAsk
  split
  exact ⟨rfl, rfl, rfl⟩

theorem stepAsk_targets [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    (stepAsk L P v senv chk coded inp).targets = stepTargets L v (stepAsk L P v senv chk coded inp).t := by
  unfold stepAsk
  split
  rfl

/-- What the step's questions' nodes mean, in the table they are built in (`KindMeans`). -/
theorem stepAsk_means [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT)
    {X : TermTable} (hX : (stepAsk L P v senv chk coded inp).kind.tab.Le X) :
    KindMeans L P v senv chk X (stepAsk L P v senv chk coded inp).S inp
      (stepAsk L P v senv chk coded inp).t
      (stepAsk L P v senv chk coded inp).kind.context (stepAsk L P v senv chk coded inp).kind.side
      (stepAsk L P v senv chk coded inp).kind.held (stepAsk L P v senv chk coded inp).kind.cond
      (stepAsk L P v senv chk coded inp).kind.bound (stepAsk L P v senv chk coded inp).kind.goals := by
  revert hX
  unfold stepAsk
  split
  rename_i h
  have hm := (kindNodes_made L P v senv chk coded inp (st := senv.tab.fork) (TermTable.le_fork _)).2
  rw [h] at hm
  exact hm X

/-- The step's questions' nodes are built in a fork of the service's table. -/
theorem stepAsk_le [Runnable v] (chk : Checked P v) (coded : StateCoded L lf) (inp : SymInput L v lf senv.nT) :
    senv.tab.Le (stepAsk L P v senv chk coded inp).kind.tab := by
  unfold stepAsk
  split
  rename_i h
  have hm := (kindNodes_made L P v senv chk coded inp (st := senv.tab.fork) (TermTable.le_fork _)).le
  rw [h] at hm
  exact (TermTable.le_fork _).trans hm

variable {L P v senv} in
theorem mem_questions [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) {q : Question L v lf senv.nT} (h : q ∈ qs) :
    q = ⟨inp, none, .bound, (stepAsk L P v senv chk coded inp).bound, false⟩ ∨
      ∃ j g f, ((stepTargets L v (stepAsk L P v senv chk coded inp).t).zip
          ((stepAsk L P v senv chk coded inp).kind.tab.falses (stepAsk L P v senv chk coded inp).kind.goals))[j]? =
          some (g, f) ∧
        q = ⟨inp, some g, .target j, (stepAsk L P v senv chk coded inp).target j, f⟩ := by
  simp only [questions, questionsOf, Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl rfl
  · obtain ⟨j, hj, he⟩ := List.mem_mapIdx.1 h
    refine .inr ⟨j, _, _, ?_, he.symm⟩
    rw [← stepAsk_targets]
    exact List.getElem?_eq_getElem hj

variable {L P v senv} in
/-- Each of a step's questions is the one its request names. -/
theorem questions_script [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask = (stepAsk L P v senv chk coded inp).script q.request := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, -, rfl⟩ <;> rfl

variable {L P v senv} in
theorem questions_ask [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) :
    ∀ q ∈ qs, q.ask.datatypes = senv.datatypes ∧ q.ask.tys = stateTys v ++ inp.tys ∧
      q.ask.vars = stateSorts lf coded ++ inp.sorts senv.inputs := by
  intro q hq'
  rcases mem_questions hq hq' with rfl | ⟨j, g, f, -, rfl⟩ <;> exact stepAsk_fields L P v senv chk coded inp

variable {L P v senv} in
theorem questions_dts [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, L.datatypes? lf.table = some q.ask.datatypes :=
  fun q hq' => (questions_ask hq q hq').1 ▸ senv.hdatatypes

variable {L P v senv} in
theorem questions_vars [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.tys.mapM L.sort? = some q.ask.vars := by
  intro q hq'
  obtain ⟨-, ht, hv⟩ := questions_ask hq q hq'
  rw [ht, hv, List.mapM_append, stateSorts_eq, SymInput.sorts_eq senv.inputs]
  rfl

variable {L P v senv} in
theorem questions_tys [Runnable v] {chk : Checked P v} {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    {gs : List FaultTarget} {qs : List (Question L v lf senv.nT)}
    (hq : questions L P v senv chk coded inp = (gs, qs)) : ∀ q ∈ qs, q.ask.tys = stateTys v ++ inp.tys :=
  fun q hq' => (questions_ask hq q hq').2.1

end

end Tazuna.Smt
