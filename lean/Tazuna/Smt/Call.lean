import Tazuna.Smt.Walk

namespace Tazuna.Smt

open Tazuna.Ir (Forall2)

theorem TermTable.valid_of_fits {t : TermTable} {n : Node} (h : Seg.Fits t.get? t.size n) {p : Nat × Option SmtSort}
    (hp : p ∈ n.wants) {s : SmtSort} (hs : p.2 = some s) : (⟨p.1⟩ : Tm s).Valid t := by
  refine ⟨h.below p.1 (NodeF.mem_wants hp), ?_⟩
  obtain ⟨m, hm, e⟩ := h.typed p hp s hs
  rw [TermTable.sortAt_get hm, e]

namespace G

variable {t : TermTable} {s : SmtSort}

def isBoolValued : Node → Bool
  | .lit (.bool _) | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .slt .. | .is .. => true
  | _ => false

def asBool (x : TmIn t .bool) : Build t (TmIn · .bool) :=
  if isBoolValued x.node then .pure x
  else (lit true).bind fun h1 tt => (lit false).bind fun h2 ff => ite (x.lift (by le_chain)) (tt.lift h2) ff

theorem asBool_den (x : TmIn t .bool) (M : SolverModel) : (asBool x).den M = .bool (x.den M).toBool := by
  unfold asBool
  split
  · rename_i h
    simp only [Build.pure_den, TmIn.den, TermTable.den_get (x.get?_id rfl)]
    revert h
    generalize x.node = n
    cases n with
    | lit l => cases l <;> intro h <;> first | rfl | cases h
    | _ => intro h; first | rfl | cases h
  · simp only [Build.bind_den, ite_den, TmIn.den_lift, Build.val_den, lit_den]
    cases (x.den M).toBool <;> rfl

def foldNode : (n : Node) → Seg.Fits t.get? t.size n → Build t (TmIn · n.sort)
  | .not a, h => not ⟨a, TermTable.valid_of_fits h (p := (a, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .and a b, h => (and ⟨a, TermTable.valid_of_fits h (p := (a, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
      ⟨b, TermTable.valid_of_fits h (p := (b, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩).bind
      fun _ r => asBool r
  | .or a b, h => (or ⟨a, TermTable.valid_of_fits h (p := (a, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
      ⟨b, TermTable.valid_of_fits h (p := (b, some .bool)) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩).bind
      fun _ r => asBool r
  | .is d k a, h => is d k ⟨a, TermTable.valid_of_fits h (p := (a, some (.dt d))) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .sel s d k j a, h => sel (s := s) d k j
      ⟨a, TermTable.valid_of_fits h (p := (a, some (.dt d))) (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) rfl⟩
  | .var .., h | .param .., h | .lit _, h | .ite .., h | .eq .., h | .lt .., h | .le .., h | .add .., h
  | .sub .., h | .mul .., h | .div .., h | .mod .., h | .len _, h | .cat .., h | .slt .., h | .ctor .., h
  | .app .., h | .call .., h => node _ h

theorem foldNode_den (n : Node) (h : Seg.Fits t.get? t.size n) (M : SolverModel) :
    (foldNode n h).den M = (n.map fun j M' => t.den M' j).eval M := by
  cases n
  case not a => exact not_den _ M
  case and a b => exact (Build.bind_den ..).trans ((asBool_den _ M).trans (congrArg _ (and_den _ _ M).1))
  case or a b => exact (Build.bind_den ..).trans ((asBool_den _ M).trans (congrArg _ (or_den _ _ M).1))
  case is d k a => exact is_den _ M
  case sel s d k j a => exact sel_den _ M
  all_goals exact node_den M

section
variable {u : TermTable} {as : Array Nat}

theorem answers_at (h : t.Le u) (b : TmIn t s) (has : ∀ j ∈ as.toList, j < t.size) (r : TmIn u s)
    (hr : ∀ M, r.den M = t.denAt M as b.id) : Seg.Answers u.segs r.id (.at b.id as) :=
  ⟨h.lt b.id_lt, fun j hj => h.lt (has j hj),
    ⟨r.id_lt, r.sortAt_id.trans (b.sortAt_id.symm.trans (TermTable.sortAt_le h b.id_lt).symm)⟩,
    fun M => (hr M).trans (denAt_le h has b.id_lt M).symm⟩

@[inline] def atTm (h : t.Le u) (b : TmIn t s) (has : ∀ j ∈ as.toList, j < t.size)
    (r : { r : Nat // Seg.Answers u.segs r (.at b.id as) }) : { x : TmIn u s // ∀ M, x.den M = t.denAt M as b.id } :=
  ⟨⟨r.1, r.2.2.2.1.1, r.2.2.2.1.2.trans ((TermTable.sortAt_le h b.id_lt).trans b.sortAt_id)⟩,
    fun M => (r.2.2.2.2 M).trans (denAt_le h has b.id_lt M)⟩
end

theorem setKids_at {t' : TermTable} {i : Nat} {as : Array Nat} {n : Node} (hg : t.get? i = some n) (hc : n.call? = none)
    (hp : ∀ s k, n ≠ .param s k) {ks : List Nat} (hl : ks.length = n.kids.length) {M : SolverModel}
    (h : ks.map (t'.den M) = n.kids.map (t.denAt M as)) :
    ((n.setKids ks hl).map fun j M' => t'.den M' j).eval M = t.denAt M as i := by
  rw [TermTable.denAt, TermTable.den_get hg, NodeF.eval_vals (NodeF.call?_setKids hc _ hl), NodeF.eval_vals hc,
    NodeF.eval_at hp, NodeF.map_setKids, NodeF.map_eq_setKids]
  congr 1
  exact NodeF.setKids_congr rfl (by
    have := congrArg (List.map fun v (_ : SolverModel) => v) h
    simpa [Function.comp_def, TermTable.denAt] using this) _ _

def isBuilt (t : TermTable) (j : Nat) : Bool := match t.get? j with
  | some (.ctor ..) | some (.lit _) => true
  | _ => false

mutual
def putAt (as : Array Nat) {t : TermTable} {s : SmtSort} (b : TmIn t s) (has : ∀ j ∈ as.toList, j < t.size) :
    Build t fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id } :=
  have hi : b.id < t.size := b.id_lt
  have hg := TermTable.get?_node hi
  match hn : t.node b.id hi with
  | .lit _ | .var .. => .pure ⟨b, fun M => by
      rw [TermTable.denAt, TermTable.den_get hg, hn]
      exact (TermTable.den_get hg).trans (by rw [hn]; rfl)⟩
  | .param _ k => match argAt? t as has k s with
    | some a => .pure ⟨a.1, fun M => by
        rw [TermTable.denAt, TermTable.den_get hg, hn]
        exact (a.2.2 M).symm⟩
    | none => callNode b as has
  | .ite _ c a b' =>
    (remember (.at b.id as) fun _ => (show Build t (fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id }) from
    have hk := TmIn.ite_kids (x := b) hn
    let tc : TmIn t .bool := ⟨c, hk.1.1⟩
    let ta : TmIn t s := ⟨a, hk.1.2.1⟩
    let tb : TmIn t s := ⟨b', hk.1.2.2⟩
    have hd (M : SolverModel) : t.denAt M as b.id =
      if (t.denAt M as c).toBool then t.denAt M as a else t.denAt M as b' := hk.2.2 _
    (putAt as tc has).bind fun {t1} h1 x =>
    have has1 := fun j hj => h1.lt (has j hj)
    have hx := x.2
    match hl : x.1.lit? with
    | some (.bool true) =>
      (putAt as (ta.lift h1) has1).bind fun h2 r => .pure ⟨r.1, fun M => by
        rw [hd, ← hx M, x.1.den_lit hl M]
        exact (r.2 M).trans (denAt_le h1 has hk.1.2.1.1 M)⟩
    | some (.bool false) =>
      (putAt as (tb.lift h1) has1).bind fun h2 r => .pure ⟨r.1, fun M => by
        rw [hd, ← hx M, x.1.den_lit hl M]
        exact (r.2 M).trans (denAt_le h1 has hk.1.2.2.1 M)⟩
    | _ =>
      (putAt as (ta.lift h1) has1).bind fun {t2} h2 ra =>
      have h12 := h1.trans h2
      (putAt as (tb.lift h12) fun j hj => h12.lt (has j hj)).bind fun {t3} h3 rb =>
      (iteS (x.1.lift (h2.trans h3)) (ra.1.lift h3) rb.1).bind fun h4 r => .pure ⟨r.1, fun M => by
        rw [r.2 M, hd, ← hx M]
        have ea : (ra.1.lift h3).den M = t.denAt M as a :=
          ((TmIn.den_lift ..).trans (ra.2 M)).trans (denAt_le h1 has hk.1.2.1.1 M)
        have eb : rb.1.den M = t.denAt M as b' := (rb.2 M).trans (denAt_le h12 has hk.1.2.2.1 M)
        rw [ea, eb, TmIn.den_lift]⟩).bind
      fun h r => .pure ⟨r.1.id, answers_at h b has r.1 r.2⟩).bind fun h r => .pure (atTm h b has r)
  | .call sc cb xs =>
    (remember (.at b.id as) fun _ => (show Build t (fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id }) from
    have hg' := hg.trans (congrArg some hn)
    have hbl : cb < b.id := TermTable.below hg' (by simp [NodeF.kids])
    have hbs : t.sortAt cb = s := (TermTable.wants_sorts hg' (.refl _) (cb, some sc)
      (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) _ rfl).trans ((TermTable.sortAt_get hg').symm.trans b.sortAt_id)
    have hb := Nat.lt_trans hbl hi
    (putAll as b.id hi has xs.toList (fun j hj =>
      TermTable.below hg' (by simp [NodeF.kids, Array.mem_toList_iff.1 hj]))).bind fun {t1} h1 r =>
    (callAt r.1.toArray (⟨cb, h1.lt hb, (TermTable.sortAt_le h1 hb).trans hbs⟩ : TmIn t1 s)
      (fun j hj => r.2.1 j (by simpa using hj))).bind fun h2 x => .pure ⟨x.1, fun M => by
        rw [x.2 M, TermTable.denAt, List.toList_toArray, r.2.2.2 M]
        exact (TermTable.den_le h1 _ hb).trans ((TermTable.den_get hg').trans (by
          simp only [NodeF.map, NodeF.eval, Array.toList_map, List.map_map]; rfl)).symm⟩).bind
      fun h r => .pure ⟨r.1.id, answers_at h b has r.1 r.2⟩).bind fun h r => .pure (atTm h b has r)
  | .not _ | .and .. | .or .. | .eq .. | .lt .. | .le .. | .add .. | .sub .. | .mul .. | .div .. | .mod .. | .len _
  | .cat .. | .slt .. | .ctor .. | .is .. | .sel .. | .app .. =>
    (remember (.at b.id as) fun _ => (show Build t (fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id }) from
    (putAll as b.id hi has (t.node b.id hi).kids (fun j hj => t.node_below hi hj)).bind fun {t1} h1 r =>
    have hl : r.1.length = (t.node b.id hi).kids.length := by
      have := congrArg List.length r.2.2.1; simpa using this
    have hf : Seg.Fits t1.get? t1.size ((t.node b.id hi).setKids r.1 hl) := TermTable.accepts_fits
      (TermTable.accepts_setKids (TermTable.wants_sorts hg h1) hl r.2.1
        (r.2.2.1.trans (List.map_congr_left fun j hj =>
          (TermTable.sortAt_le h1 (Nat.lt_trans (t.node_below hi hj) hi)).symm)))
    (foldNode _ hf).bindSat
      (P := fun x => ∀ M, x.den M = (((t.node b.id hi).setKids r.1 hl).map fun j M' => t1.den M' j).eval M) (foldNode_den _ hf)
      fun h2 x hx => .pure ⟨x.cast (by rw [NodeF.sort_setKids]; exact (TermTable.sortAt_get hg).symm.trans b.sortAt_id),
        fun M => (hx M).trans (setKids_at hg (by rw [hn]; rfl) (by rw [hn]; intro _ _ h; cases h) hl
          (r.2.2.2 M))⟩).bind fun h r => .pure ⟨r.1.id, answers_at h b has r.1 r.2⟩).bind fun h r =>
      .pure (atTm h b has r)
termination_by (b.id, 1, 0)
def putAll (as : Array Nat) {t : TermTable} (i : Nat) (hi : i < t.size) (has : ∀ j ∈ as.toList, j < t.size) :
    (ks : List Nat) → (∀ j ∈ ks, j < i) → Build t fun u => { rs : List Nat //
      (∀ r ∈ rs, r < u.size) ∧ rs.map u.sortAt = ks.map t.sortAt ∧
      ∀ M, rs.map (u.den M) = ks.map (t.denAt M as) }
  | [], _ => .pure ⟨[], nofun, rfl, fun _ => rfl⟩
  | j :: ks, h =>
    have hj := Nat.lt_trans (h j List.mem_cons_self) hi
    (putAt as (⟨j, hj, rfl⟩ : TmIn t (t.sortAt j)) has).bind fun {t1} h1 r =>
    (putAll as i (h1.lt hi) (fun j hj => h1.lt (has j hj)) ks (fun j hj => h j (List.mem_cons_of_mem _ hj))).bind
      fun {t2} h2 rs =>
    have hks : ∀ k ∈ ks, k < t.size := fun k hm => Nat.lt_trans (h k (List.mem_cons_of_mem _ hm)) hi
    have e1 : t2.sortAt r.1.id = t.sortAt j := (r.1.lift h2).sortAt_id
    have e2 : ks.map t1.sortAt = ks.map t.sortAt :=
      List.map_congr_left fun k hm => TermTable.sortAt_le h1 (hks k hm)
    .pure ⟨r.1.id :: rs.1,
      List.forall_mem_cons.2 ⟨(r.1.lift h2).id_lt, rs.2.1⟩,
      by rw [List.map_cons, List.map_cons, rs.2.2.1, e1, e2],
      fun M => by
        have d1 : t2.den M r.1.id = t.denAt M as j := (TmIn.den_at r.1 h2 M).trans (r.2 M)
        have d2 : ks.map (t1.denAt M as) = ks.map (t.denAt M as) :=
          List.map_congr_left fun k hm => denAt_le h1 has (hks k hm) M
        rw [List.map_cons, List.map_cons, rs.2.2.2 M, d1, d2]⟩
termination_by ks => (i, 0, ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (h j List.mem_cons_self)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
def callAt (as : Array Nat) {t : TermTable} {s : SmtSort} (b : TmIn t s) (has : ∀ j ∈ as.toList, j < t.size) :
    Build t fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id } :=
  if as.any (isBuilt t) then putAt as b has
  else leave b as has fun a _ q => see .always q a
termination_by (b.id, 2, 0)
end

/-- `body` read at `as`: its `param i` is the `i`-th argument. -/
def call (body : TmIn t s) (as : ArgsIn t) : Build t (TmIn · s) :=
  (callAt (as.val.map (·.2.id)).toArray body fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (by simpa using hj)
    exact (as.valid x hx).1).bind fun _ r => .pure r.1

theorem call_den (body : TmIn t s) (as : ArgsIn t) (M : SolverModel) :
    (call body as).den M = body.den (M.at (t.dens M as.val)) := by
  refine (Subtype.property (Build.val (callAt _ _ _)) M).trans ?_
  simp [TermTable.denAt, TermTable.dens, TmIn.den, Function.comp_def]

theorem call_keeps (body : TmIn t s) (as : ArgsIn t) :
    (call body as).Keeps fun X r => ∀ M, X.den M r.id = X.den (M.at (X.dens M as.val)) body.id := fun X hX M => by
  have hle := (call body as).le.trans hX
  rw [TmIn.den_at _ hX, Build.val_den, call_den, TermTable.dens_le hle M as.valid,
    TermTable.den_le hle _ body.id_lt]
  rfl

end G

end Tazuna.Smt
