import Tazuna.Smt.Build

namespace Tazuna.Smt

namespace G

variable {t : TermTable} {s : SmtSort}

abbrev Seen {m : SmtSort} (w : Need s) (rd : Road s m) (x : TmIn t s) (u : TermTable) :=
  { r : TmIn u m // ∀ M, w.Asks M (x.den M) → r.den M = Road.val M rd (x.den M) }

def hop {n : SmtSort} (p : Part s n) (x : TmIn t s) :
    Build t fun u => { y : TmIn u n // ∀ M, y.den M = p.val M (x.den M) } :=
  match s, n, p, x with
  | _, _, .is d k, x => (node (.is d k x.id) (TermTable.fits_of (by
      simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, x.id_lt, x.sortAt_id]))).sure fun M => node_den M
  | _, _, .sel s' d k j, x => (node (.sel s' d k j x.id) (TermTable.fits_of (by
      simp [NodeF.wants, NodeF.kids, NodeF.kidSorts, x.id_lt, x.sortAt_id]))).sure fun M => node_den M

def hops : {s m : SmtSort} → (w : Need s) → (rd : Road s m) → {t : TermTable} → (x : TmIn t s) →
    Build t (Seen w rd x)
  | _, _, _, .nil, _, x => .pure ⟨x, fun _ _ => rfl⟩
  | _, _, _, .cons p rest, _, x =>
    (hop p x).bind fun _ y =>
    (hops .always rest y.1).bind fun _ r =>
    .pure ⟨r.1, fun M _ => (r.2 M Need.asks_always).trans (congrArg (Road.val M rest) (y.2 M))⟩

def place? : {s : SmtSort} → {t : TermTable} → (x : TmIn t s) →
    Option { p : (a : SmtSort) × Nat × Road a s // ∀ M, x.den M = Road.val M p.2.2 (M.params p.2.1) } :=
  fun {_ t} x =>
  have hg := TermTable.get?_node x.id_lt
  match hn : t.node x.id x.id_lt with
  | .param s' i =>
    have hs : s' = _ := (TermTable.sortAt_get (hg.trans (congrArg some hn))).symm.trans x.sortAt_id
    some ⟨⟨s', i, hs ▸ .nil⟩, fun M => by
      subst hs; exact (TermTable.den_get (hg.trans (congrArg some hn))).trans rfl⟩
  | .sel s' d k j a =>
    have hg := hg.trans (congrArg some hn)
    have ha : a < x.id := TermTable.below hg (by simp [NodeF.kids])
    have hd : t.sortAt a = .dt d := TermTable.wants_sorts hg (.refl _) (a, some (.dt d))
      (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) _ rfl
    have hs : s' = _ := (TermTable.sortAt_get hg).symm.trans x.sortAt_id
    (place? (⟨a, Nat.lt_trans ha x.id_lt, hd⟩ : TmIn t (.dt d))).map fun p =>
      ⟨⟨p.1.1, p.1.2.1, p.1.2.2.snoc (hs ▸ .sel s' d k j)⟩, fun M => by
        subst hs
        rw [Road.val_snoc, ← p.2 M, show x.den M = _ from TermTable.den_get hg]; rfl⟩
  | _ => none
termination_by _ _ x => x.id

/-- The value of the node `i` in the model whose parameters are the nodes `as`. -/
noncomputable def _root_.Tazuna.Smt.TermTable.denAt (t : TermTable) (M : SolverModel) (as : Array Nat) (i : Nat) : Val :=
  t.den (M.at (as.toList.map (t.den M))) i

theorem denAt_le {u : TermTable} (h : t.Le u) {as : Array Nat} (has : ∀ j ∈ as.toList, j < t.size) {i : Nat} (hi : i < t.size)
    (M : SolverModel) : u.denAt M as i = t.denAt M as i := by
  rw [TermTable.denAt, TermTable.den_le h _ hi, List.map_congr_left fun j hj => TermTable.den_le h M (has j hj)]; rfl

def callNode (b : TmIn t s) (as : Array Nat) (has : ∀ j ∈ as.toList, j < t.size) :
    Build t fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id } :=
  (node (.call s b.id as) (TermTable.fits_of (by
    rintro ⟨j, o⟩ hjo
    simp only [NodeF.wants, NodeF.kids, NodeF.kidSorts, List.zip_cons_cons, List.mem_cons] at hjo
    rcases hjo with h | h
    · cases h; exact ⟨b.id_lt, fun _ hs => by cases hs; exact b.sortAt_id⟩
    · have hj1 := (List.of_mem_zip h).1
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.of_mem_zip h).2
      exact ⟨has j (by simpa using hj1), fun _ hs => by cases hs⟩))).sure fun M =>
        (node_den M).trans (by simp [NodeF.map, NodeF.eval, Function.comp_def, TermTable.denAt])

def argAt? (t : TermTable) (as : Array Nat) (has : ∀ j ∈ as.toList, j < t.size) (k : Nat) (s : SmtSort) :
    Option { a : TmIn t s // a.id ∈ as.toList ∧ ∀ M, (M.at (as.toList.map (t.den M))).params k = a.den M } :=
  match ha : as[k]? with
  | none => none
  | some a =>
    have hm : a ∈ as.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? ha)
    if hs : t.sortAt a = s then
      some ⟨⟨a, has a hm, hs⟩, hm, fun M => SolverModel.at_params M (v := t.den M a) (by simp [ha])⟩
    else none

/-- The body `b` called at arguments that show nothing of how they are built. A literal reads no argument, and a body
that is a place of an argument is that place, read by `look`; any other stays a call, so its text is shared. -/
@[inline] def leave (b : TmIn t s) (as : Array Nat) (has : ∀ j ∈ as.toList, j < t.size)
    (look : {s0 m : SmtSort} → (a : TmIn t s0) → a.id ∈ as.toList → (q : Road s0 m) → Build t (Seen .always q a)) :
    Build t fun u => { r : TmIn u s // ∀ M, r.den M = t.denAt M as b.id } :=
  match hl : b.lit? with
  | some _ => .pure ⟨b, fun M => (b.den_lit hl M).trans (b.den_lit hl _).symm⟩
  | none => match place? b with
    | none => callNode b as has
    | some p => match argAt? t as has p.1.2.1 p.1.1 with
      | none => callNode b as has
      | some a =>
        (look a.1 a.2.1 p.1.2.2).bind fun _ r =>
        .pure ⟨r.1, fun M => (r.2 M Need.asks_always).trans
          (((p.2 _).trans (Road.at_val ..)).trans (congrArg (Road.val M p.1.2.2) (a.2.2 M))).symm⟩

@[inline] def remember (q : Ask) (make : Unit → Build t fun u => { r : Nat // Seg.Answers u.segs r q }) :
    Build t fun u => { r : Nat // Seg.Answers u.segs r q } :=
  match t.find? q with
  | some r => .pure r
  | none => (make ()).bind fun {u} _ r =>
    let u' := u.record q r.1 r.2
    ⟨u'.1, u'.2, r.1, (TermTable.grown u'.2).answers r.2⟩

theorem read_answers {m : SmtSort} {w : Need s} {rd : Road s m} {x : TmIn t s} {u : TermTable} (h : t.Le u)
    (r : Seen w rd x u) : Seg.Answers u.segs r.1.id (.read w rd x.id) :=
  ⟨h.lt x.id_lt, ⟨r.1.id_lt, r.1.sortAt_id⟩,
    fun M hM => by
      have e : Seg.den (Seg.getIn u.segs) M x.id = x.den M := x.den_at h M
      rw [e] at hM ⊢; exact r.2 M hM⟩

@[inline] def seenOf {m : SmtSort} {w : Need s} {rd : Road s m} {x : TmIn t s} {u : TermTable} (h : t.Le u)
    (r : { r : Nat // Seg.Answers u.segs r (.read w rd x.id) }) : Seen w rd x u :=
  ⟨⟨r.1, r.2.2.1.1, r.2.2.1.2⟩, fun M hM => by
    have e : Seg.den (Seg.getIn u.segs) M x.id = x.den M := x.den_at h M
    rw [← e] at hM ⊢; exact r.2.2.2 M hM⟩

/-- The road `rd` read off `x`, where the need `w` asks for it. A call the table holds has arguments that show nothing
(`G.call`), so a read of it goes on in its body and calls what it finds there. -/
def see {s m : SmtSort} (w : Need s) (rd : Road s m) {t : TermTable} (x : TmIn t s) : Build t (Seen w rd x) :=
  match rd with
  | .nil => .pure ⟨x, fun _ _ => rfl⟩
  | .cons (n := n) p rest =>
    match hn : x.node with
    | .ite s' c a b =>
      (remember (.read w (.cons p rest) x.id) fun _ => (show Build _ (Seen w (.cons p rest) x) from
      have hk := TmIn.ite_kids hn
      let ta : TmIn _ _ := ⟨a, hk.1.2.1⟩
      let tb : TmIn _ _ := ⟨b, hk.1.2.2⟩
      let tc : TmIn _ .bool := ⟨c, hk.1.1⟩
      have hd (M : SolverModel) : x.den M = if (tc.den M).toBool then ta.den M else tb.den M := hk.2.2 M
      let both {u : TermTable} (h : t.Le u) : Build u (Seen w (.cons p rest) x) :=
        (see w (.cons p rest) (ta.lift h)).bind fun h1 ra =>
        (see w (.cons p rest) ((tb.lift h).lift h1)).bind fun h2 rb =>
        (iteS ((tc.lift h).lift (h1.trans h2)) (ra.1.lift h2) rb.1).bind fun _ r =>
        .pure ⟨r.1, fun M hM => by
          have ea := ra.2 M; have eb := rb.2 M
          simp only [TmIn.den_lift] at ea eb
          rw [hd] at hM ⊢
          rw [r.2 M]; simp only [TmIn.den_lift]
          split at hM <;> rename_i hc
          · rw [ite_eq_left hc, ite_eq_left hc]; exact ea hM
          · rw [ite_eq_right hc, ite_eq_right hc]; exact eb hM⟩
      match hwf : w.flag? with
      | none => both (.refl _)
      | some g =>
        have off {y : TmIn _ _} {u : TermTable} {f : TmIn u .bool} {M : SolverModel}
            (hf : f.den M = Road.val M (.cons g .nil) (y.den M)) (hl : f.lit? = some (.bool false)) :
            ¬ w.Asks M (y.den M) :=
          fun h => by have e := h _ hwf; rw [show g.val M _ = _ from hf.symm, f.den_lit hl] at e; cases e
        (see .always (.cons g .nil) tb).bind fun h1 fb =>
        if hf : fb.1.lit? = some (.bool false) then
          (see w (.cons p rest) (ta.lift h1)).bind fun _ r => .pure ⟨r.1, fun M hM => by
            have e := r.2 M
            simp only [TmIn.den_lift] at e
            rw [hd] at hM ⊢
            split at hM <;> rename_i hc
            · rw [ite_eq_left hc]; exact e hM
            · exact absurd hM (off (fb.2 M Need.asks_always) hf)⟩
        else
        (see .always (.cons g .nil) (ta.lift h1)).bind fun h2 fa =>
        if hf' : fa.1.lit? = some (.bool false) then
          (see w (.cons p rest) (tb.lift (h1.trans h2))).bind fun _ r => .pure ⟨r.1, fun M hM => by
            have e := r.2 M
            simp only [TmIn.den_lift] at e
            rw [hd] at hM ⊢
            split at hM <;> rename_i hc
            · exact absurd hM (off ((fa.2 M Need.asks_always).trans (by rw [TmIn.den_lift])) hf')
            · rw [ite_eq_right hc]; exact e hM⟩
        else both (h1.trans h2)).bind fun h r => .pure ⟨r.1.id, read_answers h r⟩).bind fun h r => .pure (seenOf h r)
    | .call s' cb cas =>
      (remember (.read w (.cons p rest) x.id) fun _ => (show Build _ (Seen w (.cons p rest) x) from
      have hg := x.get?_id hn
      have hbl : cb < x.id := TermTable.below hg (by simp [NodeF.kids])
      have hal : ∀ j ∈ cas.toList, j < x.id := fun j hj =>
        TermTable.below hg (by simp [NodeF.kids, Array.mem_toList_iff.1 hj])
      let tb : TmIn _ _ := ⟨cb, Nat.lt_trans hbl x.id_lt, by
        rw [TermTable.wants_sorts hg (.refl _) (cb, some s') (by simp [NodeF.wants, NodeF.kids, NodeF.kidSorts]) _ rfl]
        exact (TermTable.sortAt_get hg).symm.trans x.sortAt_id⟩
      have hd (M : SolverModel) : x.den M = t.denAt M cas cb :=
        (TermTable.den_get hg).trans (by simp [NodeF.map, NodeF.eval, Function.comp_def, TermTable.denAt])
      (see w (.cons p rest) tb).bind fun h1 rb =>
      (leave rb.1 cas (fun j hj => h1.lt (Nat.lt_trans (hal j hj) x.id_lt)) fun a ha q =>
        have := hal a.id ha
        see .always q a).bind fun _ r =>
      .pure ⟨r.1, fun M hM => by
        rw [hd] at hM ⊢
        rw [r.2 M, TermTable.denAt, List.map_congr_left fun j hj => TermTable.den_le h1 M (Nat.lt_trans (hal j hj) x.id_lt),
          show TermTable.den _ _ rb.1.id = _ from rb.2 _ hM, Road.at_val]
        rfl⟩).bind fun h r => .pure ⟨r.1.id, read_answers h r⟩).bind fun h r => .pure (seenOf h r)
    | .ctor d' k' fs =>
      match s, n, p, x, rest, hn with
      | _, _, .is dp k, x, rest, hn =>
        have hg := x.get?_id hn
        have hd (M : SolverModel) : x.den M = .ctor d' k' (fs.toList.map (t.den M)) :=
          (TermTable.den_get hg).trans (by simp [NodeF.map, NodeF.eval])
        have hd' : d' = dp := by
          have := (TermTable.sortAt_get hg).symm.trans x.sortAt_id; simpa [NodeF.sort] using this
        ((lit (k' == k)).sure (P := fun {_} (y : TmIn _ .bool) => ∀ M, y.den M = .bool (k' == k)) (lit_den _)).bind fun _ l =>
        (hops .always rest l.1).bind fun _ r =>
        .pure ⟨r.1, fun M _ => (r.2 M Need.asks_always).trans (congrArg (Road.val M rest) (by
          rw [l.2 M, hd]; simp [Part.val, Val.is, hd']))⟩
      | _, _, .sel ps dp k j, x, rest, hn =>
        have hg := x.get?_id hn
        have hd (M : SolverModel) : x.den M = .ctor d' k' (fs.toList.map (t.den M)) :=
          (TermTable.den_get hg).trans (by simp [NodeF.map, NodeF.eval])
        have hd' : d' = dp := by
          have := (TermTable.sortAt_get hg).symm.trans x.sortAt_id; simpa [NodeF.sort] using this
        match hfs : fs[j]? with
        | some f =>
          have hlt : f < x.id := TermTable.below hg (by simpa [NodeF.kids] using Array.mem_of_getElem? hfs)
          if hok : k' = k ∧ t.sortAt f = ps then
            (see .always rest ⟨f, Nat.lt_trans hlt x.id_lt, hok.2⟩).bind fun _ r =>
            .pure ⟨r.1, fun M _ => (r.2 M Need.asks_always).trans (congrArg (Road.val M rest) (by
              obtain ⟨rfl, _⟩ := hok
              rw [hd, hd']
              simp [Part.val, hfs, TmIn.den]))⟩
          else hops w (.cons (.sel ps dp k j) rest) x
        | none => hops w (.cons (.sel ps dp k j) rest) x
    | .lit .. | .var .. | .param .. | .is .. | .sel .. | .not .. | .and .. | .or .. | .eq .. | .add ..
    | .sub .. | .mul .. | .div .. | .mod .. | .len .. | .cat .. | .lt .. | .le .. | .slt .. | .app .. =>
      hops w (.cons p rest) x
termination_by x.id
decreasing_by all_goals (first | assumption | omega | (simp only [TmIn.lift_id]; omega))

def part {n : SmtSort} (w : Need s) (p : Part s n) (x : TmIn t s) : Build t (TmIn · n) :=
  (see w (.cons p .nil) x).bind fun _ r => .pure r.1

theorem part_keeps {n : SmtSort} (w : Need s) (p : Part s n) (x : TmIn t s) :
    (part w p x).Keeps fun X y => ∀ M, w.Asks M (X.den M x.id) → X.den M y.id = p.val M (X.den M x.id) :=
  fun X hX M hA => by
    have e := (see w (.cons p .nil) x).val.2 M
    rw [TmIn.den_at x ((part w p x).le.trans hX)] at hA ⊢
    exact (TmIn.den_at _ hX M).trans (e hA)

def is (d k : Nat) (a : TmIn t (.dt d)) : Build t (TmIn · .bool) := part .always (.is d k) a

/-- Field `j` of `a`, wherever `a` is given. -/
def sel (d k j : Nat) (a : TmIn t (.dt d)) : Build t (TmIn · s) := part .always (.sel s d k j) a

/-- Field `j` of `a`, where constructor `k` built it: the read a branch that builds another constructor need not
answer. -/
def field (d k j : Nat) (a : TmIn t (.dt d)) : Build t (TmIn · s) := part (.ifBuilt d k) (.sel s d k j) a

theorem is_den {d k : Nat} (a : TmIn t (.dt d)) (M : SolverModel) : (is d k a).den M = .bool ((a.den M).is d k) := by
  have h := part_keeps .always (.is d k) a (is d k a).tab (.refl _) M Need.asks_always
  rwa [TermTable.den_le (is d k a).le M a.id_lt] at h

theorem sel_den {d k j : Nat} (a : TmIn t (.dt d)) (M : SolverModel) :
    (sel d k j a : Build t (TmIn · s)).den M = M.sel d k j (a.den M) := by
  have h := part_keeps .always (.sel s d k j) a (sel d k j a : Build t (TmIn · s)).tab (.refl _) M Need.asks_always
  rwa [TermTable.den_le (sel d k j a : Build t (TmIn · s)).le M a.id_lt] at h

theorem is_keeps {d k : Nat} (a : TmIn t (.dt d)) :
    (is d k a).Keeps fun X c => ∀ M, X.den M c.id = .bool ((X.den M a.id).is d k) :=
  fun X hX M => part_keeps .always (.is d k) a X hX M Need.asks_always

theorem sel_keeps {d k j : Nat} (a : TmIn t (.dt d)) :
    (sel d k j a : Build t (TmIn · s)).Keeps fun X c => ∀ M, X.den M c.id = M.sel d k j (X.den M a.id) :=
  fun X hX M => part_keeps .always (.sel s d k j) a X hX M Need.asks_always

theorem field_keeps {d k j : Nat} (a : TmIn t (.dt d)) :
    (field d k j a : Build t (TmIn · s)).Keeps fun X c =>
      ∀ M, (X.den M a.id).is d k → X.den M c.id = M.sel d k j (X.den M a.id) :=
  fun X hX M h => part_keeps (.ifBuilt d k) (.sel s d k j) a X hX M (by intro g hg; cases hg; exact h)

end G

/-- A value read where it is needed: `build` makes its nodes in the table there is by then, and nothing does where no
one reads it. -/
structure Read (t : TermTable) (s : SmtSort) where
  build : {u : TermTable} → t.Le u → Build u (TmIn · s)

namespace Read

variable {t t' : TermTable} {s : SmtSort}

@[inline] def of (x : TmIn t s) : Read t s := ⟨fun h => .pure (x.lift h)⟩

@[inline] def lift (x : Read t s) (h : t.Le t') : Read t' s := ⟨fun h' => x.build (h.trans h')⟩

def When (x : Read t s) (E : SolverModel → Prop) (w : SolverModel → Val) : Prop :=
  ∀ ⦃u : TermTable⦄ (h : t.Le u), (x.build h).Keeps fun X y => ∀ M, E M → X.den M y.id = w M

theorem When.lift {x : Read t s} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w) (h : t.Le t') :
    (x.lift h).When E w := fun _ h' => hx (h.trans h')

theorem when_of (x : TmIn t s) (E : SolverModel → Prop) : (Read.of x).When E x.den :=
  fun _ h _ hX M _ => x.den_at (h.trans hX) M

abbrev Gives (x : Read t s) (w : SolverModel → Val) : Prop := x.When (fun _ => True) w

theorem gives_of (x : TmIn t s) : (Read.of x).Gives x.den := when_of x _

/-- Field `j` of constructor `k` of the value, whatever constructor builds it. -/
@[inline] def sel {d : Nat} (x : Read t (.dt d)) (k j : Nat) : Read t s :=
  ⟨fun h => (x.build h).bind fun _ y => G.sel d k j y⟩

theorem When.sel {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w)
    (k j : Nat) : (x.sel k j : Read t s).When E fun M => M.sel d k j (w M) := fun _ h => by
  dsimp only [Read.sel]
  exact Build.Keeps.bind (hx h) fun _ y hy => (G.sel_keeps y).mono fun X hX hr M hE => by
    rw [hr M, hy X ((Build.le _).trans hX) M hE]

@[inline] def is {d : Nat} (x : Read t (.dt d)) (k : Nat) : Read t .bool :=
  ⟨fun h => (x.build h).bind fun _ y => G.is d k y⟩

theorem When.is {d : Nat} {x : Read t (.dt d)} {E : SolverModel → Prop} {w : SolverModel → Val} (hx : x.When E w)
    (k : Nat) : (x.is k).When E fun M => .bool ((w M).is d k) := fun _ h => by
  dsimp only [Read.is]
  exact Build.Keeps.bind (hx h) fun _ y hy => (G.is_keeps y).mono fun X hX hr M hE => by
    rw [hr M, hy X ((Build.le _).trans hX) M hE]

@[inline] def var (s : SmtSort) (n : Nat) : Read t s := ⟨fun _ => G.var s n⟩

theorem gives_var (s : SmtSort) (n : Nat) : (Read.var (t := t) s n).Gives fun M => M.vars n :=
  fun _ _ => (G.var_keeps s n).mono fun _ _ h M _ => h M

end Read

end Tazuna.Smt
