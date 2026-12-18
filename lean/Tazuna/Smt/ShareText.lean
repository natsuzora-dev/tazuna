import Tazuna.Smt.Share

/-! The printer's text is a function of the trees it prints. Two tables walked from ids that hold the same trees
give the same texts, names and functions (`TermTable.emit_rel`): the printer reads an id only through its node and
through maps keyed by ids it reached in step, and ids that hold the same tree are one id per table
(`TermTable.unfold_inj`). -/

namespace Tazuna.Smt

namespace TermTable

/-- Ids of `t₁` and `t₂` that hold the same tree. -/
def Rel (t₁ t₂ : TermTable) (i j : Nat) : Prop := i < t₁.size ∧ j < t₂.size ∧ t₁.unfold i = t₂.unfold j

/-- Lists of ids related in order. -/
def Rels (t₁ t₂ : TermTable) : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => t₁.Rel t₂ a b ∧ Rels t₁ t₂ as bs
  | _, _ => False

variable {t₁ t₂ : TermTable}

theorem Rel.right_unique {i j j' : Nat} (h : t₁.Rel t₂ i j) (h' : t₁.Rel t₂ i j') : j = j' :=
  unfold_inj h.2.1 h'.2.1 (h.2.2.symm.trans h'.2.2)

theorem Rel.left_unique {i i' j : Nat} (h : t₁.Rel t₂ i j) (h' : t₁.Rel t₂ i' j) : i = i' :=
  unfold_inj h.1 h'.1 (h.2.2.trans h'.2.2.symm)

theorem Rel.sortAt {i j : Nat} (h : t₁.Rel t₂ i j) : t₁.sortAt i = t₂.sortAt j := by
  rw [sortAt_eq, sortAt_eq, h.2.2]

theorem Rel.mono {t₁' : TermTable} (hle : t₁.Le t₁') {i j : Nat} (h : t₁.Rel t₂ i j) : t₁'.Rel t₂ i j :=
  ⟨hle.lt h.1, h.2.1, (unfold_le hle h.1).trans h.2.2⟩

theorem rels_of_map : (l₁ l₂ : List Nat) → (∀ a ∈ l₁, a < t₁.size) → (∀ b ∈ l₂, b < t₂.size) →
    l₁.map t₁.unfold = l₂.map t₂.unfold → Rels t₁ t₂ l₁ l₂
  | [], [], _, _, _ => trivial
  | a :: as, b :: bs, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨⟨h₁ a (by simp), h₂ b (by simp), h.1⟩,
      rels_of_map as bs (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) h.2⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem Rels.map_sortAt : {l₁ l₂ : List Nat} → Rels t₁ t₂ l₁ l₂ → l₁.map t₁.sortAt = l₂.map t₂.sortAt
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by simp [h.sortAt, Rels.map_sortAt hs]

theorem Rels.drop : (n : Nat) → {l₁ l₂ : List Nat} → Rels t₁ t₂ l₁ l₂ → Rels t₁ t₂ (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, h⟩ => Rels.drop n h

/-- Related ids hold nodes of one op and sort, whose children are related in order. -/
theorem Rel.node {i j : Nat} (h : t₁.Rel t₂ i j) : ∃ n₁ n₂, t₁.get? i = some n₁ ∧ t₂.get? j = some n₂ ∧
    n₁.op = n₂.op ∧ n₁.sort = n₂.sort ∧ Rels t₁ t₂ n₁.kids.toList n₂.kids.toList := by
  obtain ⟨n₁, h₁⟩ := get?_of_lt h.1
  obtain ⟨n₂, h₂⟩ := get?_of_lt h.2.1
  have e := h.2.2
  rw [unfold_get h₁, unfold_get h₂] at e
  have hs := congrArg Sigma.fst e
  rw [Op.build_fst (fits_unfold h₁), Op.build_fst (fits_unfold h₂)] at hs
  have hp := congrArg (fun x : Σ s, Term s => x.2.parts) e
  simp only [Op.parts_build (fits_unfold h₁), Op.parts_build (fits_unfold h₂), Prod.mk.injEq] at hp
  refine ⟨n₁, n₂, h₁, h₂, hp.1, hs, rels_of_map _ _ (fun a ha => ?_) (fun b hb => ?_) hp.2⟩
  · have := (t₁.wf.fits i n₁ h₁).below a (Array.mem_toList_iff.1 ha); have := h.1; omega
  · have := (t₂.wf.fits j n₂ h₂).below b (Array.mem_toList_iff.1 hb); have := h.2.1; omega

theorem foldl_rels {β γ : Type} (S : β → γ → Prop) (f : β → Nat → β) (g : γ → Nat → γ) :
    (l₁ l₂ : List Nat) → Rels t₁ t₂ l₁ l₂ → (b : β) → (c : γ) → S b c →
      (∀ x y b c, x ∈ l₁ → t₁.Rel t₂ x y → S b c → S (f b x) (g c y)) → S (l₁.foldl f b) (l₂.foldl g c)
  | [], [], _, _, _, h, _ => h
  | x :: l₁, y :: l₂, ⟨hr, hs⟩, b, c, h, hstep => by
    simp only [List.foldl_cons]
    exact foldl_rels S f g l₁ l₂ hs _ _ (hstep x y b c (by simp) hr h)
      fun x' y' b' c' hx => hstep x' y' b' c' (by simp [hx])

/-- Two maps keyed by ids that give one value at related ids, each key related to an id of the other table. -/
structure MapRel {α : Type} (t₁ t₂ : TermTable) (m₁ m₂ : Std.HashMap Nat α) : Prop where
  get : ∀ i j : Nat, t₁.Rel t₂ i j → m₁[i]? = m₂[j]?
  left : ∀ (i : Nat) (v : α), m₁[i]? = some v → ∃ j, t₁.Rel t₂ i j
  right : ∀ (j : Nat) (v : α), m₂[j]? = some v → ∃ i, t₁.Rel t₂ i j

theorem MapRel.empty {α : Type} : MapRel t₁ t₂ ({} : Std.HashMap Nat α) {} :=
  ⟨fun _ _ _ => by simp, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem MapRel.insert {α : Type} {m₁ m₂ : Std.HashMap Nat α} (h : MapRel t₁ t₂ m₁ m₂) {i j : Nat}
    (hr : t₁.Rel t₂ i j) (v : α) : MapRel t₁ t₂ (m₁.insert i v) (m₂.insert j v) where
  get i' j' hr' := by
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq]
    by_cases hi : i = i'
    · subst hi; simp [hr.right_unique hr']
    · have hj : j ≠ j' := fun hj => hi (hr.left_unique (hj ▸ hr'))
      simp only [hi, hj, ite_false]; exact h.get i' j' hr'
  left i' v' hv := by
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hv
    split at hv
    · rename_i he; subst he; exact ⟨j, hr⟩
    · exact h.left i' v' hv
  right j' v' hv := by
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hv
    split at hv
    · rename_i he; subst he; exact ⟨i, hr⟩
    · exact h.right j' v' hv

theorem MapRel.mono {α : Type} {t₁' : TermTable} {m₁ m₂ : Std.HashMap Nat α} (h : MapRel t₁ t₂ m₁ m₂)
    (hle : t₁.Le t₁') : MapRel t₁' t₂ m₁ m₂ where
  get i j hr := by
    cases h₁ : m₁[i]? with
    | some v =>
      obtain ⟨j₀, hr₀⟩ := h.left i v h₁
      rw [hr.right_unique (hr₀.mono hle), ← h.get i j₀ hr₀, h₁]
    | none =>
      cases h₂ : m₂[j]? with
      | none => rfl
      | some w =>
        obtain ⟨i₀, hr₀⟩ := h.right j w h₂
        have := (hr₀.mono hle).left_unique hr
        subst this
        rw [h.get i₀ j hr₀, h₂] at h₁; cases h₁
  left i v hv := let ⟨j, hr⟩ := h.left i v hv; ⟨j, hr.mono hle⟩
  right j v hv := let ⟨i, hr⟩ := h.right j v hv; ⟨i, hr.mono hle⟩

theorem uses_some {t : TermTable} {names : Std.HashMap Nat Nat} {i : Nat} {u : Std.HashMap Nat Nat} {n : Node}
    (h : t.get? i = some n) : t.uses names i u =
      if n.op.leafTerm.isSome || names.contains i then u else
      match u[i]? with
      | some c => u.insert i (c + 1)
      | none => (regionKids n).foldl (fun u j => t.uses names j u) (u.insert i 1) := by
  rw [uses.eq_1]
  split
  · simp_all
  · rename_i n' h'
    rw [h] at h'; cases h'
    rw [List.foldl_subtype (g := fun u j => t.uses names j u) (fun _ _ _ => rfl), List.unattach_attach]
    rfl

theorem uses_rel {names₁ names₂ : Std.HashMap Nat Nat} (hn : MapRel t₁ t₂ names₁ names₂) (i : Nat) :
    ∀ (j : Nat) (u₁ u₂ : Std.HashMap Nat Nat), t₁.Rel t₂ i j → MapRel t₁ t₂ u₁ u₂ →
      MapRel t₁ t₂ (t₁.uses names₁ i u₁) (t₂.uses names₂ j u₂) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro j u₁ u₂ hr hu
  obtain ⟨n₁, n₂, h₁, h₂, hop, -, hk⟩ := hr.node
  rw [uses_some h₁, uses_some h₂, hop]
  have hc : names₁.contains i = names₂.contains j := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, hn.get i j hr]
  rw [hc, hu.get i j hr]
  split
  · exact hu
  · split
    · exact hu.insert hr _
    · have hk' : Rels t₁ t₂ (regionKids n₁) (regionKids n₂) := by
        unfold regionKids; rw [hop]; split
        · exact hk.drop 1
        · exact hk
      exact foldl_rels (fun a b => MapRel t₁ t₂ a b) _ _ _ _ hk' _ _ (hu.insert hr 1) fun x y b c hx hxy hbc =>
        ih x ((t₁.wf.fits i n₁ h₁).below x (Array.mem_toList_iff.1 (mem_regionKids hx))) y b c hxy hbc

/-- Two scopes that give related ids the same name and hold the same definitions. -/
structure ScopeRel (t₁ t₂ : TermTable) (sc₁ sc₂ : Scope) : Prop where
  names : MapRel t₁ t₂ sc₁.names sc₂.names
  defs : sc₁.defs = sc₂.defs

/-- Two function sets that give related bodies at the same sorts the same function and hold the same texts. -/
structure FunsRel (t₁ t₂ : TermTable) (fs₁ fs₂ : Funs) : Prop where
  get : ∀ (b₁ b₂ : Nat) (ss : List SmtSort), t₁.Rel t₂ b₁ b₂ → fs₁.index[(b₁, ss)]? = fs₂.index[(b₂, ss)]?
  left : ∀ (key : Nat × List SmtSort) (v : Nat), fs₁.index[key]? = some v → ∃ j, t₁.Rel t₂ key.1 j
  right : ∀ (key : Nat × List SmtSort) (v : Nat), fs₂.index[key]? = some v → ∃ i, t₁.Rel t₂ i key.1
  texts : fs₁.texts = fs₂.texts

theorem ScopeRel.empty : ScopeRel t₁ t₂ {} {} := ⟨by simpa using MapRel.empty, rfl⟩

theorem ScopeRel.add {sc₁ sc₂ : Scope} (h : ScopeRel t₁ t₂ sc₁ sc₂) {i j : Nat} (hr : t₁.Rel t₂ i j) (s : SmtSort)
    (e : STerm) : ScopeRel t₁ t₂ (sc₁.add i s e) (sc₂.add j s e) :=
  ⟨by simpa [h.defs] using h.names.insert hr sc₂.defs.size, by simp [h.defs]⟩

theorem ScopeRel.mono {t₁' : TermTable} {sc₁ sc₂ : Scope} (h : ScopeRel t₁ t₂ sc₁ sc₂) (hle : t₁.Le t₁') :
    ScopeRel t₁' t₂ sc₁ sc₂ := ⟨h.names.mono hle, h.defs⟩

theorem FunsRel.empty : FunsRel t₁ t₂ {} {} :=
  ⟨fun _ _ _ _ => by simp, fun _ _ h => by simp at h, fun _ _ h => by simp at h, rfl⟩

theorem FunsRel.add {fs₁ fs₂ : Funs} (h : FunsRel t₁ t₂ fs₁ fs₂) {b₁ b₂ : Nat} (hr : t₁.Rel t₂ b₁ b₂)
    (ss : List SmtSort) (f : FunText) : FunsRel t₁ t₂ (fs₁.add (b₁, ss) f) (fs₂.add (b₂, ss) f) where
  get b₁' b₂' ss' hr' := by
    simp only [Funs.add_index, Std.HashMap.getElem?_insert, beq_iff_eq, Prod.mk.injEq, h.texts]
    by_cases hb : b₁ = b₁'
    · subst hb; simp [hr.right_unique hr', h.get b₁ b₂' ss' hr']
    · have hb' : b₂ ≠ b₂' := fun e => hb (hr.left_unique (e ▸ hr'))
      simp only [hb, hb', false_and, ite_false]; exact h.get b₁' b₂' ss' hr'
  left key v hv := by
    simp only [Funs.add_index, Std.HashMap.getElem?_insert, beq_iff_eq] at hv
    split at hv
    · rename_i he; subst he; exact ⟨b₂, hr⟩
    · exact h.left key v hv
  right key v hv := by
    simp only [Funs.add_index, Std.HashMap.getElem?_insert, beq_iff_eq] at hv
    split at hv
    · rename_i he; subst he; exact ⟨b₁, hr⟩
    · exact h.right key v hv
  texts := by simp [h.texts]

theorem FunsRel.mono {t₁' : TermTable} {fs₁ fs₂ : Funs} (h : FunsRel t₁ t₂ fs₁ fs₂) (hle : t₁.Le t₁') :
    FunsRel t₁' t₂ fs₁ fs₂ where
  get b₁ b₂ ss hr := by
    cases h₁ : fs₁.index[(b₁, ss)]? with
    | some v =>
      obtain ⟨j₀, hr₀⟩ := h.left _ v h₁
      rw [hr.right_unique (hr₀.mono hle), ← h.get b₁ j₀ ss hr₀, h₁]
    | none =>
      cases h₂ : fs₂.index[(b₂, ss)]? with
      | none => rfl
      | some w =>
        obtain ⟨i₀, hr₀⟩ := h.right _ w h₂
        have := (hr₀.mono hle).left_unique hr
        subst this
        rw [h.get i₀ b₂ ss hr₀, h₂] at h₁; cases h₁
  left key v hv := let ⟨j, hr⟩ := h.left key v hv; ⟨j, hr.mono hle⟩
  right key v hv := let ⟨i, hr⟩ := h.right key v hv; ⟨i, hr.mono hle⟩
  texts := h.texts

/-- The printer's walk over a list of kids, in order. -/
def emitKids (t : TermTable) (u : Std.HashMap Nat Nat) (loc : Bool) (ks : List Nat) (sc : Scope) (fs : Funs) :
    List STerm × Scope × Funs :=
  ks.foldl (fun acc j => match acc with
    | (ts, sc, fs) => match t.emit u loc j sc fs with
      | (e, sc, fs) => (e :: ts, sc, fs)) ([], sc, fs)

/-- The printer's text of a node that is neither a leaf nor named yet, before naming it. -/
def emitRest (t : TermTable) (u : Std.HashMap Nat Nat) (loc : Bool) (n : Node) (sc : Scope) (fs : Funs) :
    STerm × Scope × Funs :=
  match n.kids.toList, n.op with
  | b :: as, .call =>
    match emitKids t u loc as sc fs with
    | (ts, sc, fs) =>
      match fs.index[(b, as.map t.sortAt)]? with
      | some k => (.call k ts.reverse, sc, fs)
      | none =>
        match t.emit (t.uses {} b {}) true b {} fs with
        | (e, lsc, fs') =>
          (.call fs'.texts.size ts.reverse, sc,
            fs'.add (b, as.map t.sortAt) ⟨as.map t.sortAt, t.sortAt b, lsc.defs.map (·.2), e⟩)
  | ks, op =>
    match emitKids t u loc ks sc fs with
    | (ts, sc, fs) => (op.sterm ts.reverse, sc, fs)

/-- The printer names a node used twice or more. -/
def nameIf (u : Std.HashMap Nat Nat) (loc : Bool) (i : Nat) (s : SmtSort) (r : STerm × Scope × Funs) :
    STerm × Scope × Funs :=
  match u[i]? with
  | some c => if 2 ≤ c then
      match r with
      | (e, sc, fs) => (refTerm loc sc.defs.size, sc.add i s e, fs)
    else r
  | none => r

theorem emit_some {t : TermTable} {u : Std.HashMap Nat Nat} {loc : Bool} {i : Nat} {sc : Scope} {fs : Funs}
    {n : Node} (h : t.get? i = some n) (hl : n.op.leafTerm = none) (hn : sc.names[i]? = none) :
    t.emit u loc i sc fs = nameIf u loc i n.sort (emitRest t u loc n sc fs) := by
  rw [emit]
  split
  · rename_i hn'; rw [h] at hn'; cases hn'
  rename_i n' h'
  rw [h] at h'; cases h'
  split
  · rename_i x hx; rw [hl] at hx; cases hx
  split
  · rename_i k hk; rw [hn] at hk; cases hk
  extract_lets _ r
  have hr : r = emitRest t u loc n sc fs := by
    simp only [r]
    unfold emitRest
    split
    · rename_i b as hk hop
      rw [hk, hop]
      simp only [emitKids]
      rw [List.foldl_subtype (g := fun acc j => match acc with
        | (ts, sc, fs) => match t.emit u loc j sc fs with
          | (e, sc, fs) => (e :: ts, sc, fs)) (fun acc x h => by rcases acc with ⟨a, b, c⟩; simp only),
        List.unattach_attach]
      generalize List.foldl _ ([], sc, fs) as = a
      obtain ⟨ts, sc1, fs1⟩ := a
      simp only
      split
      · rename_i k hk'; rw [hk']
      · rename_i hk'; rw [hk']
    · rename_i op' hne
      split
      · rename_i b as hk hop; exact (hne b as hk hop).elim
      simp only [emitKids]
      rw [List.foldl_subtype (g := fun acc j => match acc with
        | (ts, sc, fs) => match t.emit u loc j sc fs with
          | (e, sc, fs) => (e :: ts, sc, fs)) (fun acc x h => by rcases acc with ⟨a, b, c⟩; simp only),
        List.unattach_attach]
  clear_value r
  subst hr
  rfl

theorem emit_leaf {t : TermTable} {u : Std.HashMap Nat Nat} {loc : Bool} {i : Nat} {sc : Scope} {fs : Funs}
    {n : Node} {x : STerm} (h : t.get? i = some n) (hl : n.op.leafTerm = some x) :
    t.emit u loc i sc fs = (x, sc, fs) := by
  rw [emit]
  split
  · rename_i hn'; rw [h] at hn'; cases hn'
  rename_i n' h'
  rw [h] at h'; cases h'
  split
  · rename_i x' hx; rw [hl] at hx; cases hx; rfl
  · rename_i hx; rw [hl] at hx; cases hx

theorem emit_named {t : TermTable} {u : Std.HashMap Nat Nat} {loc : Bool} {i : Nat} {sc : Scope} {fs : Funs}
    {n : Node} {k : Nat} (h : t.get? i = some n) (hl : n.op.leafTerm = none) (hn : sc.names[i]? = some k) :
    t.emit u loc i sc fs = (refTerm loc k, sc, fs) := by
  rw [emit]
  split
  · rename_i hn'; rw [h] at hn'; cases hn'
  rename_i n' h'
  rw [h] at h'; cases h'
  split
  · rename_i x hx; rw [hl] at hx; cases hx
  split
  · rename_i k' hk; rw [hn] at hk; cases hk; rfl
  · rename_i hk; rw [hn] at hk; cases hk

/-- Two results of the printer with one text and related names and functions. -/
def EmitRel (t₁ t₂ : TermTable) (r₁ r₂ : STerm × Scope × Funs) : Prop :=
  r₁.1 = r₂.1 ∧ ScopeRel t₁ t₂ r₁.2.1 r₂.2.1 ∧ FunsRel t₁ t₂ r₁.2.2 r₂.2.2

/-- The kids' walks of the printer, related. -/
def KidsRel (t₁ t₂ : TermTable) (a₁ a₂ : List STerm × Scope × Funs) : Prop :=
  a₁.1 = a₂.1 ∧ ScopeRel t₁ t₂ a₁.2.1 a₂.2.1 ∧ FunsRel t₁ t₂ a₁.2.2 a₂.2.2

theorem EmitRel.name {r₁ r₂ : STerm × Scope × Funs} (h : EmitRel t₁ t₂ r₁ r₂) {u₁ u₂ : Std.HashMap Nat Nat}
    {i j : Nat} (hr : t₁.Rel t₂ i j) (hu : u₁[i]? = u₂[j]?) (loc : Bool) (s : SmtSort) :
    EmitRel t₁ t₂ (nameIf u₁ loc i s r₁) (nameIf u₂ loc j s r₂) := by
  obtain ⟨e₁, sc₁, fs₁⟩ := r₁
  obtain ⟨e₂, sc₂, fs₂⟩ := r₂
  obtain ⟨he, hs, hf⟩ := h
  simp only at he hs hf
  subst he
  unfold nameIf
  rw [hu]
  split
  · split
    · exact ⟨by simp [hs.defs], hs.add hr s e₁, hf⟩
    · exact ⟨rfl, hs, hf⟩
  · exact ⟨rfl, hs, hf⟩

theorem emit_rel (i : Nat) : ∀ (j : Nat) (u₁ u₂ : Std.HashMap Nat Nat) (loc : Bool) (sc₁ sc₂ : Scope) (fs₁ fs₂ : Funs),
    t₁.Rel t₂ i j → MapRel t₁ t₂ u₁ u₂ → ScopeRel t₁ t₂ sc₁ sc₂ → FunsRel t₁ t₂ fs₁ fs₂ →
      EmitRel t₁ t₂ (t₁.emit u₁ loc i sc₁ fs₁) (t₂.emit u₂ loc j sc₂ fs₂) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro j u₁ u₂ loc sc₁ sc₂ fs₁ fs₂ hr hu hs hf
  obtain ⟨n₁, n₂, h₁, h₂, hop, hsort, hk⟩ := hr.node
  have below : ∀ j ∈ n₁.kids.toList, j < i := fun j hj => (t₁.wf.fits i n₁ h₁).below j (Array.mem_toList_iff.1 hj)
  cases hl₁ : n₁.op.leafTerm with
  | some x =>
    rw [emit_leaf h₁ hl₁, emit_leaf h₂ (hop ▸ hl₁)]
    exact ⟨rfl, hs, hf⟩
  | none =>
  have hl₂ : n₂.op.leafTerm = none := hop ▸ hl₁
  have hnm := hs.names.get i j hr
  cases hk₁ : sc₁.names[i]? with
  | some k =>
    rw [emit_named h₁ hl₁ hk₁, emit_named h₂ hl₂ (hnm ▸ hk₁)]
    exact ⟨rfl, hs, hf⟩
  | none =>
  rw [emit_some h₁ hl₁ hk₁, emit_some h₂ hl₂ (hnm ▸ hk₁), hsort]
  refine EmitRel.name ?_ hr (hu.get i j hr) loc n₂.sort
  have kids : ∀ (ks₁ ks₂ : List Nat), (∀ j ∈ ks₁, j < i) → Rels t₁ t₂ ks₁ ks₂ →
      ∀ (sc₁ sc₂ : Scope) (fs₁ fs₂ : Funs), ScopeRel t₁ t₂ sc₁ sc₂ → FunsRel t₁ t₂ fs₁ fs₂ →
      KidsRel t₁ t₂ (emitKids t₁ u₁ loc ks₁ sc₁ fs₁) (emitKids t₂ u₂ loc ks₂ sc₂ fs₂) := by
    intro ks₁ ks₂ hks hrs sc₁ sc₂ fs₁ fs₂ hs hf
    refine foldl_rels (KidsRel t₁ t₂) _ _ ks₁ ks₂ hrs _ _ ⟨rfl, hs, hf⟩ fun x y a₁ a₂ hx hxy ha => ?_
    obtain ⟨ts₁, sc₁', fs₁'⟩ := a₁
    obtain ⟨ts₂, sc₂', fs₂'⟩ := a₂
    obtain ⟨hts, hs', hf'⟩ := ha
    simp only at hts hs' hf'
    subst hts
    have he := ih x (hks x hx) y u₁ u₂ loc sc₁' sc₂' fs₁' fs₂' hxy hu hs' hf'
    simp only
    generalize t₁.emit u₁ loc x sc₁' fs₁' = r₁ at he ⊢
    generalize t₂.emit u₂ loc y sc₂' fs₂' = r₂ at he ⊢
    obtain ⟨e₁, s₁, g₁⟩ := r₁
    obtain ⟨e₂, s₂, g₂⟩ := r₂
    obtain ⟨he, hes, hef⟩ := he
    simp only at he hes hef
    subst he
    exact ⟨rfl, hes, hef⟩
  unfold emitRest
  rw [← hop]
  generalize hK₁ : n₁.kids.toList = K₁ at hk below
  generalize hK₂ : n₂.kids.toList = K₂ at hk
  match K₁, K₂, hk with
  | [], [], _ =>
    simp only [emitKids, List.foldl_nil]
    exact ⟨rfl, hs, hf⟩
  | b₁ :: as₁, b₂ :: as₂, ⟨hb, has⟩ =>
    have hks : ∀ j ∈ as₁, j < i := fun j hj => below j (List.mem_cons_of_mem _ hj)
    have ha := kids as₁ as₂ hks has sc₁ sc₂ fs₁ fs₂ hs hf
    by_cases hc : n₁.op = .call
    · rw [hc]
      simp only
      generalize emitKids t₁ u₁ loc as₁ sc₁ fs₁ = a₁ at ha ⊢
      generalize emitKids t₂ u₂ loc as₂ sc₂ fs₂ = a₂ at ha ⊢
      obtain ⟨ts₁, sc₁', fs₁'⟩ := a₁
      obtain ⟨ts₂, sc₂', fs₂'⟩ := a₂
      obtain ⟨hts, hs', hf'⟩ := ha
      simp only at hts hs' hf'
      subst hts
      simp only
      rw [show as₁.map t₁.sortAt = as₂.map t₂.sortAt from has.map_sortAt, hf'.get b₁ b₂ _ hb]
      split
      · exact ⟨rfl, hs', hf'⟩
      · have hbi : b₁ < i := below b₁ List.mem_cons_self
        have he := ih b₁ hbi b₂ (t₁.uses {} b₁ {}) (t₂.uses {} b₂ {}) true {} {} fs₁' fs₂' hb
          (uses_rel MapRel.empty b₁ b₂ {} {} hb MapRel.empty) ScopeRel.empty hf'
        generalize t₁.emit (t₁.uses {} b₁ {}) true b₁ {} fs₁' = r₁ at he ⊢
        generalize t₂.emit (t₂.uses {} b₂ {}) true b₂ {} fs₂' = r₂ at he ⊢
        obtain ⟨e₁, l₁, g₁⟩ := r₁
        obtain ⟨e₂, l₂, g₂⟩ := r₂
        obtain ⟨he, hl, hg⟩ := he
        simp only at he hl hg
        subst he
        refine ⟨by simp [hg.texts], hs', ?_⟩
        rw [hb.sortAt, hl.defs]
        exact hg.add hb _ _
    · have tail : ∀ op : Op, EmitRel t₁ t₂
          (match emitKids t₁ u₁ loc (b₁ :: as₁) sc₁ fs₁ with | (ts, sc, fs) => (op.sterm ts.reverse, sc, fs))
          (match emitKids t₂ u₂ loc (b₂ :: as₂) sc₂ fs₂ with | (ts, sc, fs) => (op.sterm ts.reverse, sc, fs)) := by
        intro op
        have ha' := kids (b₁ :: as₁) (b₂ :: as₂) below ⟨hb, has⟩ sc₁ sc₂ fs₁ fs₂ hs hf
        generalize emitKids t₁ u₁ loc (b₁ :: as₁) sc₁ fs₁ = a₁ at ha' ⊢
        generalize emitKids t₂ u₂ loc (b₂ :: as₂) sc₂ fs₂ = a₂ at ha' ⊢
        obtain ⟨ts₁, sc₁', fs₁'⟩ := a₁
        obtain ⟨ts₂, sc₂', fs₂'⟩ := a₂
        obtain ⟨hts, hs', hf'⟩ := ha'
        simp only at hts hs' hf'
        subst hts
        exact ⟨rfl, hs', hf'⟩
      generalize n₁.op = op at hc ⊢
      cases op <;> first | exact absurd rfl hc | exact tail _

end TermTable

end Tazuna.Smt
