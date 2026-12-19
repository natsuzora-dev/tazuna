import Tazuna.Smt.Printer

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

/-- Related ids hold nodes of one shape, whose children are related in order. -/
theorem Rel.node {i j : Nat} (h : t₁.Rel t₂ i j) : ∃ n₁ n₂, t₁.get? i = some n₁ ∧ t₂.get? j = some n₂ ∧
    n₁.map (fun _ => ()) = n₂.map (fun _ => ()) ∧ Rels t₁ t₂ n₁.kids n₂.kids := by
  obtain ⟨n₁, h₁⟩ := get?_of_lt h.1
  obtain ⟨n₂, h₂⟩ := get?_of_lt h.2.1
  have e := h.2.2
  rw [unfold_get h₁, unfold_get h₂] at e
  have hp := congrArg (fun x : Σ s, Term s => x.2.node) e
  simp only [NodeF.node_tree] at hp
  refine ⟨n₁, n₂, h₁, h₂, by simpa [Function.comp_def] using congrArg (NodeF.map fun _ => ()) hp,
    rels_of_map _ _ (fun a ha => ?_) (fun b hb => ?_) (by simpa using congrArg NodeF.kids hp)⟩
  · have := below h₁ ha; have := h.1; omega
  · have := below h₂ hb; have := h.2.1; omega

/-- Related ids hold nodes of one shape, whose children are related in order. -/
theorem Rel.shape {i j : Nat} (h : t₁.Rel t₂ i j) :
    (t₁.node i h.1).map (fun _ => ()) = (t₂.node j h.2.1).map (fun _ => ()) ∧
      Rels t₁ t₂ (t₁.node i h.1).kids (t₂.node j h.2.1).kids := by
  obtain ⟨n₁, n₂, h₁, h₂, hsh, hk⟩ := h.node
  rw [node_eq h₁ h.1, node_eq h₂ h.2.1]
  exact ⟨hsh, hk⟩

variable {κ₁ κ₂ : Type}

theorem shape_sort {n₁ : NodeF κ₁} {n₂ : NodeF κ₂} (hs : n₁.map (fun _ => ()) = n₂.map (fun _ => ())) :
    n₁.sort = n₂.sort := by
  simpa using congrArg NodeF.sort hs

theorem shape_leafTerm {n₁ : NodeF κ₁} {n₂ : NodeF κ₂} (hs : n₁.map (fun _ => ()) = n₂.map (fun _ => ())) :
    n₁.leafTerm = n₂.leafTerm := by
  simpa using congrArg NodeF.leafTerm hs

theorem shape_setKids {κ : Type} {n₁ : NodeF κ₁} {n₂ : NodeF κ₂} (hs : n₁.map (fun _ => ()) = n₂.map (fun _ => ()))
    (ks : List κ) (h₁ : ks.length = n₁.kids.length) (h₂ : ks.length = n₂.kids.length) :
    n₁.setKids ks h₁ = n₂.setKids ks h₂ := by
  rw [← NodeF.setKids_map (fun _ => ()) n₁ ks (by simpa using h₁),
    ← NodeF.setKids_map (fun _ => ()) n₂ ks (by simpa using h₂)]
  exact NodeF.setKids_congr hs rfl _ _

/-- Nodes of one shape are both calls, at one sort and with as many arguments, or both not. -/
theorem shape_call? {n₁ : NodeF κ₁} {n₂ : NodeF κ₂} (hs : n₁.map (fun _ => ()) = n₂.map (fun _ => ())) :
    (n₁.call?.map fun p => (p.1, p.2.2.size)) = n₂.call?.map fun p => (p.1, p.2.2.size) := by
  have := congrArg NodeF.call? hs
  simp only [NodeF.call?_map] at this
  cases h₁ : n₁.call? <;> cases h₂ : n₂.call? <;> simp_all
  rename_i a b
  have := congrArg Array.size this.2
  simpa using this

theorem regionKids_rels {n₁ : NodeF κ₁} {n₂ : NodeF κ₂} (f₁ : κ₁ → Nat) (f₂ : κ₂ → Nat)
    (hs : n₁.map (fun _ => ()) = n₂.map (fun _ => ())) (hk : Rels t₁ t₂ (n₁.kids.map f₁) (n₂.kids.map f₂)) :
    Rels t₁ t₂ ((regionKids n₁).map f₁) ((regionKids n₂).map f₂) := by
  have hc := shape_call? hs
  unfold regionKids
  split <;> split
  · rename_i _ _ _ _ hc₁ _ _ _ _ hc₂
    rw [NodeF.call?_some hc₁, NodeF.call?_some hc₂] at hk
    exact hk.2
  · rename_i _ _ _ _ hc₁ _ hc₂; rw [hc₁, hc₂] at hc; simp at hc
  · rename_i _ hc₁ _ _ _ _ hc₂; rw [hc₁, hc₂] at hc; simp at hc
  · exact hk

theorem foldl_rels {β γ : Type} (S : β → γ → Prop) (p₁ : κ₁ → Nat) (p₂ : κ₂ → Nat) (f : β → κ₁ → β)
    (g : γ → κ₂ → γ) : (l₁ : List κ₁) → (l₂ : List κ₂) → Rels t₁ t₂ (l₁.map p₁) (l₂.map p₂) → (b : β) → (c : γ) →
      S b c → (∀ x y b c, t₁.Rel t₂ (p₁ x) (p₂ y) → S b c → S (f b x) (g c y)) → S (l₁.foldl f b) (l₂.foldl g c)
  | [], [], _, _, _, h, _ => h
  | x :: l₁, y :: l₂, ⟨hr, hs⟩, b, c, h, hstep => by
    simp only [List.foldl_cons]
    exact foldl_rels S p₁ p₂ f g l₁ l₂ hs _ _ (hstep x y b c hr h) hstep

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

theorem uses_rel {names₁ names₂ : Std.HashMap Nat Nat} (hn : MapRel t₁ t₂ names₁ names₂) (i : Nat) :
    ∀ (j : Nat) (u₁ u₂ : Std.HashMap Nat Nat) (hr : t₁.Rel t₂ i j), MapRel t₁ t₂ u₁ u₂ →
      MapRel t₁ t₂ (t₁.uses names₁ i hr.1 u₁) (t₂.uses names₂ j hr.2.1 u₂) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro j u₁ u₂ hr hu
  obtain ⟨hsh, hk⟩ := hr.shape
  rw [uses.eq_1 t₁ names₁ i, uses.eq_1 t₂ names₂ j]
  rw [shape_leafTerm hsh]
  have hc : names₁.contains i = names₂.contains j := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, hn.get i j hr]
  rw [hc, hu.get i j hr]
  split
  · exact hu
  · split
    · exact hu.insert hr _
    · exact foldl_rels (fun a b => MapRel t₁ t₂ a b) Subtype.val Subtype.val _ _ _ _
        (by simpa using regionKids_rels (fun x => x) (fun x => x) hsh (by simpa using hk)) _ _ (hu.insert hr 1)
        fun x y b c hxy hbc => ih x.1 x.2 y.1 b c hxy hbc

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

theorem emit_some {t : TermTable} {u : Std.HashMap Nat Nat} {loc : Bool} {i : Nat} {hi : i < t.size} {sc : Scope}
    {fs : Funs} (hl : (t.node i hi).leafTerm = none) (hn : sc.names[i]? = none) :
    t.emit u loc i hi sc fs =
      nameIf u loc i (t.node i hi).sort (t.emitRest u loc i hi (t.node i hi) (fun _ => t.node_below hi) sc fs) := by
  rw [emit]; simp only [hl, hn]

theorem emit_leaf {t : TermTable} {u : Std.HashMap Nat Nat} {loc : Bool} {i : Nat} {hi : i < t.size} {sc : Scope}
    {fs : Funs} {x : STerm} (hl : (t.node i hi).leafTerm = some x) : t.emit u loc i hi sc fs = (x, sc, fs) := by
  rw [emit]; simp only [hl]

theorem emit_named {t : TermTable} {u : Std.HashMap Nat Nat} {loc : Bool} {i : Nat} {hi : i < t.size} {sc : Scope}
    {fs : Funs} {k : Nat} (hl : (t.node i hi).leafTerm = none) (hn : sc.names[i]? = some k) :
    t.emit u loc i hi sc fs = (refTerm loc k, sc, fs) := by
  rw [emit]; simp only [hl, hn]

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

theorem emit_rel (i : Nat) : ∀ (j : Nat) (u₁ u₂ : Std.HashMap Nat Nat) (loc : Bool) (sc₁ sc₂ : Scope) (fs₁ fs₂ : Funs)
    (hr : t₁.Rel t₂ i j), MapRel t₁ t₂ u₁ u₂ → ScopeRel t₁ t₂ sc₁ sc₂ → FunsRel t₁ t₂ fs₁ fs₂ →
      EmitRel t₁ t₂ (t₁.emit u₁ loc i hr.1 sc₁ fs₁) (t₂.emit u₂ loc j hr.2.1 sc₂ fs₂) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro j u₁ u₂ loc sc₁ sc₂ fs₁ fs₂ hr hu hs hf
  obtain ⟨hsh, hk⟩ := hr.shape
  cases hl₁ : (t₁.node i hr.1).leafTerm with
  | some x =>
    rw [emit_leaf hl₁, emit_leaf (shape_leafTerm hsh ▸ hl₁)]
    exact ⟨rfl, hs, hf⟩
  | none =>
  have hl₂ : (t₂.node j hr.2.1).leafTerm = none := shape_leafTerm hsh ▸ hl₁
  have hnm := hs.names.get i j hr
  cases hk₁ : sc₁.names[i]? with
  | some k =>
    rw [emit_named hl₁ hk₁, emit_named hl₂ (hnm ▸ hk₁)]
    exact ⟨rfl, hs, hf⟩
  | none =>
  rw [emit_some hl₁ hk₁, emit_some hl₂ (hnm ▸ hk₁), shape_sort hsh]
  refine EmitRel.name ?_ hr (hu.get i j hr) loc (t₂.node j hr.2.1).sort
  have kids : ∀ (ks₁ : List {x // x < i}) (ks₂ : List {y // y < j}), Rels t₁ t₂ (ks₁.map Subtype.val) (ks₂.map Subtype.val) →
      ∀ (sc₁ sc₂ : Scope) (fs₁ fs₂ : Funs), ScopeRel t₁ t₂ sc₁ sc₂ → FunsRel t₁ t₂ fs₁ fs₂ →
      KidsRel t₁ t₂ (t₁.emitKids u₁ loc i hr.1 ks₁ sc₁ fs₁).1 (t₂.emitKids u₂ loc j hr.2.1 ks₂ sc₂ fs₂).1 := by
    intro ks₁
    induction ks₁ with
    | nil =>
      intro ks₂ hrs sc₁ sc₂ fs₁ fs₂ hs hf
      match ks₂, hrs with
      | [], _ => rw [emitKids, emitKids]; exact ⟨rfl, hs, hf⟩
    | cons x ks₁ ihk =>
      intro ks₂ hrs sc₁ sc₂ fs₁ fs₂ hs hf
      match ks₂, hrs with
      | y :: ks₂, ⟨hxy, hrs⟩ =>
      rw [emitKids, emitKids]
      have he : EmitRel t₁ t₂ (t₁.emit u₁ loc x.1 (Nat.lt_trans x.2 hr.1) sc₁ fs₁)
          (t₂.emit u₂ loc y.1 (Nat.lt_trans y.2 hr.2.1) sc₂ fs₂) :=
        ih x.1 x.2 y.1 u₁ u₂ loc sc₁ sc₂ fs₁ fs₂ hxy hu hs hf
      generalize t₁.emit u₁ loc x.1 (Nat.lt_trans x.2 hr.1) sc₁ fs₁ = r₁ at he ⊢
      generalize t₂.emit u₂ loc y.1 (Nat.lt_trans y.2 hr.2.1) sc₂ fs₂ = r₂ at he ⊢
      obtain ⟨e₁, s₁, g₁⟩ := r₁
      obtain ⟨e₂, s₂, g₂⟩ := r₂
      obtain ⟨he, hes, hef⟩ := he
      simp only at he hes hef
      subst he
      have hk' := ihk ks₂ hrs s₁ s₂ g₁ g₂ hes hef
      dsimp only
      generalize t₁.emitKids u₁ loc i hr.1 ks₁ s₁ g₁ = a₁ at hk' ⊢
      generalize t₂.emitKids u₂ loc j hr.2.1 ks₂ s₂ g₂ = a₂ at hk' ⊢
      obtain ⟨⟨ts₁, sc₁', fs₁'⟩, _⟩ := a₁
      obtain ⟨⟨ts₂, sc₂', fs₂'⟩, _⟩ := a₂
      obtain ⟨hts, hs', hf'⟩ := hk'
      simp only at hts hs' hf'
      subst hts
      exact ⟨rfl, hs', hf'⟩
  have hc := shape_call? hsh
  cases hc₁ : (t₁.node i hr.1).call? with
  | some p₁ =>
    obtain ⟨s₁, b₁, as₁⟩ := p₁
    cases hc₂ : (t₂.node j hr.2.1).call? with
    | none => rw [hc₁, hc₂] at hc; simp at hc
    | some p₂ =>
    obtain ⟨s₂, b₂, as₂⟩ := p₂
    rw [emitRest_call hc₁, emitRest_call hc₂]
    have hb₁ : b₁ < i := t₁.node_below hr.1 (NodeF.call?_body hc₁)
    have hb₂ : b₂ < j := t₂.node_below hr.2.1 (NodeF.call?_body hc₂)
    rw [NodeF.call?_some hc₁, NodeF.call?_some hc₂] at hk
    simp only [NodeF.kids] at hk
    obtain ⟨hb, has⟩ := hk
    have ha := kids (as₁.toList.attachWith _ fun _ h => t₁.node_below hr.1 (NodeF.call?_arg hc₁ h))
      (as₂.toList.attachWith _ fun _ h => t₂.node_below hr.2.1 (NodeF.call?_arg hc₂ h))
      (by simpa using has) sc₁ sc₂ fs₁ fs₂ hs hf
    generalize t₁.emitKids u₁ loc i hr.1 (as₁.toList.attachWith _ fun _ h => t₁.node_below hr.1 (NodeF.call?_arg hc₁ h))
      sc₁ fs₁ = a₁ at ha ⊢
    generalize t₂.emitKids u₂ loc j hr.2.1
      (as₂.toList.attachWith _ fun _ h => t₂.node_below hr.2.1 (NodeF.call?_arg hc₂ h)) sc₂ fs₂ = a₂ at ha ⊢
    obtain ⟨⟨ts₁, sc₁', fs₁'⟩, _⟩ := a₁
    obtain ⟨⟨ts₂, sc₂', fs₂'⟩, _⟩ := a₂
    obtain ⟨hts, hs', hf'⟩ := ha
    simp only at hts hs' hf'
    subst hts
    simp only
    have hss : as₁.toList.map t₁.sortAt = as₂.toList.map t₂.sortAt := by
      have := has.map_sortAt
      simpa [List.map_map, Function.comp_def] using this
    rw [hss, hf'.get b₁ b₂ _ hb]
    split
    · exact ⟨rfl, hs', hf'⟩
    · have he : EmitRel t₁ t₂
          (t₁.emit (t₁.uses {} b₁ (Nat.lt_trans hb₁ hr.1) {}) true b₁ (Nat.lt_trans hb₁ hr.1) {} fs₁')
          (t₂.emit (t₂.uses {} b₂ (Nat.lt_trans hb₂ hr.2.1) {}) true b₂ (Nat.lt_trans hb₂ hr.2.1) {} fs₂') :=
        ih b₁ hb₁ b₂ _ _ true {} {} fs₁' fs₂' hb (uses_rel MapRel.empty b₁ b₂ {} {} hb MapRel.empty)
          ScopeRel.empty hf'
      generalize t₁.emit (t₁.uses {} b₁ (Nat.lt_trans hb₁ hr.1) {}) true b₁ (Nat.lt_trans hb₁ hr.1) {} fs₁' = r₁
        at he ⊢
      generalize t₂.emit (t₂.uses {} b₂ (Nat.lt_trans hb₂ hr.2.1) {}) true b₂ (Nat.lt_trans hb₂ hr.2.1) {} fs₂'
        = r₂ at he ⊢
      obtain ⟨e₁, l₁, g₁⟩ := r₁
      obtain ⟨e₂, l₂, g₂⟩ := r₂
      obtain ⟨he, hl, hg⟩ := he
      simp only at he hl hg
      subst he
      refine ⟨by simp [hg.texts], hs', ?_⟩
      rw [hb.sortAt, hl.defs]
      exact hg.add hb _ _
  | none =>
    cases hc₂ : (t₂.node j hr.2.1).call? with
    | some _ => rw [hc₁, hc₂] at hc; simp at hc
    | none =>
    rw [emitRest_none hc₁, emitRest_none hc₂]
    have ha := kids ((t₁.node i hr.1).kids.attachWith _ fun _ => t₁.node_below hr.1)
      ((t₂.node j hr.2.1).kids.attachWith _ fun _ => t₂.node_below hr.2.1) (by simpa using hk) sc₁ sc₂ fs₁ fs₂ hs hf
    generalize t₁.emitKids u₁ loc i hr.1 ((t₁.node i hr.1).kids.attachWith _ fun _ => t₁.node_below hr.1) sc₁ fs₁ = a₁
      at ha ⊢
    generalize t₂.emitKids u₂ loc j hr.2.1 ((t₂.node j hr.2.1).kids.attachWith _ fun _ => t₂.node_below hr.2.1) sc₂
      fs₂ = a₂ at ha ⊢
    obtain ⟨⟨ts₁, sc₁', fs₁'⟩, hl₁⟩ := a₁
    obtain ⟨⟨ts₂, sc₂', fs₂'⟩, hl₂⟩ := a₂
    obtain ⟨hts, hs', hf'⟩ := ha
    simp only at hts hs' hf' hl₁ hl₂ ⊢
    subst hts
    refine ⟨?_, hs', hf'⟩
    simp only
    congr 1
    exact shape_setKids hsh ts₁ (by simpa using hl₁) (by simpa using hl₂)

end TermTable

end Tazuna.Smt
