import Tazuna.Smt.Script
import Tazuna.Smt.PrinterText

namespace Tazuna.Smt

theorem ScriptPrefix.add_script (p : ScriptPrefix) (goal : Tm .bool) :
    (p.add goal).script = { p.script with asserts := p.script.asserts ++ [goal] } := rfl

theorem ScriptPrefix.extend_script : (p : ScriptPrefix) → (goals : List (Tm .bool)) →
    (p.extend goals).script = { p.script with asserts := p.script.asserts ++ goals }
  | p, [] => by simp [ScriptPrefix.extend]
  | p, g :: gs => by
    simp only [ScriptPrefix.extend, List.foldl_cons]
    rw [← ScriptPrefix.extend, ScriptPrefix.extend_script (p.add g) gs, ScriptPrefix.add_script]
    simp

theorem ScriptPrefix.extend_append (p : ScriptPrefix) (as bs : List (Tm .bool)) :
    p.extend (as ++ bs) = (p.extend as).extend bs := by
  simp [ScriptPrefix.extend, List.foldl_append]

/-- A script that holds a tree script means it. -/
theorem Script.HasTrees.tree {S : Script} {t : TreeScript} (h : S.HasTrees t) : S.tree = t := by
  have e := congrArg (List.map fun x : Σ s, Term s => Term.asSort .bool x) h.asserts
  simp only [List.map_map, Function.comp_def, Term.asSort_self, List.map_id'] at e
  obtain ⟨td, tv, ta, tas, tsh⟩ := t
  simp only [Script.tree, h.datatypes, h.vars, h.abstract, h.shows]
  exact congrArg (TreeScript.mk td tv ta · tsh) e

/-- A script whose assertions are nodes of its table holds what it means. -/
theorem Script.hasTrees_tree (S : Script) (h : ∀ x ∈ S.asserts, x.Valid S.tab) : S.HasTrees S.tree where
  datatypes := rfl
  vars := rfl
  abstract := rfl
  shows := rfl
  lt x hx := (h x hx).1
  asserts := by
    simp only [Script.tree, List.map_map]
    exact List.map_congr_left fun x hx => TermTable.unfold_tree (h x hx)

/-- The trees the script asserts. -/
noncomputable def Script.trees (s : Script) : List (Σ s, Term s) := s.asserts.map (s.tab.unfold ·.id)

theorem Printed.addRoot_fields {t : TermTable} (p : Printed t) {i : Nat} (hi : i < t.size) :
    ((p.addRoot i).1, (p.addRoot i).2.scope, (p.addRoot i).2.funs) =
      t.emit (t.uses p.scope.names i hi {}) false i hi p.scope p.funs := by
  obtain ⟨sc, fs, ok⟩ := p
  simp only [Printed.addRoot, hi, ↓reduceDIte]

/-- Two prefixes whose texts so far are one and whose printers relate their tables' ids that hold the same trees. -/
structure PrefixRel (p₁ p₂ : ScriptPrefix) : Prop where
  datatypes : p₁.script.datatypes = p₂.script.datatypes
  names : p₁.names = p₂.names
  parts : p₁.parts = p₂.parts
  digest : p₁.digest = p₂.digest
  scope : TermTable.ScopeRel p₁.script.tab p₂.script.tab p₁.printed.scope p₂.printed.scope
  funs : TermTable.FunsRel p₁.script.tab p₂.script.tab p₁.printed.funs p₂.printed.funs

theorem PrefixRel.add {p₁ p₂ : ScriptPrefix} (h : PrefixRel p₁ p₂) {g₁ g₂ : Tm .bool}
    (hg : p₁.script.tab.Rel p₂.script.tab g₁.id g₂.id) : PrefixRel (p₁.add g₁) (p₂.add g₂) := by
  obtain ⟨script₁, names₁, printed₁, parts₁, digest₁⟩ := p₁
  obtain ⟨script₂, names₂, printed₂, parts₂, digest₂⟩ := p₂
  obtain ⟨hd, hn, hp, hdg, hs, hf⟩ := h
  simp only at hd hn hp hdg hs hf hg
  subst hn hp hdg
  have he := TermTable.emit_rel g₁.id g₂.id _ _ false _ _ _ _ hg
    (TermTable.uses_rel hs.names g₁.id g₂.id {} {} hg TermTable.MapRel.empty) hs hf
  rw [← printed₁.addRoot_fields hg.1, ← printed₂.addRoot_fields hg.2.1] at he
  obtain ⟨he, hs', hf'⟩ := he
  simp only at he hs' hf'
  simp only [ScriptPrefix.add]
  generalize printed₁.addRoot g₁.id = r₁ at he hs' hf'
  generalize printed₂.addRoot g₂.id = r₂ at he hs' hf'
  obtain ⟨e₁, P₁⟩ := r₁
  obtain ⟨e₂, P₂⟩ := r₂
  simp only at he hs' hf' ⊢
  subst he
  exact ⟨hd, by rw [hd, hf'.texts, hs'.defs, hf.texts, hs.defs], by rw [hd, hf'.texts, hs'.defs, hf.texts, hs.defs],
    by rw [hd, hf'.texts, hs'.defs, hf.texts, hs.defs], hs', hf'⟩

theorem PrefixRel.extend : {p₁ p₂ : ScriptPrefix} → PrefixRel p₁ p₂ → (gs₁ gs₂ : List (Tm .bool)) →
    TermTable.Rels p₁.script.tab p₂.script.tab (gs₁.map (·.id)) (gs₂.map (·.id)) → PrefixRel (p₁.extend gs₁) (p₂.extend gs₂)
  | _, _, h, [], [], _ => h
  | _, _, h, g₁ :: gs₁, g₂ :: gs₂, ⟨hg, hs⟩ => by
    simp only [ScriptPrefix.extend, List.foldl_cons]
    exact PrefixRel.extend (h.add hg) gs₁ gs₂ hs

theorem PrefixRel.text {p₁ p₂ : ScriptPrefix} (h : PrefixRel p₁ p₂) : p₁.parts.text = p₂.parts.text := by
  rw [h.parts]

theorem PrefixRel.start {s₁ s₂ : Script} (hd : s₁.datatypes = s₂.datatypes) (hv : s₁.vars = s₂.vars)
    (ha : s₁.abstract = s₂.abstract) (hs : s₁.shows = s₂.shows) (header : List String) :
    PrefixRel (s₁.start header) (s₂.start header) := by
  simp only [Script.start]
  rw [hd, hv, ha, hs]
  exact ⟨rfl, rfl, rfl, rfl, TermTable.ScopeRel.empty, TermTable.FunsRel.empty⟩

theorem PrefixRel.rebase {p₁ p₂ : ScriptPrefix} (h : PrefixRel p₁ p₂) (t : TermTable) (hle : p₁.script.tab.Le t) :
    PrefixRel (p₁.rebase t hle) p₂ := by
  obtain ⟨script₁, names₁, ⟨sc, fs, ok⟩, parts₁, digest₁⟩ := p₁
  obtain ⟨hd, hn, hp, hdg, hs, hf⟩ := h
  exact ⟨hd, hn, hp, hdg, hs.mono hle, hf.mono hle⟩

theorem rels_ids {t₁ t₂ : TermTable} {as₁ as₂ : List (Tm .bool)} (h₁ : ∀ x ∈ as₁, x.id < t₁.size)
    (h₂ : ∀ x ∈ as₂, x.id < t₂.size) (ht : as₁.map (t₁.unfold ·.id) = as₂.map (t₂.unfold ·.id)) :
    TermTable.Rels t₁ t₂ (as₁.map (·.id)) (as₂.map (·.id)) :=
  TermTable.rels_of_map _ _ (by simpa using h₁) (by simpa using h₂) (by simpa [List.map_map, Function.comp_def] using ht)

/-- A script's text is a function of the trees it asserts, not of the ids its table gave them. -/
theorem Script.text_of_trees {s₁ s₂ : Script} (h₁ : ∀ x ∈ s₁.asserts, x.id < s₁.tab.size)
    (h₂ : ∀ x ∈ s₂.asserts, x.id < s₂.tab.size) (ht : s₁.trees = s₂.trees) (hd : s₁.datatypes = s₂.datatypes)
    (hv : s₁.vars = s₂.vars) (ha : s₁.abstract = s₂.abstract) (hs : s₁.shows = s₂.shows) (header : List String) :
    s₁.text header = s₂.text header :=
  ((PrefixRel.start hd hv ha hs header).extend s₁.asserts s₂.asserts (rels_ids h₁ h₂ ht)).text

theorem ScriptPrefix.extend_printed : (p : ScriptPrefix) → (gs : List (Tm .bool)) →
    (p.extend gs).printed.plan = (p.printed.addRoots (gs.map (·.id))).2.plan
  | p, [] => rfl
  | ⟨script, names, printed, parts, digest⟩, g :: gs => by
    rcases hr : printed.addRoot g.id with ⟨g', P⟩
    have ih := ScriptPrefix.extend_printed (ScriptPrefix.add ⟨script, names, printed, parts, digest⟩ g) gs
    simp only [ScriptPrefix.add, hr] at ih
    simp only [ScriptPrefix.extend, List.foldl_cons, List.map_cons, Printed.addRoots, hr]
    exact ih

/-- The definitions the script's text gives are its plan's. -/
theorem Script.written_plan (s : Script) (header : List String) : (s.written header).printed.plan = s.plan :=
  ScriptPrefix.extend_printed (s.start header) s.asserts

/-- Wherever a model satisfies the script's plan, each assertion's text reads as its node. -/
theorem Script.plan_agrees (s : Script) (M : SolverModel) (hs : s.plan.Sat M) :
    s.roots.1.map (·.denote M) = s.asserts.map (s.tab.den M ·.id) := by
  have := Printed.addRoots_den (Printed.empty s.tab) (s.asserts.map (Tm.id)) M hs
  simpa [Script.roots, Function.comp_def] using this

/-- Every model extends, in its definitions, functions and `let`s alone, to one that satisfies the script's plan. -/
theorem Script.plan_conservative (s : Script) (M : SolverModel) :
    ∃ f g l, s.plan.Sat { M with defs := f, calls := g, lets := l } :=
  s.roots.2.conservative M

end Tazuna.Smt
