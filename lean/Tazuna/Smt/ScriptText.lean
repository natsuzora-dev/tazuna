import Tazuna.Smt.Script
import Tazuna.Smt.PrinterText

namespace Tazuna.Smt

theorem Script.append_append (s : Script) (as bs : List (Tm .bool)) (h₁ : ∀ g ∈ as, g.Valid s.tab)
    (h₂ : ∀ g ∈ bs, g.Valid s.tab) (h : ∀ g ∈ as ++ bs, g.Valid s.tab) :
    (s.append as h₁).append bs h₂ = s.append (as ++ bs) h := by
  unfold Script.append
  congr 1
  exact List.append_assoc _ _ _

theorem ScriptPrefix.extend_script : (p : ScriptPrefix) → (goals : List (Tm .bool)) →
    (h : ∀ g ∈ goals, g.Valid p.script.tab) → (p.extend goals h).script = p.script.append goals h
  | p, [], _ => by
    show p.script = _
    unfold Script.append
    simp only [List.append_nil]
  | ⟨script, names, printed, parts, digest⟩, g :: gs, h =>
    (ScriptPrefix.extend_script (ScriptPrefix.add ⟨script, names, printed, parts, digest⟩ g _) gs _).trans
      (Script.append_append script [g] gs (fun _ hx => (List.mem_singleton.1 hx) ▸ h g List.mem_cons_self)
        (fun x hx => h x (List.mem_cons_of_mem _ hx)) h)

theorem ScriptPrefix.extend_tab (p : ScriptPrefix) (gs : List (Tm .bool)) (h : ∀ g ∈ gs, g.Valid p.script.tab) :
    (p.extend gs h).script.tab = p.script.tab := by
  rw [ScriptPrefix.extend_script]; rfl

theorem ScriptPrefix.extend_append : (p : ScriptPrefix) → (as bs : List (Tm .bool)) →
    (h : ∀ g ∈ as ++ bs, g.Valid p.script.tab) → (h₁ : ∀ g ∈ as, g.Valid p.script.tab) →
    (h₂ : ∀ g ∈ bs, g.Valid (p.extend as h₁).script.tab) → p.extend (as ++ bs) h = (p.extend as h₁).extend bs h₂
  | _, [], _, _, _, _ => rfl
  | p, a :: as, bs, _, _, h₂ => ScriptPrefix.extend_append (p.add a _) as bs _ _ h₂

/-- Nodes of `t` unfold to their trees. -/
theorem Tm.unfold_ids {t : TermTable} {xs : List (Tm .bool)} (h : ∀ x ∈ xs, x.Valid t) :
    (xs.map (·.id)).map t.unfold = (xs.map t.tree).map (⟨.bool, ·⟩) := by
  simp only [List.map_map]
  exact List.map_congr_left fun x hx => TermTable.unfold_tree (h x hx)

/-- Ids that unfold to boolean trees are boolean nodes. -/
theorem Tm.valid_of_unfold {t : TermTable} {js : List Nat} {ts : List (Term .bool)} (hlt : ∀ j ∈ js, j < t.size)
    (h : js.map t.unfold = ts.map (⟨.bool, ·⟩)) : ∀ x ∈ js.map (⟨·⟩ : Nat → Tm .bool), x.Valid t := fun _ hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c, -, hc⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem (f := t.unfold) hj)
  exact ⟨hlt j hj, by rw [TermTable.sortAt_eq, ← hc]⟩

/-- What a script means, read at its nodes: the trees of its assertions are the trees its table unfolds them to. -/
theorem Script.unfold_asserts (S : Script) : S.asserts.map (S.tab.unfold ·.id) = S.tree.asserts.map (⟨.bool, ·⟩) := by
  have h := Tm.unfold_ids S.valid
  rw [List.map_map] at h
  exact h

theorem Script.tree_rebase (S : Script) (t : TermTable) (h : S.tab.Le t) : (S.rebase t h).tree = S.tree := by
  simp only [Script.tree, Script.rebase, TreeScript.mk.injEq, and_true, true_and]
  exact List.map_congr_left fun x hx => TermTable.tree_le h (S.valid x hx).1

theorem Script.tree_append (S : Script) (gs : List (Tm .bool)) (h : ∀ g ∈ gs, g.Valid S.tab) :
    (S.append gs h).tree = { S.tree with asserts := S.tree.asserts ++ gs.map S.tab.tree } := by
  simp only [Script.tree, Script.append, List.map_append]

theorem Printed.addRoot_fields {t : TermTable} (p : Printed t) {i : Nat} (hi : i < t.size) :
    ((p.addRoot i hi).1, (p.addRoot i hi).2.scope, (p.addRoot i hi).2.funs) =
      t.emit (t.uses p.scope.names i hi {}) false i hi p.scope p.funs := by
  obtain ⟨sc, fs, ok⟩ := p
  simp only [Printed.addRoot]

/-- Two prefixes whose texts so far are one and whose printers relate their tables' ids that hold the same trees. -/
structure PrefixRel (p₁ p₂ : ScriptPrefix) : Prop where
  datatypes : p₁.script.datatypes = p₂.script.datatypes
  names : p₁.names = p₂.names
  parts : p₁.parts = p₂.parts
  digest : p₁.digest = p₂.digest
  scope : TermTable.ScopeRel p₁.script.tab p₂.script.tab p₁.printed.scope p₂.printed.scope
  funs : TermTable.FunsRel p₁.script.tab p₂.script.tab p₁.printed.funs p₂.printed.funs

theorem PrefixRel.add {p₁ p₂ : ScriptPrefix} (h : PrefixRel p₁ p₂) {g₁ g₂ : Tm .bool} (hg₁ : g₁.Valid p₁.script.tab)
    (hg₂ : g₂.Valid p₂.script.tab) (hg : p₁.script.tab.Rel p₂.script.tab g₁.id g₂.id) :
    PrefixRel (p₁.add g₁ hg₁) (p₂.add g₂ hg₂) := by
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
  generalize printed₁.addRoot g₁.id hg.1 = r₁ at he hs' hf'
  generalize printed₂.addRoot g₂.id hg.2.1 = r₂ at he hs' hf'
  obtain ⟨e₁, P₁⟩ := r₁
  obtain ⟨e₂, P₂⟩ := r₂
  simp only at he hs' hf' ⊢
  subst he
  exact ⟨hd, by rw [hd, hf'.texts, hs'.defs, hf.texts, hs.defs], by rw [hd, hf'.texts, hs'.defs, hf.texts, hs.defs],
    by rw [hd, hf'.texts, hs'.defs, hf.texts, hs.defs], hs', hf'⟩

theorem PrefixRel.extend : {p₁ p₂ : ScriptPrefix} → PrefixRel p₁ p₂ → (gs₁ gs₂ : List (Tm .bool)) →
    (h₁ : ∀ g ∈ gs₁, g.Valid p₁.script.tab) → (h₂ : ∀ g ∈ gs₂, g.Valid p₂.script.tab) →
    TermTable.Rels p₁.script.tab p₂.script.tab (gs₁.map (·.id)) (gs₂.map (·.id)) →
    PrefixRel (p₁.extend gs₁ h₁) (p₂.extend gs₂ h₂)
  | _, _, h, [], [], _, _, _ => h
  | _, _, h, g₁ :: gs₁, g₂ :: gs₂, h₁, h₂, ⟨hg, hs⟩ => by
    exact PrefixRel.extend (h.add _ _ hg) gs₁ gs₂ _ _ hs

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

theorem rels_ids {t₁ t₂ : TermTable} {as₁ as₂ : List (Tm .bool)} (h₁ : ∀ x ∈ as₁, x.Valid t₁)
    (h₂ : ∀ x ∈ as₂, x.Valid t₂) (ht : as₁.map (t₁.unfold ·.id) = as₂.map (t₂.unfold ·.id)) :
    TermTable.Rels t₁ t₂ (as₁.map (·.id)) (as₂.map (·.id)) :=
  TermTable.rels_of_map _ _ (Tm.ids_lt h₁) (Tm.ids_lt h₂)
    (by simpa [List.map_map, Function.comp_def] using ht)

/-- A script's text is a function of what it means, not of the ids its table gave its assertions. -/
theorem Script.text_of_trees {s₁ s₂ : Script} (h : s₁.tree = s₂.tree) (header : List String) :
    s₁.text header = s₂.text header :=
  ((PrefixRel.start (congrArg TreeScript.datatypes h) (congrArg TreeScript.vars h) (congrArg TreeScript.abstract h)
    (congrArg TreeScript.shows h) header).extend s₁.asserts s₂.asserts _ _
    (rels_ids s₁.valid s₂.valid (by
      change s₁.asserts.map (s₁.tab.unfold ·.id) = s₂.asserts.map (s₂.tab.unfold ·.id)
      rw [s₁.unfold_asserts, s₂.unfold_asserts, h]))).text

theorem ScriptPrefix.extend_printed : (p : ScriptPrefix) → (gs : List (Tm .bool)) →
    (h : ∀ g ∈ gs, g.Valid p.script.tab) → (p.extend gs h).printed.plan =
      (p.printed.addRoots (gs.map (·.id)) (Tm.ids_lt h)).2.plan
  | _, [], _ => rfl
  | ⟨script, names, printed, parts, digest⟩, g :: gs, h =>
    ScriptPrefix.extend_printed (ScriptPrefix.add ⟨script, names, printed, parts, digest⟩ g
      (h g List.mem_cons_self)) gs fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The definitions the script's text gives are its plan's. -/
theorem Script.written_plan (s : Script) (header : List String) : (s.written header).printed.plan = s.plan :=
  ScriptPrefix.extend_printed (s.start header) s.asserts s.valid

/-- Wherever a model satisfies the script's plan, each assertion's text reads as its node. -/
theorem Script.plan_agrees (s : Script) (M : SolverModel) (hs : s.plan.Sat M) :
    s.roots.1.map (·.denote M) = s.asserts.map (s.tab.den M ·.id) := by
  have := Printed.addRoots_den (Printed.empty s.tab) (s.asserts.map (Tm.id)) _ M hs
  simpa [Script.roots, Function.comp_def] using this

/-- Every model extends, in its definitions, functions and `let`s alone, to one that satisfies the script's plan. -/
theorem Script.plan_conservative (s : Script) (M : SolverModel) :
    ∃ f g l, s.plan.Sat { M with defs := f, calls := g, lets := l } :=
  s.roots.2.conservative M

end Tazuna.Smt
