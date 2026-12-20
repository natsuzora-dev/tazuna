import Tazuna.Smt.StrCode
import Tazuna.Smt.ScriptText

namespace Tazuna.Smt

structure Keyed where
  private mk ::
  key : String
  text : Unit → String
  names : DatatypeNames
  shows : List Nat
  utf8Bytes : Nat

def ScriptPrefix.keyed (p : ScriptPrefix) : Keyed :=
  ⟨p.digest, fun _ => p.parts.text, p.names, p.script.shows, p.parts.head.utf8ByteSize + p.parts.body.utf8ByteSize + p.parts.tail.utf8ByteSize⟩

/-- Goals asked after a prefix whose table is `t`: nodes of a table that keeps `t`'s. -/
structure Goals (t : TermTable) where
  tab : TermTable
  le : t.Le tab
  ids : List (Tm .bool)
  valid : ∀ x ∈ ids, x.Valid tab

/-- Goals to ask after a question, each valid in every table it is built from. -/
structure Fixing where
  build : B (List (Tm .bool))
  made : ∀ st, Made st (build st) fun T r => ∀ x ∈ r, x.Valid T

/-- The fixing's goals, built in a fork of `t`. -/
def Fixing.goals (f : Fixing) (t : TermTable) : Goals t :=
  ⟨(f.build t.fork).2, (TermTable.le_fork t).trans (f.made t.fork).le, (f.build t.fork).1,
    fun x hx => (f.made t.fork).here x hx⟩

/-- `p` with the goals `g` added. -/
def ScriptPrefix.ask (p : ScriptPrefix) (g : Goals p.script.tab) : ScriptPrefix :=
  (p.rebase g.tab g.le).extend g.ids g.valid

/-- The abstract variant of the exact prefix `q`, with the literals `lits`: the variant's prefix, the memo of the
variants of `q`'s nodes in its table, and the literals' order, which is asserted after a question's goals. -/
structure AbstractPrefix (q : ScriptPrefix) where
  lits : List String
  pre : ScriptPrefix
  memo : SCodeMemo q.script.datatypes q.script.vars (litVar lits q.script.vars.length) q.script.tab pre.script.tab
  order : List (Tm .bool)
  order_valid : ∀ x ∈ order, x.Valid pre.script.tab

theorem Script.written_script (s : Script) (header : List String) : (s.written header).script = s :=
  (ScriptPrefix.extend_script (s.start header) s.asserts s.valid).trans rfl

theorem ScriptPrefix.rebase_tab (p : ScriptPrefix) (t : TermTable) (h : p.script.tab.Le t) :
    (p.rebase t h).script.tab = t := by
  cases p; rfl

theorem Script.written_tab (S : Script) (header : List String) : (S.written header).script.tab = S.tab := by
  rw [Script.written_script]

/-- The variants of boolean nodes of `E` are boolean nodes of the coding's table. -/
theorem SCoding.coded_valid {dts : List Datatype} {vars : List SmtSort} {lit : String → Option Nat} {E : TermTable}
    {st : SCoding dts vars lit E} {xs : List (Tm .bool)} (hx : ∀ x ∈ xs, x.Valid E)
    {r : SCoding dts vars lit E × Option (List Nat)} (hr : st.tab.Le r.1.tab ∧ (∀ js ∈ r.2, ∀ j ∈ js, j < r.1.tab.size) ∧
      ((xs.map (·.id)).map (·, [])).mapM (fun p => Term.scodeS dts vars lit p.2 (E.unfold p.1)) =
        r.2.map (·.map r.1.tab.unfold))
    {ps : List Nat} (hps : r.2 = some ps) : ∀ x ∈ ps.map (⟨·⟩ : Nat → Tm .bool), x.Valid r.1.tab := by
  obtain ⟨c, _⟩ := r
  subst hps
  obtain ⟨_, _, hu⟩ := Term.scodeRoots_trees _ _ _ (Tm.unfold_ids hx) hr.2.2
  exact Tm.valid_of_unfold (hr.2.1 ps rfl) hu

/-- The abstract variant of `q`: its assertions' variants coded in a table of their own (`SCoding`), after the
datatypes, variables and literals `TreeScript.absBase` declares; none where `TreeScript.absWith` has none. -/
def ScriptPrefix.absPrefix (q : ScriptPrefix) (header lits : List String) : Option (AbstractPrefix q) :=
  let s := q.script
  if (!s.abstract && hasStrings s.datatypes s.vars lits) = true then
    match (SCoding.mk .empty .empty : SCoding s.datatypes s.vars
      (litVar lits s.vars.length) s.tab).codeRoots _ _ _ (s.asserts.map (·.id)) (Tm.ids_lt s.valid) with
    | ⟨(_, none), _⟩ => none
    | ⟨(c, some ps), hc⟩ =>
      match c.tab.orderIds lits s.vars.length (lits.zip (lits.drop 1)) with
      | ⟨(tab, os), ho⟩ =>
        let abs : Script :=
          { datatypes := s.datatypes.map Datatype.code, vars := s.vars.map SmtSort.code ++ lits.map fun _ => .int,
            abstract := true, shows := List.range (s.vars.length + lits.length), tab, asserts := ps.map (⟨·⟩),
            valid := fun x hx => (SCoding.coded_valid s.valid hc rfl x hx).le ho.1 }
        some ⟨lits, abs.written header, c.memo.grow (.refl _) (by rw [Script.written_script]; exact ho.1),
          os.map (⟨·⟩), by rw [Script.written_script]; exact Tm.valid_of_unfold ho.2.1 ho.2.2⟩
  else none

/-- The question of the goals `g` after the variant: their variants coded in a fork of the variant's table from the
variant's memo. -/
def AbstractPrefix.ask {q : ScriptPrefix} (a : AbstractPrefix q) (g : Goals q.script.tab) : Option ScriptPrefix :=
  match (⟨a.pre.script.tab.fork, a.memo.grow g.le (TermTable.le_fork _)⟩ :
      SCoding q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) g.tab).codeRoots _ _ _
      (g.ids.map (·.id)) (Tm.ids_lt g.valid) with
  | ⟨(_, none), _⟩ => none
  | ⟨(c, some cs), hc⟩ =>
    have hle : a.pre.script.tab.Le c.tab := (TermTable.le_fork _).trans hc.1
    some ((a.pre.rebase c.tab hle).extend (cs.map (⟨·⟩) ++ a.order) fun x hx =>
      (List.mem_append.1 hx).elim (SCoding.coded_valid g.valid hc rfl x) fun hx => (a.order_valid x hx).le hle)

/-- The goals, as goals after a prefix whose table is `t'`, the same table. -/
def Goals.cast {t t' : TermTable} (g : Goals t) (h : t = t') : Goals t' := ⟨g.tab, h ▸ g.le, g.ids, g.valid⟩

/-- A prefix whose script's table is `t`, kept to send questions after it: its exact text and its abstract variant,
each built where first read. -/
structure SentPrefix (t : TermTable) where
  exact : Thunk {p : ScriptPrefix // p.script.tab = t}
  abs : Thunk (Option (AbstractPrefix exact.get.1))

/-- The exact prefix `exact` and its abstract variant with the literals `lits`, coded from it where first asked. -/
def SentPrefix.of {t : TermTable} (exact : Thunk {p : ScriptPrefix // p.script.tab = t}) (header lits : List String) :
    SentPrefix t :=
  ⟨exact, Thunk.mk fun _ => exact.get.1.absPrefix header lits⟩

/-- The script `S` as a prefix to send questions after, with the literals `lits` for its abstract variant. -/
def Script.sentPrefix (S : Script) (header lits : List String) : SentPrefix S.tab :=
  .of (Thunk.mk fun _ => ⟨S.written header, S.written_tab header⟩) header lits

def SentPrefix.exactAsk {t : TermTable} (p : SentPrefix t) (g : Goals t) : Keyed :=
  (p.exact.get.1.ask (g.cast p.exact.get.2.symm)).keyed

/-- The goals `g` with the goals `f` builds asked after them, in a fork of the question's table. -/
def SentPrefix.fixedAsk {t : TermTable} (p : SentPrefix t) (g : Goals t) (f : Fixing) : Keyed :=
  let q := p.exact.get.1.ask (g.cast p.exact.get.2.symm)
  (q.ask (f.goals q.script.tab)).keyed

def SentPrefix.absAsk {t : TermTable} (p : SentPrefix t) (g : Goals t) :
    Option (AbstractPrefix p.exact.get.1 × Keyed) := do
  let a ← p.abs.get
  let k ← a.ask (g.cast p.exact.get.2.symm)
  pure (a, k.keyed)

/-- `p` with the literals `lits` for its abstract variant: its own variant where they are `cur`, its literals. -/
def SentPrefix.relit {t : TermTable} (p : SentPrefix t) (header cur lits : List String) : SentPrefix t :=
  ⟨p.exact, if lits = cur then p.abs else Thunk.mk fun _ => p.exact.get.1.absPrefix header lits⟩

theorem SentPrefix.relit_of {t : TermTable} (exact : Thunk {p : ScriptPrefix // p.script.tab = t})
    (header cur lits : List String) :
    (SentPrefix.of exact header cur).relit header cur lits = SentPrefix.of exact header lits := by
  unfold SentPrefix.relit SentPrefix.of
  split
  · rename_i h; subst h; rfl
  · rfl

/-- A question as the solver is sent it: the prefix it is asked after, and its goals. -/
structure Prefixed where
  {t : TermTable}
  pre : SentPrefix t
  goals : Goals t

/-- A prefix that questions share, each asked with its whole script's literals: the literal walk after the prefix,
and the prefix as sent with the walk's literals. A question whose goals add a literal gets an abstract variant of its
own; its exact prefix is the shared one. -/
structure SharedPrefix (t : TermTable) where
  header : List String
  walk : LitWalk t
  sent : SentPrefix t

/-- The script `S` as a prefix that questions share. -/
def Script.sharedPrefix (S : Script) (header : List String) : SharedPrefix S.tab :=
  let walk := S.tab.litsAdd .empty S.asserts S.valid
  ⟨header, walk, S.sentPrefix header walk.sorted⟩

/-- The question of the goals `g` after the prefix, with its whole script's literals. -/
def SharedPrefix.ask {t : TermTable} (p : SharedPrefix t) (g : Goals t) : Prefixed :=
  ⟨p.sent.relit p.header p.walk.sorted (g.tab.litsAdd (p.walk.grow g.le) g.ids g.valid).sorted, g⟩

/-- Asking goals after a shared prefix sends what the script's own prefix would, with the literals of its assertions
and the goals. -/
theorem Script.sharedPrefix_ask (S : Script) (header : List String) (g : Goals S.tab) :
    (S.sharedPrefix header).ask g = ⟨S.sentPrefix header (g.tab.litsAdd ((S.tab.litsAdd .empty S.asserts S.valid).grow g.le) g.ids g.valid).sorted, g⟩ :=
  congrArg (fun p => (⟨p, g⟩ : Prefixed)) (SentPrefix.relit_of _ _ _ _)

/-- A written script, moved to a table that keeps its own and extended by `gs`, prints the text of the script it
becomes. -/
theorem Script.rebase_text (S : Script) (header : List String) (t : TermTable) (hle : S.tab.Le t)
    (gs : List (Tm .bool)) (hgs : ∀ x ∈ gs, x.Valid t) :
    (((S.written header).rebase t (by rw [Script.written_tab]; exact hle)).extend gs hgs).parts.text =
      ((S.rebase t hle).append gs hgs).text header := by
  let W := (S.rebase t hle).append gs hgs
  have h0 := PrefixRel.start (s₁ := S) (s₂ := W) rfl rfl rfl rfl header
  have h1 := h0.extend S.asserts S.asserts S.valid (fun x hx => (S.valid x hx).le hle)
    (rels_ids S.valid (fun x hx => (S.valid x hx).le hle)
      (List.map_congr_left fun x hx => (TermTable.unfold_le hle (S.valid x hx).1).symm))
  have h2 := h1.rebase t (by rw [ScriptPrefix.extend_tab (S.start header) S.asserts S.valid]; exact hle)
  have h3 := h2.extend gs gs hgs (by rw [ScriptPrefix.extend_tab (W.start header) S.asserts]; exact hgs) (by
    rw [ScriptPrefix.rebase_tab, ScriptPrefix.extend_tab (W.start header) S.asserts]; exact rels_ids hgs hgs rfl)
  have e := ScriptPrefix.extend_append (W.start header) S.asserts gs W.valid (fun x hx => (S.valid x hx).le hle)
    (by rw [ScriptPrefix.extend_tab (W.start header) S.asserts]; exact hgs)
  show _ = ((W.start header).extend (S.asserts ++ gs) W.valid).parts.text
  rw [e]
  exact h3.text

theorem Script.exact_text (S : Script) (header lits : List String) (g : Goals S.tab) :
    ((S.sentPrefix header lits).exactAsk g).text () = ((S.rebase g.tab g.le).append g.ids g.valid).text header :=
  Script.rebase_text S header g.tab g.le g.ids g.valid

/-- An abstract question's text is the text of a script that means the abstract variant of the prefix's script with
the trees of the question's goals added. -/
theorem AbstractPrefix.ask_text {q : ScriptPrefix} {header lits : List String} {a : AbstractPrefix q}
    (ha : q.absPrefix header lits = some a) {g : Goals q.script.tab} {p : ScriptPrefix} (hp : a.ask g = some p) :
    ∃ V : Script, ({ q.script.tree with asserts := q.script.tree.asserts ++ g.ids.map g.tab.tree } : TreeScript).absWith
      lits = some V.tree ∧ p.parts.text = V.text header := by
  dsimp only [ScriptPrefix.absPrefix] at ha
  split at ha
  case isFalse => cases ha
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨h1, h2⟩ := hc
  split at ha
  case h_1 => cases ha
  rename_i c ps hc _
  generalize TermTable.orderIds lits q.script.vars.length c.tab (lits.zip (List.drop 1 lits)) = o at ha
  obtain ⟨⟨A1, os⟩, ho⟩ := o
  cases ha
  dsimp only [AbstractPrefix.ask] at hp
  split at hp
  case h_1 => cases hp
  rename_i c2 cs hc2 _
  cases hp
  obtain ⟨P1, hP1, hu1⟩ := Term.scodeRoots_trees _ _ _ (Tm.unfold_ids q.script.valid) hc.2.2
  obtain ⟨P2, hP2, hu2⟩ := Term.scodeRoots_trees _ _ _ (Tm.unfold_ids g.valid) hc2.2.2
  let abs : Script :=
    { datatypes := q.script.datatypes.map Datatype.code,
      vars := q.script.vars.map SmtSort.code ++ lits.map fun _ => .int, abstract := true,
      shows := List.range (q.script.vars.length + lits.length), tab := A1, asserts := ps.map (⟨·⟩),
      valid := fun x hx => (SCoding.coded_valid q.script.valid hc rfl x hx).le ho.1 }
  have hle0 : (abs.written header).script.tab.Le c2.tab := (TermTable.le_fork _).trans hc2.1
  have hle : A1.Le c2.tab := (congrArg (TermTable.Le · c2.tab) (Script.written_tab abs header)).mp hle0
  have hb2 : ∀ x ∈ cs.map (⟨·⟩ : Nat → Tm .bool) ++ os.map (⟨·⟩ : Nat → Tm .bool), x.Valid c2.tab := fun x hx =>
    (List.mem_append.1 hx).elim (SCoding.coded_valid g.valid hc2 rfl x)
      fun hx => (Tm.valid_of_unfold ho.2.1 ho.2.2 x hx).le hle
  refine ⟨(abs.rebase c2.tab hle).append _ hb2, ?_, Script.rebase_text abs header c2.tab hle _ hb2⟩
  have hts : ∀ {t : TermTable} {js : List Nat} {ts : List (Term .bool)} (hlt : ∀ j ∈ js, j < t.size)
      (h : js.map t.unfold = ts.map (⟨.bool, ·⟩)) {t' : TermTable}, t.Le t' →
      (js.map (⟨·⟩ : Nat → Tm .bool)).map t'.tree = ts := by
    intro t js ts hlt h t' hle'
    have e : ((js.map (⟨·⟩ : Nat → Tm .bool)).map t'.tree).map (⟨.bool, ·⟩ : Term .bool → Σ s, Term s) =
        ts.map (⟨.bool, ·⟩) := by
      rw [← h, List.map_map, List.map_map]
      exact List.map_congr_left fun j hj => (TermTable.unfold_tree
        ((Tm.valid_of_unfold hlt h (⟨j⟩ : Tm .bool) (List.mem_map_of_mem hj)).le hle')).symm.trans (TermTable.unfold_le hle' (hlt j hj))
    exact (List.map_inj_right fun _ _ e => eq_of_heq (Sigma.mk.inj e).2).1 e
  rw [Script.tree_append (abs.rebase c2.tab hle) _ hb2, Script.tree_rebase, List.map_append]
  dsimp only [Script.rebase]
  rw [hts (t := c2.tab) (hc2.2.1 cs rfl) hu2 (.refl _), hts (t := A1) ho.2.1 ho.2.2 hle]
  simp only [Script.tree, abs, TreeScript.absWith, guard, h1, h2, Bool.not_false, ite_true, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, List.mapM_append, hP1, hP2]
  rw [hts (t := c.tab) (hc.2.1 ps rfl) hu1 ho.1, List.append_assoc]
  rfl

theorem Script.abs_text {S : Script} {header lits : List String} {g : Goals S.tab}
    {a : AbstractPrefix (S.sentPrefix header lits).exact.get.1} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ V : Script, ({ S.tree with asserts := S.tree.asserts ++ g.ids.map g.tab.tree } : TreeScript).absWith lits =
      some V.tree ∧ k.text () = V.text header := by
  unfold SentPrefix.absAsk at h
  rcases ha : (S.sentPrefix header lits).abs.get with _ | a'
  · simp [ha] at h
  rcases hp : a'.ask (g.cast (S.sentPrefix header lits).exact.get.2.symm) with _ | p
  · simp [ha, hp] at h
  simp only [ha, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨V, hV, ht⟩ := AbstractPrefix.ask_text ha hp
  refine ⟨V, ?_, ht⟩
  dsimp only [Goals.cast] at hV
  simpa only [Thunk.get, Script.written_script] using hV

end Tazuna.Smt
