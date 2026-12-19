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
  lt : ∀ x ∈ ids, x.id < tab.size

/-- Goals to ask after a question, each valid in every table it is built from. -/
structure Fixing where
  build : B (List (Tm .bool))
  made : ∀ st, Made st (build st) fun T r => ∀ x ∈ r, x.Valid T

/-- The fixing's goals, built in a fork of `t`. -/
def Fixing.goals (f : Fixing) (t : TermTable) : Goals t :=
  ⟨(f.build t.fork).2, (TermTable.le_fork t).trans (f.made t.fork).le, (f.build t.fork).1,
    fun x hx => ((f.made t.fork).here x hx).1⟩

/-- The goals as goals after a prefix whose table `t'` the prefix's keeps. -/
def Goals.relabel {t t' : TermTable} (g : Goals t) (h : t'.Le t) : Goals t' := ⟨g.tab, h.trans g.le, g.ids, g.lt⟩

/-- `p` with the goals `g` added. -/
def ScriptPrefix.ask (p : ScriptPrefix) (g : Goals p.script.tab) : ScriptPrefix := (p.rebase g.tab g.le).extend g.ids

/-- The abstract variant of the exact prefix `q`, with the literals `lits`: the variant's prefix, the memo of the
variants of `q`'s nodes in its table, and the literals' order, which is asserted after a question's goals. -/
structure AbstractPrefix (q : ScriptPrefix) where
  lits : List String
  pre : ScriptPrefix
  memo : SCodeMemo
  ok : memo.Ok q.script.datatypes q.script.vars (litVar lits q.script.vars.length) q.script.tab pre.script.tab
  order : List (Tm .bool)

theorem Script.written_script (s : Script) (header : List String) : (s.written header).script = s := by
  rw [Script.written, ScriptPrefix.extend_script]; rfl

theorem ScriptPrefix.rebase_tab (p : ScriptPrefix) (t : TermTable) (h : p.script.tab.Le t) :
    (p.rebase t h).script.tab = t := by
  cases p; rfl

/-- The abstract variant of `q`: its assertions' variants coded in a table of their own (`SCoding`), after the
datatypes, variables and literals `TreeScript.absBase` declares; none where `TreeScript.absWith` has none. -/
def ScriptPrefix.absPrefix (q : ScriptPrefix) (header lits : List String) : Option (AbstractPrefix q) :=
  let s := q.script
  if h : (!s.abstract && hasStrings s.datatypes s.vars lits && s.asserts.all (·.id < s.tab.size)) = true then
    match (SCoding.mk .empty {} (SCodeMemo.ok_empty _ _ _ _ _) : SCoding s.datatypes s.vars
      (litVar lits s.vars.length) s.tab).codeRoots _ _ _ (s.asserts.map (·.id)) (by simp_all) with
    | ⟨(_, none), _⟩ => none
    | ⟨(c, some ps), _⟩ =>
      match c.tab.orderIds lits s.vars.length (lits.zip (lits.drop 1)) with
      | ⟨(tab, os), ho⟩ =>
        let abs : Script :=
          { datatypes := s.datatypes.map Datatype.code, vars := s.vars.map SmtSort.code ++ lits.map fun _ => .int,
            abstract := true, shows := List.range (s.vars.length + lits.length), tab, asserts := ps.map (⟨·⟩) }
        some ⟨lits, abs.written header, c.memo, by rw [Script.written_script]; exact c.ok.le (.refl _) ho.1,
          os.map (⟨·⟩)⟩
  else none

/-- The question of the goals `g` after the variant: their variants coded in a fork of the variant's table from the
variant's memo. -/
def AbstractPrefix.ask {q : ScriptPrefix} (a : AbstractPrefix q) (g : Goals q.script.tab) : Option ScriptPrefix :=
  match (⟨a.pre.script.tab.fork, a.memo, a.ok.le g.le (TermTable.le_fork _)⟩ :
      SCoding q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) g.tab).codeRoots _ _ _
      (g.ids.map (·.id)) (by simpa using g.lt) with
  | ⟨(_, none), _⟩ => none
  | ⟨(c, some cs), hc⟩ => some ((a.pre.rebase c.tab ((TermTable.le_fork _).trans hc.1)).extend (cs.map (⟨·⟩) ++ a.order))

structure SentPrefix where
  exact : Thunk ScriptPrefix
  abs : Thunk (Option (AbstractPrefix exact.get))

/-- The exact prefix `exact` and its abstract variant with the literals `lits`, coded from it where first asked. -/
def SentPrefix.of (exact : Thunk ScriptPrefix) (header lits : List String) : SentPrefix :=
  ⟨exact, Thunk.mk fun _ => exact.get.absPrefix header lits⟩

/-- The script `S` as a prefix to send questions after, with the literals `lits` for its abstract variant. -/
def Script.sentPrefix (S : Script) (header lits : List String) : SentPrefix :=
  .of (Thunk.mk fun _ => S.written header) header lits

/-- A prefix that `n` questions share, kept to send them after it: the literal walk after the prefix, the prefix as
sent with its own literals, and the questions' goals. A question's literals are its whole script's, so a question
whose goals add a literal gets an abstract variant of its own; its exact prefix is the shared one. -/
structure SharedPrefix (n : Nat) where
  header : List String
  walk : IdLitWalk
  sent : SentPrefix
  /-- Each question's goals, in the questions' order. -/
  asks : Fin n → Goals sent.exact.get.script.tab

/-- The script `S` as a prefix for `n` questions whose goals are `asks`, nodes of `S`'s table. -/
def Script.sharedPrefix (S : Script) (header : List String) (n : Nat) (asks : Fin n → List (Tm .bool))
    (h : ∀ i, ∀ x ∈ asks i, x.id < S.tab.size) : SharedPrefix n :=
  let walk := S.tab.litsAdd {} S.asserts
  let le : (S.sentPrefix header walk.sorted).exact.get.script.tab.Le S.tab := by
    show (S.written header).script.tab.Le S.tab
    rw [Script.written_script]; exact .refl _
  ⟨header, walk, S.sentPrefix header walk.sorted, fun i => ⟨S.tab, le, asks i, h i⟩⟩

/-- `p` with the literals `lits` for its abstract variant: its own variant where they are `cur`, its literals. -/
def SentPrefix.relit (p : SentPrefix) (header cur lits : List String) : SentPrefix :=
  ⟨p.exact, if lits = cur then p.abs else Thunk.mk fun _ => p.exact.get.absPrefix header lits⟩

/-- The prefix that question `i` is asked after, with its whole script's literals, and its goals. -/
def SharedPrefix.sentFor {n : Nat} (p : SharedPrefix n) (i : Fin n) : (s : SentPrefix) × Goals s.exact.get.script.tab :=
  let g := p.asks i
  ⟨p.sent.relit p.header p.walk.sorted (g.tab.litsAdd p.walk g.ids).sorted, g⟩

theorem SentPrefix.relit_of (exact : Thunk ScriptPrefix) (header cur lits : List String) :
    (SentPrefix.of exact header cur).relit header cur lits = SentPrefix.of exact header lits := by
  unfold SentPrefix.relit SentPrefix.of
  split
  · rename_i h; subst h; rfl
  · rfl

/-- Sending question `i` after a shared prefix sends what its whole script's own prefix would: the prefix with the
literals of its assertions and the question's goals. -/
theorem Script.sentFor_eq (S : Script) (header : List String) (n : Nat) (asks : Fin n → List (Tm .bool))
    (h : ∀ i, ∀ x ∈ asks i, x.id < S.tab.size) (i : Fin n) :
    ((S.sharedPrefix header n asks h).sentFor i).1 =
      S.sentPrefix header (S.tab.litsAdd {} (S.asserts ++ asks i)).sorted ∧
    ((S.sharedPrefix header n asks h).sentFor i).2.tab = S.tab ∧
    ((S.sharedPrefix header n asks h).sentFor i).2.ids = asks i := by
  have e : S.tab.litsAdd {} (S.asserts ++ asks i) = S.tab.litsAdd (S.tab.litsAdd {} S.asserts) (asks i) := by
    simp only [TermTable.litsAdd, List.foldl_append]
  refine ⟨?_, rfl, rfl⟩
  rw [e]
  exact SentPrefix.relit_of _ _ _ _

def SentPrefix.exactAsk (p : SentPrefix) (g : Goals p.exact.get.script.tab) : Keyed := (p.exact.get.ask g).keyed

/-- The goals `g` with the goals `f` builds asked after them, in a fork of the question's table. -/
def SentPrefix.fixedAsk (p : SentPrefix) (g : Goals p.exact.get.script.tab) (f : Fixing) : Keyed :=
  let q := p.exact.get.ask g
  (q.ask (f.goals q.script.tab)).keyed

def SentPrefix.absAsk (p : SentPrefix) (g : Goals p.exact.get.script.tab) :
    Option (AbstractPrefix p.exact.get × Keyed) := do
  let a ← p.abs.get
  let k ← a.ask g
  pure (a, k.keyed)

theorem ScriptPrefix.extend_tab (p : ScriptPrefix) (gs : List (Tm .bool)) : (p.extend gs).script.tab = p.script.tab := by
  rw [ScriptPrefix.extend_script]

/-- A written script, moved to a table that keeps its own and extended by `gs`, prints the text of the script it
becomes. -/
theorem Script.rebase_text (S : Script) (header : List String) (hS : ∀ x ∈ S.asserts, x.id < S.tab.size)
    (t : TermTable) (hle : (S.written header).script.tab.Le t) (gs : List (Tm .bool)) (hgs : ∀ x ∈ gs, x.id < t.size) :
    (((S.written header).rebase t hle).extend gs).parts.text =
      ({ S with tab := t, asserts := S.asserts ++ gs } : Script).text header := by
  have hle' : S.tab.Le t := by rwa [Script.written_script] at hle
  let W : Script := { S with tab := t, asserts := S.asserts ++ gs }
  have h0 := PrefixRel.start (s₁ := S) (s₂ := W) rfl rfl rfl rfl header
  have h1 := h0.extend S.asserts S.asserts
    (rels_ids hS (fun x hx => hle'.lt (hS x hx)) (List.map_congr_left fun x hx => (TermTable.unfold_le hle' (hS x hx)).symm))
  have h2 := h1.rebase t (by rw [ScriptPrefix.extend_tab]; exact hle')
  have h3 := h2.extend gs gs (by
    simp only [ScriptPrefix.extend_tab, ScriptPrefix.rebase_tab]; exact rels_ids hgs hgs rfl)
  have e : W.written header = ((W.start header).extend S.asserts).extend gs := by
    rw [← ScriptPrefix.extend_append]; rfl
  show _ = (W.written header).parts.text
  rw [e]
  unfold Script.written
  exact h3.text

theorem Script.exact_text (S : Script) (hS : ∀ x ∈ S.asserts, x.id < S.tab.size) (header lits : List String)
    (g : Goals (S.sentPrefix header lits).exact.get.script.tab) :
    ((S.sentPrefix header lits).exactAsk g).text () =
      ({ S with tab := g.tab, asserts := S.asserts ++ g.ids } : Script).text header :=
  Script.rebase_text S header hS g.tab g.le g.ids g.lt

/-- An abstract question's text is the text of a script that holds the abstract variant of the whole script: the
variant of a tree script `t` whose assertions are the trees at the prefix's, with the trees `gts` of the question's
goals added. -/
theorem AbstractPrefix.ask_text {q : ScriptPrefix} {header lits : List String} {a : AbstractPrefix q}
    (ha : q.absPrefix header lits = some a) {t : TreeScript} (hd : t.datatypes = q.script.datatypes)
    (hv : t.vars = q.script.vars) (hab : t.abstract = q.script.abstract)
    (hm : q.script.asserts.map (q.script.tab.unfold ·.id) = t.asserts.map (⟨.bool, ·⟩))
    {g : Goals q.script.tab} {goals : List (Term .bool)}
    (hg : g.ids.map (g.tab.unfold ·.id) = goals.map (⟨.bool, ·⟩)) {p : ScriptPrefix}
    (hp : a.ask g = some p) :
    ∃ v, ∃ V : Script, ({ t with asserts := t.asserts ++ goals } : TreeScript).absWith lits = some v ∧ V.HasTrees v ∧
      p.parts.text = V.text header := by
  dsimp only [ScriptPrefix.absPrefix] at ha
  split at ha
  case isFalse => cases ha
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, hlt⟩ := hc
  split at ha
  case h_1 => cases ha
  rename_i c ps hc _
  generalize TermTable.orderIds lits q.script.vars.length c.tab (lits.zip (List.drop 1 lits)) = o at ha
  obtain ⟨⟨A1, os⟩, ho⟩ := o
  cases ha
  dsimp only [AbstractPrefix.ask] at hp
  obtain ⟨G, hGle, gs, hGlt⟩ := g
  have hG : q.script.tab.Le G ∧ (∀ x ∈ gs, x.id < G.size) ∧ gs.map (G.unfold ·.id) = goals.map (⟨.bool, ·⟩) :=
    ⟨hGle, hGlt, hg⟩
  split at hp
  case h_1 => cases hp
  rename_i c2 cs hc2 _
  cases hp
  obtain ⟨td, tv, tab, tas, tsh⟩ := t
  simp only at hd hv hab hm ⊢
  subst hd hv hab
  have hm1 : (q.script.asserts.map (·.id)).map q.script.tab.unfold = tas.map (⟨.bool, ·⟩) := by
    rw [List.map_map]; exact hm
  obtain ⟨P1, hP1, hu1⟩ := Term.scodeRoots_trees _ _ _ hm1 hc.2.2
  have hmG : (gs.map (·.id)).map G.unfold = goals.map (⟨.bool, ·⟩) := by
    rw [List.map_map]; exact hG.2.2
  obtain ⟨P2, hP2, hu2⟩ := Term.scodeRoots_trees _ _ _ hmG hc2.2.2
  have hlo : os.map A1.unfold = (litOrder lits q.script.vars.length).map fun y => ⟨.bool, y⟩ := ho.2.2
  let V : TreeScript :=
    { datatypes := q.script.datatypes.map Datatype.code, vars := q.script.vars.map SmtSort.code ++ lits.map fun _ => .int,
      abstract := true, asserts := (P1 ++ P2) ++ litOrder lits q.script.vars.length,
      shows := List.range (q.script.vars.length + lits.length) }
  let abs : Script :=
    { datatypes := q.script.datatypes.map Datatype.code, vars := q.script.vars.map SmtSort.code ++ lits.map fun _ => .int,
      abstract := true, shows := List.range (q.script.vars.length + lits.length), tab := A1, asserts := ps.map (⟨·⟩) }
  have hb1 : ∀ x ∈ ps.map (⟨·⟩ : Nat → Tm .bool), x.id < A1.size := by
    simp only [List.mem_map]; rintro _ ⟨j, hj, rfl⟩; exact ho.1.lt (hc.2.1 ps rfl j hj)
  have hle : (abs.written header).script.tab.Le c2.tab := by
    have h := (TermTable.le_fork _).trans hc2.1
    dsimp only at h
    exact h
  have hle' : A1.Le c2.tab := by rwa [Script.written_script] at hle
  have hb2 : ∀ x ∈ cs.map (⟨·⟩ : Nat → Tm .bool) ++ os.map (⟨·⟩ : Nat → Tm .bool), x.id < c2.tab.size := by
    simp only [List.mem_append, List.mem_map]
    rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact hc2.2.1 cs rfl j hj
    · exact hle'.lt (ho.2.1 j hj)
  have hpsU : (ps.map (⟨·⟩ : Nat → Tm .bool)).map (c2.tab.unfold ·.id) = P1.map (⟨.bool, ·⟩) := by
    rw [List.map_map, ← hu1]
    exact List.map_congr_left fun j hj => TermTable.unfold_le (ho.1.trans hle') (hc.2.1 ps rfl j hj)
  have hcsU : (cs.map (⟨·⟩ : Nat → Tm .bool)).map (c2.tab.unfold ·.id) = P2.map (⟨.bool, ·⟩) := by
    rw [List.map_map]; exact hu2
  have hosU : (os.map (⟨·⟩ : Nat → Tm .bool)).map (c2.tab.unfold ·.id) =
      (litOrder lits q.script.vars.length).map (⟨.bool, ·⟩) := by
    rw [List.map_map, ← hlo]
    exact List.map_congr_left fun j hj => TermTable.unfold_le hle' (ho.2.1 j hj)
  refine ⟨V, { abs with tab := c2.tab, asserts := ps.map (⟨·⟩) ++ (cs.map (⟨·⟩) ++ os.map (⟨·⟩)) },
    ?_, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, Script.rebase_text abs header hb1 c2.tab hle _ hb2⟩
  · simp only [TreeScript.absWith, guard, h1, h2, Bool.not_false, ite_true, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, List.mapM_append, hP1, hP2]
    rfl
  · simp only [List.mem_append]
    rintro x (hx | hx)
    · exact hle'.lt (hb1 x hx)
    · exact hb2 x (List.mem_append.2 hx)
  · simp only [List.map_append, hpsU, hcsU, hosU, V, List.append_assoc]

theorem Script.abs_text {S : Script} {t : TreeScript} (hS : S.HasTrees t) {header lits : List String}
    {g : Goals (S.sentPrefix header lits).exact.get.script.tab} {goals : List (Term .bool)}
    (hg : g.ids.map (g.tab.unfold ·.id) = goals.map (⟨.bool, ·⟩))
    {a : AbstractPrefix (S.sentPrefix header lits).exact.get} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ v, ∃ V : Script, ({ t with asserts := t.asserts ++ goals } : TreeScript).absWith lits = some v ∧ V.HasTrees v ∧
      k.text () = V.text header := by
  unfold SentPrefix.absAsk at h
  rcases ha : (S.sentPrefix header lits).abs.get with _ | a'
  · simp [ha] at h
  rcases hp : a'.ask g with _ | p
  · simp [ha, hp] at h
  simp only [ha, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hq : (S.written header).script = S := Script.written_script _ _
  exact AbstractPrefix.ask_text ha (by change _ = (S.written header).script.datatypes; rw [hq, hS.datatypes])
    (by change _ = (S.written header).script.vars; rw [hq, hS.vars])
    (by change _ = (S.written header).script.abstract; rw [hq, hS.abstract])
    (by
      change (S.written header).script.asserts.map ((S.written header).script.tab.unfold ·.id) = _
      rw [hq]; exact hS.asserts) hg hp

end Tazuna.Smt
