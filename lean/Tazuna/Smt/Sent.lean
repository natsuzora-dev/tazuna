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

def TreeScript.keyed (s : TreeScript) (header : List String) : Keyed := (s.script.written header).keyed

/-- Goals asked after a prefix whose table is `t`: nodes of a table that keeps `t`'s. -/
structure Goals (t : TermTable) where
  tab : TermTable
  le : t.Le tab
  ids : List (Tm .bool)
  lt : ∀ x ∈ ids, x.id < tab.size

/-- Goals that are trees, interned in a fork of `t`: the bridge, for goals a lower layer built. -/
def Goals.ofTrees (t : TermTable) (goals : List (Term .bool)) : Goals t :=
  let r := t.fork.internAll goals
  ⟨r.1.1, (TermTable.le_fork _).trans r.2.1, r.1.2, r.2.2.1⟩

theorem Goals.ofTrees_trees (t : TermTable) (goals : List (Term .bool)) :
    (Goals.ofTrees t goals).ids.map ((Goals.ofTrees t goals).tab.unfold ·.id) = goals.map fun a => ⟨.bool, a.strip⟩ :=
  (t.fork.internAll goals).2.2.2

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

def TreeScript.sentPrefix (s : TreeScript) (header lits : List String) : SentPrefix := s.script.sentPrefix header lits

/-- The script `S` holds the tree script `t`: the same declarations, and at its assertions the trees of `t`'s. -/
structure Script.HasTrees (S : Script) (t : TreeScript) : Prop where
  datatypes : S.datatypes = t.datatypes
  vars : S.vars = t.vars
  abstract : S.abstract = t.abstract
  shows : S.shows = t.shows
  lt : ∀ x ∈ S.asserts, x.id < S.tab.size
  asserts : S.asserts.map (S.tab.unfold ·.id) = t.asserts.map fun a => ⟨.bool, a.strip⟩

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

/-- A tree script's assertions as a question of its own, after an empty prefix: the bridge, its goals merged first so
the interning memo finds their repeated parts by pointer. -/
def TreeScript.sharedPrefix (s : TreeScript) (header : List String) : SharedPrefix 1 :=
  let S : Script := { datatypes := s.datatypes, vars := s.vars, abstract := s.abstract, shows := s.shows }
  let walk : IdLitWalk := {}
  let sent := S.sentPrefix header walk.sorted
  let le : sent.exact.get.script.tab.Le S.tab := by
    show (S.written header).script.tab.Le S.tab
    rw [Script.written_script]; exact .refl _
  ⟨header, walk, sent, fun _ => (Goals.ofTrees S.tab (ShareCommon.shareCommon' s.asserts)).relabel le⟩

def SentPrefix.exactAsk (p : SentPrefix) (g : Goals p.exact.get.script.tab) : Keyed := (p.exact.get.ask g).keyed

/-- The goals `g` with the trees `fixes` asked after them. -/
def SentPrefix.fixedAsk (p : SentPrefix) (g : Goals p.exact.get.script.tab) (fixes : List (Term .bool)) : Keyed :=
  let q := p.exact.get.ask g
  (q.ask (Goals.ofTrees q.script.tab fixes)).keyed

def SentPrefix.absAsk (p : SentPrefix) (g : Goals p.exact.get.script.tab) :
    Option (AbstractPrefix p.exact.get × Keyed) := do
  let a ← p.abs.get
  let k ← a.ask g
  pure (a, k.keyed)

theorem ScriptPrefix.extend_tab (p : ScriptPrefix) (gs : List (Tm .bool)) : (p.extend gs).script.tab = p.script.tab := by
  rw [ScriptPrefix.extend_script]

/-- Asking the goals `g` of a written script, whose trees are `gts`, prints what writing the tree script it holds with
them would. -/
theorem Script.ask_text {S : Script} {t : TreeScript} (h : S.HasTrees t) (header : List String)
    (g : Goals (S.written header).script.tab) {gts : List (Term .bool)}
    (hg : g.ids.map (g.tab.unfold ·.id) = gts.map fun a => ⟨.bool, a.strip⟩) :
    ((S.written header).ask g).parts.text = ({ t with asserts := t.asserts ++ gts } : TreeScript).script.text header := by
  let R := TermTable.empty.internAll (t.asserts ++ gts)
  have hm : R.1.2.map (R.1.1.unfold ·.id) = (t.asserts ++ gts).map fun a => ⟨.bool, a.strip⟩ := R.2.2.2
  have hta : (R.1.2.take t.asserts.length).map (R.1.1.unfold ·.id) = t.asserts.map fun a => ⟨.bool, a.strip⟩ := by
    rw [List.map_take, hm, List.map_append, List.take_left' (by simp)]
  have hdr : (R.1.2.drop t.asserts.length).map (R.1.1.unfold ·.id) = gts.map fun a => ⟨.bool, a.strip⟩ := by
    rw [List.map_drop, hm, List.map_append, List.drop_left' (by simp)]
  have hRlt : ∀ x ∈ R.1.2, x.id < R.1.1.size := R.2.2.1
  have hrel₁ : TermTable.Rels S.tab R.1.1 (S.asserts.map (·.id)) ((R.1.2.take t.asserts.length).map (·.id)) :=
    rels_ids h.lt (fun x hx => hRlt x (List.mem_of_mem_take hx)) (by rw [h.asserts, hta])
  have hrel₂ : TermTable.Rels g.tab R.1.1 (g.ids.map (·.id)) ((R.1.2.drop t.asserts.length).map (·.id)) :=
    rels_ids g.lt (fun x hx => hRlt x (List.mem_of_mem_drop hx)) (by rw [hg, hdr])
  have h0 := PrefixRel.start (s₁ := S) (s₂ := ({ t with asserts := t.asserts ++ gts } : TreeScript).script)
    h.datatypes h.vars h.abstract h.shows header
  have h1 := h0.extend S.asserts (R.1.2.take t.asserts.length) hrel₁
  have h2 := h1.rebase g.tab g.le
  have h3 := h2.extend g.ids (R.1.2.drop t.asserts.length) (by
    simp only [ScriptPrefix.extend_tab]; exact hrel₂)
  have e : ({ t with asserts := t.asserts ++ gts } : TreeScript).script.written header =
      (((({ t with asserts := t.asserts ++ gts } : TreeScript).script.start header).extend
        (R.1.2.take t.asserts.length)).extend (R.1.2.drop t.asserts.length)) := by
    rw [← ScriptPrefix.extend_append, List.take_append_drop]; rfl
  show ((S.written header).ask g).parts.text =
    (({ t with asserts := t.asserts ++ gts } : TreeScript).script.written header).parts.text
  rw [e]
  unfold ScriptPrefix.ask Script.written
  exact h3.text

theorem Script.exact_text {S : Script} {t : TreeScript} (h : S.HasTrees t) (header lits : List String)
    (g : Goals (S.sentPrefix header lits).exact.get.script.tab) {gts : List (Term .bool)}
    (hg : g.ids.map (g.tab.unfold ·.id) = gts.map fun a => ⟨.bool, a.strip⟩) :
    ((S.sentPrefix header lits).exactAsk g).text () =
      ({ t with asserts := t.asserts ++ gts } : TreeScript).script.text header :=
  Script.ask_text h header g hg

/-- An abstract question's text is the abstract variant's of the whole script: the variant of a tree script `t` whose
assertions are the trees at the prefix's, with the trees `gts` of the question's goals added. -/
theorem AbstractPrefix.ask_text {q : ScriptPrefix} {header lits : List String} {a : AbstractPrefix q}
    (ha : q.absPrefix header lits = some a) {t : TreeScript} (hd : t.datatypes = q.script.datatypes)
    (hv : t.vars = q.script.vars) (hab : t.abstract = q.script.abstract)
    (hm : q.script.asserts.map (q.script.tab.unfold ·.id) = t.asserts.map fun c => ⟨.bool, c.strip⟩)
    {g : Goals q.script.tab} {goals : List (Term .bool)}
    (hg : g.ids.map (g.tab.unfold ·.id) = goals.map fun a => ⟨.bool, a.strip⟩) {p : ScriptPrefix}
    (hp : a.ask g = some p) :
    ∃ v, ({ t with asserts := t.asserts ++ goals } : TreeScript).absWith lits = some v ∧
      p.parts.text = v.script.text header := by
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
  have hG : q.script.tab.Le G ∧ (∀ x ∈ gs, x.id < G.size) ∧ gs.map (G.unfold ·.id) = goals.map fun a => ⟨.bool, a.strip⟩ :=
    ⟨hGle, hGlt, hg⟩
  split at hp
  case h_1 => cases hp
  rename_i c2 cs hc2 _
  cases hp
  obtain ⟨td, tv, tab, tas, tsh⟩ := t
  simp only at hd hv hab hm ⊢
  subst hd hv hab
  have hm1 : (q.script.asserts.map (·.id)).map q.script.tab.unfold = tas.map fun c => ⟨.bool, c.strip⟩ := by
    rw [List.map_map]; exact hm
  obtain ⟨P1, hP1, hu1⟩ := Term.scodeRoots_trees _ _ _ hm1 hc.2.2
  have hmG : (gs.map (·.id)).map G.unfold = goals.map fun c => ⟨.bool, c.strip⟩ := by
    rw [List.map_map]; exact hG.2.2
  obtain ⟨P2, hP2, hu2⟩ := Term.scodeRoots_trees _ _ _ hmG hc2.2.2
  have hlo : os.map A1.unfold = (litOrder lits q.script.vars.length).map fun y => ⟨.bool, y⟩ := ho.2.2
  let V : TreeScript :=
    { datatypes := q.script.datatypes.map Datatype.code, vars := q.script.vars.map SmtSort.code ++ lits.map fun _ => .int,
      abstract := true, asserts := (P1 ++ P2) ++ litOrder lits q.script.vars.length,
      shows := List.range (q.script.vars.length + lits.length) }
  refine ⟨V, ?_, ?_⟩
  · simp only [TreeScript.absWith, guard, h1, h2, Bool.not_false, ite_true, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, List.mapM_append, hP1, hP2]
    rfl
  · let abs : Script :=
      { datatypes := q.script.datatypes.map Datatype.code, vars := q.script.vars.map SmtSort.code ++ lits.map fun _ => .int,
        abstract := true, shows := List.range (q.script.vars.length + lits.length), tab := A1, asserts := ps.map (⟨·⟩) }
    let R := TermTable.empty.internAll V.asserts
    have hR : R.1.2.map (R.1.1.unfold ·.id) = V.asserts.map fun a => ⟨.bool, a.strip⟩ := R.2.2.2
    have hta : (R.1.2.take P1.length).map (R.1.1.unfold ·.id) = P1.map fun a => ⟨.bool, a.strip⟩ := by
      rw [List.map_take, hR]; simp [V, List.take_left']
    have hdr : (R.1.2.drop P1.length).map (R.1.1.unfold ·.id) =
        (P2 ++ litOrder lits q.script.vars.length).map fun a => ⟨.bool, a.strip⟩ := by
      rw [List.map_drop, hR]; simp [V, List.drop_left']
    have hRlt : ∀ x ∈ R.1.2, x.id < R.1.1.size := R.2.2.1
    have hb1 : ∀ x ∈ ps.map (⟨·⟩ : Nat → Tm .bool), x.id < A1.size := by
      simp only [List.mem_map]; rintro _ ⟨j, hj, rfl⟩; exact ho.1.lt (hc.2.1 ps rfl j hj)
    have hrel₁ : TermTable.Rels A1 R.1.1 ((ps.map (⟨·⟩ : Nat → Tm .bool)).map (·.id))
        ((R.1.2.take P1.length).map (·.id)) :=
      rels_ids hb1 (fun x hx => hRlt x (List.mem_of_mem_take hx)) (by
        rw [hta, List.map_map, ← hu1]
        exact List.map_congr_left fun j hj => TermTable.unfold_le ho.1 (hc.2.1 ps rfl j hj))
    have hle : abs.tab.Le c2.tab := by
      have h := (TermTable.le_fork _).trans hc2.1
      dsimp only at h
      rwa [Script.written_script] at h
    have hb2 : ∀ x ∈ cs.map (⟨·⟩ : Nat → Tm .bool) ++ os.map (⟨·⟩ : Nat → Tm .bool), x.id < c2.tab.size := by
      simp only [List.mem_append, List.mem_map]
      rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hc2.2.1 cs rfl j hj
      · exact hle.lt (ho.2.1 j hj)
    have hcsU : (cs.map (⟨·⟩ : Nat → Tm .bool)).map (c2.tab.unfold ·.id) = P2.map fun a => ⟨.bool, a.strip⟩ := by
      rw [List.map_map]; exact hu2
    have hosU : (os.map (⟨·⟩ : Nat → Tm .bool)).map (c2.tab.unfold ·.id) =
        (litOrder lits q.script.vars.length).map fun a => ⟨.bool, a.strip⟩ := by
      rw [List.map_map, show (litOrder lits q.script.vars.length).map (fun a => (⟨.bool, a.strip⟩ : Σ s, Term s)) =
        ((litOrder lits q.script.vars.length).map Term.strip).map (⟨.bool, ·⟩) by rw [List.map_map]; rfl,
        litOrder_strip, ← hlo]
      exact List.map_congr_left fun j hj => TermTable.unfold_le hle (ho.2.1 j hj)
    have hrel₂ : TermTable.Rels c2.tab R.1.1
        ((cs.map (⟨·⟩ : Nat → Tm .bool) ++ os.map (⟨·⟩ : Nat → Tm .bool)).map (·.id))
        ((R.1.2.drop P1.length).map (·.id)) :=
      rels_ids hb2 (fun x hx => hRlt x (List.mem_of_mem_drop hx)) (by
        rw [hdr, List.map_append, List.map_append, hcsU, hosU])
    have h0 := PrefixRel.start (s₁ := abs) (s₂ := V.script) rfl rfl rfl rfl header
    have h1 := h0.extend (ps.map (⟨·⟩)) (R.1.2.take P1.length) hrel₁
    have h2 := h1.rebase c2.tab (by rw [ScriptPrefix.extend_tab]; exact hle)
    have h3 := h2.extend (cs.map (⟨·⟩) ++ os.map (⟨·⟩)) (R.1.2.drop P1.length) (by
      simp only [ScriptPrefix.extend_tab, ScriptPrefix.rebase_tab]; exact hrel₂)
    have e : V.script.written header = ((V.script.start header).extend (R.1.2.take P1.length)).extend
        (R.1.2.drop P1.length) := by
      rw [← ScriptPrefix.extend_append, List.take_append_drop]; rfl
    show _ = (V.script.written header).parts.text
    rw [e]
    exact h3.text


theorem Script.abs_text {S : Script} {t : TreeScript} (hS : S.HasTrees t) {header lits : List String}
    {g : Goals (S.sentPrefix header lits).exact.get.script.tab} {goals : List (Term .bool)}
    (hg : g.ids.map (g.tab.unfold ·.id) = goals.map fun a => ⟨.bool, a.strip⟩)
    {a : AbstractPrefix (S.sentPrefix header lits).exact.get} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk g = some (a, k)) :
    ∃ v, ({ t with asserts := t.asserts ++ goals } : TreeScript).absWith lits = some v ∧
      k.text () = v.script.text header := by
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

/-- The empty prefix of a tree script holds the tree script without its assertions. -/
theorem TreeScript.empty_hasTrees (e : TreeScript) :
    ({ datatypes := e.datatypes, vars := e.vars, abstract := e.abstract, shows := e.shows } : Script).HasTrees
      { e with asserts := [] } :=
  ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩

theorem TreeScript.sharedPrefix_sent (e : TreeScript) (header : List String) (i : Fin 1) :
    ∃ lits, ((e.sharedPrefix header).sentFor i).1 =
      ({ datatypes := e.datatypes, vars := e.vars, abstract := e.abstract, shows := e.shows } : Script).sentPrefix
        header lits := ⟨_, SentPrefix.relit_of _ _ _ _⟩

theorem TreeScript.sharedPrefix_trees (e : TreeScript) (header : List String) (i : Fin 1) :
    ((e.sharedPrefix header).sentFor i).2.ids.map (((e.sharedPrefix header).sentFor i).2.tab.unfold ·.id) =
      e.asserts.map fun a => ⟨.bool, a.strip⟩ := by
  obtain ⟨i, hi⟩ := i
  obtain rfl : i = 0 := by omega
  exact (Goals.ofTrees_trees _ _).trans (by simp [ShareCommon.shareCommon'])

/-- A tree script sent as a question of its own prints its text. -/
theorem whole_exact_text (e : TreeScript) (header : List String) (i : Fin 1) :
    (((e.sharedPrefix header).sentFor i).1.exactAsk ((e.sharedPrefix header).sentFor i).2).text () =
      e.script.text header :=
  (Script.exact_text e.empty_hasTrees header [] ((e.sharedPrefix header).sentFor i).2
    (e.sharedPrefix_trees header i)).trans (by simp)

/-- A tree script sent as a question of its own and answered by its abstract variant prints the variant's text. -/
theorem whole_abs_text {e : TreeScript} {header : List String} {i : Fin 1}
    {a : AbstractPrefix ((e.sharedPrefix header).sentFor i).1.exact.get} {k : Keyed}
    (h : ((e.sharedPrefix header).sentFor i).1.absAsk ((e.sharedPrefix header).sentFor i).2 = some (a, k)) :
    ∃ lits v, e.absWith lits = some v ∧ k.text () = v.script.text header := by
  have ht := e.sharedPrefix_trees header i
  obtain ⟨lits, hl⟩ := e.sharedPrefix_sent header i
  revert a h ht
  generalize ((e.sharedPrefix header).sentFor i) = r at hl
  obtain ⟨p, g⟩ := r
  dsimp only at hl ⊢
  subst hl
  intro a h ht
  obtain ⟨v, hv, hk⟩ := Script.abs_text e.empty_hasTrees ht h
  exact ⟨lits, v, by simpa using hv, hk⟩

end Tazuna.Smt
