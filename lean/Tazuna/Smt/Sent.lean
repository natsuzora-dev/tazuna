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

/-- `p` with `goals` added, interned in a fork of its table. -/
def ScriptPrefix.ask (p : ScriptPrefix) (goals : List (Term .bool)) : ScriptPrefix :=
  let r := p.script.tab.fork.internAll goals
  (p.rebase r.1.1 ((TermTable.le_fork _).trans r.2.1)).extend r.1.2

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

/-- The question of `goals` after the variant: the goals interned after `q`, as the exact question has them, and
their variants coded in a fork of the variant's table from the variant's memo. -/
def AbstractPrefix.ask {q : ScriptPrefix} (a : AbstractPrefix q) (goals : List (Term .bool)) : Option ScriptPrefix :=
  match q.script.tab.fork.internAll goals with
  | ⟨(G, gs), hG⟩ =>
    match (⟨a.pre.script.tab.fork, a.memo, a.ok.le ((TermTable.le_fork _).trans hG.1) (TermTable.le_fork _)⟩ :
        SCoding q.script.datatypes q.script.vars (litVar a.lits q.script.vars.length) G).codeRoots _ _ _
        (gs.map (·.id)) (by simpa using hG.2.1) with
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

theorem TreeScript.script_hasTrees (s : TreeScript) : s.script.HasTrees s :=
  ⟨rfl, rfl, rfl, rfl, (TermTable.empty.internAll s.asserts).2.2.1, (TermTable.empty.internAll s.asserts).2.2.2⟩

/-- A prefix that `n` questions share, kept to send them after it: the literal walk after the prefix, the prefix as
sent with its own literals, and the questions' goals. The prefix's assertions and the goals are merged together
(`ShareCommon.shareCommon'`) only for the interning bridge, whose memo finds a goal's repeated parts by pointer.
A question's literals are its whole script's, so a question whose goals add a literal gets an abstract variant of its
own; its exact prefix is the shared one. -/
structure SharedPrefix (n : Nat) where
  header : List String
  walk : LitWalk
  sent : SentPrefix
  /-- Each question's goals, merged with the prefix, in the questions' order. -/
  asks : Vector (List (Term .bool)) n

def TreeScript.sharedPrefix (s : TreeScript) (header : List String) (asks : List (List (Term .bool))) :
    SharedPrefix asks.length :=
  let merged := ShareCommon.shareCommon' (s.asserts, asks)
  let pre := { s with asserts := merged.1 }
  let walk := LitWalk.add ({}, {}) pre.asserts
  ⟨header, walk, pre.sentPrefix header walk.lits, ⟨merged.2.toArray, by simp [merged, ShareCommon.shareCommon']⟩⟩

/-- The prefix that question `i` is asked after, with its whole script's literals, and its goals. -/
def SharedPrefix.sentFor {n : Nat} (p : SharedPrefix n) (i : Fin n) : SentPrefix × List (Term .bool) :=
  let gs := p.asks[i]
  let lits := (p.walk.add gs).lits
  (if lits = p.walk.lits then p.sent else .of p.sent.exact p.header lits, gs)

/-- Sending question `i` after a shared prefix sends what its whole script's own prefix would. -/
theorem TreeScript.sentFor_eq (s : TreeScript) (header : List String) (asks : List (List (Term .bool)))
    (i : Fin asks.length) :
    (s.sharedPrefix header asks).sentFor i =
      (s.sentPrefix header ({ s with asserts := s.asserts ++ asks[i] } : TreeScript).lits, asks[i]) := by
  have e : ({ s with asserts := s.asserts ++ asks[i] } : TreeScript).lits =
      (LitWalk.add (LitWalk.add ({}, {}) s.asserts) asks[i]).lits := by
    simp only [TreeScript.lits, LitWalk.add, List.foldl_append]
  have hg : (s.sharedPrefix header asks).asks[i] = asks[i] := by
    simp [TreeScript.sharedPrefix, ShareCommon.shareCommon']
  unfold SharedPrefix.sentFor
  dsimp only
  rw [hg]
  split
  · rename_i h
    simp only [TreeScript.sharedPrefix, ShareCommon.shareCommon'] at h ⊢
    rw [e, h]
  · simp only [TreeScript.sharedPrefix, ShareCommon.shareCommon', e]
    rfl

def SentPrefix.exactAsk (p : SentPrefix) (goals : List (Term .bool)) : Keyed := (p.exact.get.ask goals).keyed

def SentPrefix.fixedAsk (p : SentPrefix) (goals fixes : List (Term .bool)) : Keyed :=
  (p.exact.get.ask (goals ++ fixes)).keyed

def SentPrefix.absAsk (p : SentPrefix) (goals : List (Term .bool)) : Option (AbstractPrefix p.exact.get × Keyed) := do
  let a ← p.abs.get
  let k ← a.ask goals
  pure (a, k.keyed)

theorem ScriptPrefix.extend_tab (p : ScriptPrefix) (gs : List (Tm .bool)) : (p.extend gs).script.tab = p.script.tab := by
  rw [ScriptPrefix.extend_script]

/-- Asking `goals` of a written script prints what writing the tree script it holds with them would. -/
theorem Script.ask_text {S : Script} {t : TreeScript} (h : S.HasTrees t) (header : List String)
    (goals : List (Term .bool)) :
    ((S.written header).ask goals).parts.text = ({ t with asserts := t.asserts ++ goals } : TreeScript).script.text header := by
  let R := TermTable.empty.internAll (t.asserts ++ goals)
  let G := (S.written header).script.tab.fork.internAll goals
  have hm : R.1.2.map (R.1.1.unfold ·.id) = (t.asserts ++ goals).map fun a => ⟨.bool, a.strip⟩ := R.2.2.2
  have hta : (R.1.2.take t.asserts.length).map (R.1.1.unfold ·.id) = t.asserts.map fun a => ⟨.bool, a.strip⟩ := by
    rw [List.map_take, hm, List.map_append, List.take_left' (by simp)]
  have hdr : (R.1.2.drop t.asserts.length).map (R.1.1.unfold ·.id) = goals.map fun a => ⟨.bool, a.strip⟩ := by
    rw [List.map_drop, hm, List.map_append, List.drop_left' (by simp)]
  have hRlt : ∀ x ∈ R.1.2, x.id < R.1.1.size := R.2.2.1
  have hrel₁ : TermTable.Rels S.tab R.1.1 (S.asserts.map (·.id)) ((R.1.2.take t.asserts.length).map (·.id)) :=
    rels_ids h.lt (fun x hx => hRlt x (List.mem_of_mem_take hx)) (by rw [h.asserts, hta])
  have hle : (S.written header).script.tab.Le G.1.1 := (TermTable.le_fork _).trans G.2.1
  have hrel₂ : TermTable.Rels G.1.1 R.1.1 (G.1.2.map (·.id)) ((R.1.2.drop t.asserts.length).map (·.id)) :=
    rels_ids G.2.2.1 (fun x hx => hRlt x (List.mem_of_mem_drop hx)) (by rw [G.2.2.2, hdr])
  have h0 := PrefixRel.start (s₁ := S) (s₂ := ({ t with asserts := t.asserts ++ goals } : TreeScript).script)
    h.datatypes h.vars h.abstract h.shows header
  have h1 := h0.extend S.asserts (R.1.2.take t.asserts.length) hrel₁
  have h2 := h1.rebase G.1.1 hle
  have h3 := h2.extend G.1.2 (R.1.2.drop t.asserts.length) (by
    simp only [ScriptPrefix.extend_tab]; exact hrel₂)
  have e : ({ t with asserts := t.asserts ++ goals } : TreeScript).script.written header =
      (((({ t with asserts := t.asserts ++ goals } : TreeScript).script.start header).extend
        (R.1.2.take t.asserts.length)).extend (R.1.2.drop t.asserts.length)) := by
    rw [← ScriptPrefix.extend_append, List.take_append_drop]; rfl
  show ((S.written header).ask goals).parts.text =
    (({ t with asserts := t.asserts ++ goals } : TreeScript).script.written header).parts.text
  rw [e]
  unfold ScriptPrefix.ask Script.written
  exact h3.text

theorem Script.exact_text {S : Script} {t : TreeScript} (h : S.HasTrees t) (header lits : List String)
    (goals : List (Term .bool)) :
    ((S.sentPrefix header lits).exactAsk goals).text () =
      ({ t with asserts := t.asserts ++ goals } : TreeScript).script.text header :=
  Script.ask_text h header goals

theorem exact_text (s : TreeScript) (header lits : List String) (goals : List (Term .bool)) :
    ((s.sentPrefix header lits).exactAsk goals).text () = ({ s with asserts := s.asserts ++ goals } : TreeScript).script.text header :=
  Script.exact_text s.script_hasTrees header lits goals

/-- An abstract question's text is the abstract variant's of the whole script: the variant of a tree script `t` whose
assertions are the trees at the prefix's, with the question's goals added. -/
theorem AbstractPrefix.ask_text {q : ScriptPrefix} {header lits : List String} {a : AbstractPrefix q}
    (ha : q.absPrefix header lits = some a) {t : TreeScript} (hd : t.datatypes = q.script.datatypes)
    (hv : t.vars = q.script.vars) (hab : t.abstract = q.script.abstract)
    (hm : q.script.asserts.map (q.script.tab.unfold ·.id) = t.asserts.map fun c => ⟨.bool, c.strip⟩)
    {goals : List (Term .bool)} {p : ScriptPrefix} (hp : a.ask goals = some p) :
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
  generalize q.script.tab.fork.internAll goals = G' at hp
  obtain ⟨⟨G, gs⟩, hG⟩ := G'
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
    {goals : List (Term .bool)} {a : AbstractPrefix (S.sentPrefix header lits).exact.get} {k : Keyed}
    (h : (S.sentPrefix header lits).absAsk goals = some (a, k)) :
    ∃ v, ({ t with asserts := t.asserts ++ goals } : TreeScript).absWith lits = some v ∧
      k.text () = v.script.text header := by
  unfold SentPrefix.absAsk at h
  rcases ha : (S.sentPrefix header lits).abs.get with _ | a'
  · simp [ha] at h
  rcases hp : a'.ask goals with _ | p
  · simp [ha, hp] at h
  simp only [ha, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hq : (S.written header).script = S := Script.written_script _ _
  exact AbstractPrefix.ask_text ha (by change _ = (S.written header).script.datatypes; rw [hq, hS.datatypes])
    (by change _ = (S.written header).script.vars; rw [hq, hS.vars])
    (by change _ = (S.written header).script.abstract; rw [hq, hS.abstract])
    (by
      change (S.written header).script.asserts.map ((S.written header).script.tab.unfold ·.id) = _
      rw [hq]; exact hS.asserts) hp

theorem abs_text {s : TreeScript} {header lits : List String} {goals : List (Term .bool)}
    {a : AbstractPrefix (s.sentPrefix header lits).exact.get} {k : Keyed}
    (h : (s.sentPrefix header lits).absAsk goals = some (a, k)) :
    ∃ v, ({ s with asserts := s.asserts ++ goals } : TreeScript).absWith lits = some v ∧
      k.text () = v.script.text header :=
  Script.abs_text s.script_hasTrees h

theorem whole_exact_text (e : TreeScript) (header lits : List String) :
    ((({ e with asserts := [] } : TreeScript).sentPrefix header lits).exactAsk e.asserts).text () = e.script.text header :=
  exact_text _ header lits e.asserts

theorem whole_abs_text {e : TreeScript} {header lits : List String}
    {a : AbstractPrefix (({ e with asserts := [] } : TreeScript).sentPrefix header lits).exact.get} {k : Keyed}
    (h : (({ e with asserts := [] } : TreeScript).sentPrefix header lits).absAsk e.asserts = some (a, k)) :
    ∃ v, e.absWith lits = some v ∧ k.text () = v.script.text header := abs_text h

end Tazuna.Smt
