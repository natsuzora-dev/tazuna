import Tazuna.Smt.Cut

/-! A question asked in fewer facts. Most answers need few of a question's assertions, and z3 takes longer the more it is
told. A fact is told where the goal reads every place it is about. -/

namespace Tazuna.Smt

/-- The assertions `xs` of `t`, in the model that `N` reads. -/
def Sorts.AllHold (σ : Sorts) (t : TermTable) (xs : List (Tm .bool)) (N : SolverModel) : Prop :=
  σ.Fits N ∧ ∀ x ∈ xs, t.Holds (σ.source N N.params) x

/-- The sorts with the variables `more` after them. -/
def Sorts.and (σ : Sorts) (more : List SmtSort) : Sorts := { σ with vars := σ.vars ++ more.toArray }

theorem Sorts.of_append (dts : List Datatype) (vars more : List SmtSort) :
    Sorts.of dts (vars ++ more) = (Sorts.of dts vars).and more := by
  simp [Sorts.of, Sorts.and]

theorem Sorts.Fits.of_and {σ : Sorts} {more : List SmtSort} {N : SolverModel} (h : (σ.and more).Fits N) : σ.Fits N where
  sorted := ⟨fun n s hn => h.sorted.1 n s (by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hn
    simp only [Sorts.and, Array.toList_append]
    rw [List.getElem?_append_left hl, hn]), h.sorted.2⟩
  other := h.other

/-- What was found for a question's terms holds in a question of more terms and variables. -/
theorem Look.Answers.from {σ : Sorts} {more : List SmtSort} {t t' F : TermTable} (h : t.Le t') {q : Look} {r : Nat}
    (ha : q.Answers σ t F r) : q.Answers (σ.and more) t' F r := by
  obtain ⟨hr, ha⟩ := ha
  match q, ha with
  | .term as i, ⟨has, hi, hs, hd⟩ =>
    exact ⟨hr, has, h.lt hi, hs.trans (TermTable.sortAt_le h hi).symm, fun N hN ps hp =>
      (TermTable.den_le h _ hi).trans (hd N hN.of_and ps hp)⟩
  | .node .., ⟨hn, hs, hd⟩ => exact ⟨hr, hn, hs, fun N hN => hd N hN.of_and⟩

/-- The terms read before, as a question of its own adds to them. -/
def Reads.fork {σ : Sorts} {t t' : TermTable} (S : Reads σ t) (more : List SmtSort) (h : t.Le t') :
    {S' : Reads (σ.and more) t' // S.tab.Le S'.tab} :=
  have hf := TermTable.le_fork S.tab
  ⟨⟨S.tab.fork, fun i n hg N hN => by
      rw [TermTable.get?_fork] at hg
      rw [TermTable.den_le hf N (TermTable.get?_lt hg)]; exact S.good i n hg N hN.of_and,
    S.own.weaken fun _ _ ha => (ha.from h).le hf, .empty⟩, hf⟩

namespace Reads
variable {σ : Sorts}

/-- The assertions `xs`, read. -/
def readAll {t : TermTable} (P : SolverModel → Prop) : {S : Reads σ t} → (xs : List (Tm .bool)) →
    (∀ x ∈ xs, x.Valid t ∧ ∀ N, P N → t.Holds (σ.source N N.params) x) → Each (Claim.Of σ P S.tab) →
    S.Found fun S' => Each (Claim.Of σ P S'.tab)
  | _, [], _, o => .pure o
  | _, x :: xs, h, o =>
    have hx := h x (.head _)
    (look #[] (by simp) (⟨x.id, hx.1⟩ : TmIn t .bool)).bind fun _ hle r =>
    readAll P xs (fun y hy => h y (.tail _ hy)) ((o.weaken fun _ hi => hi.le hle).push ⟨r.1.id, true⟩ ⟨r.1.valid, fun N hN hP => by
        obtain ⟨b, hb⟩ := isBool r.1 hN
        have := hx.2 N hP
        rw [TermTable.Holds, r.2 N hN N.params (by simp [Args])] at this
        change (r.1.den N).toBool = true at this
        rw [hb] at this
        exact hb.trans (congrArg _ this)⟩)

/-- What the claims `xs` say outright: a term that says one thing or another is one claim. -/
def outright {t : TermTable} {P : SolverModel → Prop} (S : Reads σ t) (xs : Each (Claim.Of σ P S.tab)) : In (AllIn (Claim.Of σ P)) S.tab :=
  xs.1.attach.foldl (fun (o : In (AllIn (Claim.Of σ P)) S.tab) (i : {i // i ∈ xs.1}) =>
    have hi := xs.2 i.1 i.2
    let c := S.claims ⟨i.1.term, hi.1⟩ i.1.holds ⟨o.val, fun g hg => (o.valid g hg).1⟩
    ⟨c.1.val, fun g hg => ⟨c.1.valid g hg, fun N hN hP => (c.2 N hN).2 ⟨hi.2 N hN hP, fun g hg => (o.valid g hg).2 N hN hP⟩ g hg⟩⟩)
    ⟨[], nofun⟩

/-- The facts the assertions `xs` say. -/
def facts {t : TermTable} (P : SolverModel → Prop) {S : Reads σ t} (xs : List (Tm .bool))
    (h : ∀ x ∈ xs, x.Valid t ∧ ∀ N, P N → t.Holds (σ.source N N.params) x) : S.Found fun S' => Each (Fact.Of σ P S'.tab) :=
  (readAll P xs h .empty).bind fun S' _ is =>
  let fs := is.1.attach.foldl (fun o (i : {i // i ∈ is.1}) =>
    have hi := is.2 i.1 i.2
    S'.split ⟨i.1.term, hi.1⟩ i.1.holds ⟨[], nofun⟩ (fun N hN hP _ => hi.2 N hN hP) o) .empty
  .pure (Units.settle fs.1.size .empty fs)

end Reads

/-- The facts of the assertions a step's questions share, read once for all of them, and what says how far the step got. -/
structure Known (σ : Sorts) (t : TermTable) (context : List (Tm .bool)) where
  reads : Reads σ t
  facts : Each (Stated.Of σ (σ.AllHold t context) reads.tab)
  progress : Std.HashSet Claim
  numbered : Numbered

/-- The facts of `context`; none where one of its terms cannot be read in places. -/
def Known.of (σ : Sorts) (t : TermTable) (context progress : List (Tm .bool)) (hc : ∀ x ∈ context, x.Valid t)
    (hp : ∀ x ∈ progress, x.Valid t) : Option (Known σ t context) := do
  let r ← Reads.facts (S := .start σ t) (σ.AllHold t context) context fun x hx => ⟨hc x hx, fun _ h => h.2 x hx⟩
  let s ← Reads.stateAll r.val.1.toList (fun f hf => r.val.2 f (Array.mem_toList_iff.1 hf)) ⟨#[], #[], {}, {}⟩ {} .empty
  let p ← Reads.readAll (S := s.reads) (σ.AllHold t progress) progress (fun x hx => ⟨hp x hx, fun _ h => h.2 x hx⟩) .empty
  return ⟨p.reads, s.val.1.weaken fun _ h => h.le p.le, .ofList (p.reads.outright p.val).val, s.val.2⟩

/-- Claims that hold, as they simplify facts and as facts. -/
def Claims.known {σ : Sorts} {P : SolverModel → Prop} {F : TermTable} (c : In (AllIn (Claim.Of σ P)) F) :
    Units σ P F × Each (Fact.Of σ P F) :=
  c.val.attach.foldl (fun (u, o) (g : {g // g ∈ c.val}) =>
    have hg := c.valid g.1 g.2
    (u.set g.1 () hg, o.push ⟨[], g.1⟩ ⟨nofun, hg.1, fun N hN hP _ => hg.2 N hN hP⟩)) (.empty, .empty)

/-- `xs` where `u` holds: those that lose no guard, as they were stated, and those that do, to state again. -/
def Units.cut {σ : Sorts} {P : SolverModel → Prop} {F : TermTable} (u : Units σ P F) (xs : Each (Stated.Of σ P F)) :
    Each (Stated.Of σ P F) × Each (Fact.Of σ P F) :=
  xs.1.attach.foldl (fun (same, new) x =>
    have hx := xs.2 x.1 x.2
    match u.less x.1.fact hx.fact with
    | none => (same, new)
    | some f => if f.1.guards.length = x.1.fact.guards.length then (same.push x.1 hx, new) else (same, new.push f.1 f.2)) (.empty, .empty)

/-- A fact that follows from `P` follows from what says more. -/
theorem Stated.Of.mono {σ : Sorts} {more : List SmtSort} {P P' : SolverModel → Prop} {F : TermTable} (h : ∀ N, P' N → P N)
    {f : Stated} (hf : f.Of σ P F) : f.Of (σ.and more) P' F where
  fact := ⟨hf.fact.guards, hf.fact.leaf, fun N hN hP => hf.fact.means N hN.of_and (h N hP)⟩
  term := ⟨hf.term.1, fun N hN hP => hf.term.2 N hN.of_and (h N hP)⟩

/-- What a question that uses `u` keeps of `F`: places in the order of their paths and strings in their own, so that nothing
else the service has moves them. -/
def Numbered.cut (w : Numbered) (u : Uses) (F : TermTable) : Option (Cut F) :=
  let named {α : Type} (xs : Array α) (bits : Nat) : Array α := (xs.zipIdx.filter fun x => bits.testBit x.2).map (·.1)
  let places := ((named w.places u.places).qsort (·.1 < ·.1)).map (·.2)
  if h : ∀ i ∈ places, i < F.size then some ⟨places, h, (named w.strings u.strings).qsort (· < ·)⟩ else none

/-- What z3 is asked first of `goals`, which read the variables `more` too: the goals, and the known facts whose places the
goals all read. -/
def Known.ask {σ : Sorts} {t t' : TermTable} {context : List (Tm .bool)} (K : Known σ t context) (more : List SmtSort)
    (hle : t.Le t') (hc : ∀ x ∈ context, x.Valid t) (goals : List (Tm .bool)) (hg : ∀ x ∈ goals, x.Valid t') :
    Option (Implied ((σ.and more).AllHold t' (context ++ goals))) := do
  let P := (σ.and more).AllHold t' (context ++ goals)
  have hP : ∀ N, P N → σ.AllHold t context N := fun N h =>
    ⟨h.1.of_and, fun x hx => (TermTable.Holds.le hle (hc x hx).1).1 (h.2 x (List.mem_append_left _ hx))⟩
  let S := K.reads.fork more hle
  let r ← Reads.readAll (S := S.1) P goals (fun x hx => ⟨hg x hx, fun _ h => h.2 x (List.mem_append_right _ hx)⟩) .empty
  let (units, facts) := Claims.known (r.reads.outright r.val)
  let goal := facts.filter fun f => !K.progress.contains f.leaf
  let sofar := facts.filter fun f => K.progress.contains f.leaf
  let (same, new) := units.cut (K.facts.weaken fun _ h => (h.le (S.2.trans r.le)).mono hP)
  let g ← Reads.stateAll (S := r.reads) goal.1.toList (fun f hf => goal.2 f (Array.mem_toList_iff.1 hf)) K.numbered.fork {} .empty
  let k ← Reads.stateAll (S := g.reads) (new.1 ++ sofar.1).toList (fun f hf => by
    rcases Array.mem_append.1 (Array.mem_toList_iff.1 hf) with hf | hf
    · exact (new.2 f hf).le g.le
    · exact (sofar.2 f hf).le g.le) g.val.2 {} (same.weaken fun _ h => h.le g.le)
  let goal := g.val.1.weaken fun _ h => h.le k.le
  let read := goal.1.foldl (· ||| ·.uses.places) 0
  let told := k.val.1.filter fun f => f.uses.places ||| read == read
  let all := goal.1 ++ told.1
  let C ← k.val.2.cut (all.foldl (·.and ·.uses) ⟨0, 0⟩) k.reads.tab
  let draft ← Cut.say (dts := σ.dts.toList) (K := C) (P := P) (all.toList.map (·.term)) fun i hi => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hi
    have hf := ((Array.mem_append.1 (Array.mem_toList_iff.1 hf)).elim (goal.2 _) (told.2 _)).term
    exact ⟨hf.1.1, hf.1.2, fun N h => hf.2 N h.1 h⟩
  return draft.script fun N h => ⟨h.1.sorted.2, fun i hi => Reads.has (S := k.reads) ⟨i, hi, rfl⟩ h.1⟩

end Tazuna.Smt
