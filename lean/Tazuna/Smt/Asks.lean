import Tazuna.Smt.Example
import Tazuna.Smt.Sent

/-! A question asked as facts about places. Most answers need few of them, and z3 takes longer the more it is told, so it is told
first those whose places the goal reads, and all of them where that leaves some out and does not settle it. -/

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

/-- What the assertions `context`, which a step's questions share, say in places, read once for all of them, and what says how far the
step got. -/
structure Context (σ : Sorts) (t : TermTable) (context : List (Tm .bool)) where
  valid : ∀ x ∈ context, x.Valid t
  reads : Reads σ t
  facts : Each (Stated.Of σ (σ.AllHold t context) reads.tab)
  progress : Std.HashSet Claim
  numbered : Numbered reads.tab

/-- What `context` says, read after what `S` has read; none where one of its terms cannot be read in places. -/
def Context.of {σ : Sorts} {t : TermTable} (S : Reads σ t) (context progress : List (Tm .bool)) (hc : ∀ x ∈ context, x.Valid t)
    (hp : ∀ x ∈ progress, x.Valid t) : Option (Context σ t context) := do
  let r ← Reads.facts (S := S) (σ.AllHold t context) context fun x hx => ⟨hc x hx, fun _ h => h.2 x hx⟩
  let s ← Reads.stateAll r.val.1.toList (fun f hf => r.val.2 f (Array.mem_toList_iff.1 hf)) .empty {} .empty
  let p ← Reads.readAll (S := s.reads) (σ.AllHold t progress) progress (fun x hx => ⟨hp x hx, fun _ h => h.2 x hx⟩) .empty
  return ⟨hc, p.reads, s.val.1.weaken fun _ h => h.le p.le, .ofList (p.reads.outright p.val).val, s.val.2.le p.le⟩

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

/-- The places in the order of their paths and the strings in their own, of those that `u` uses: nothing else that the service has
moves them. -/
def Numbered.named {F : TermTable} (w : Numbered F) (u : Uses) : Each fun x : Origin × Nat => x.2 < F.size :=
  let used {α : Type} {R : α → Prop} (xs : Each R) (bits : Nat) : List {x // R x} :=
    (xs.1.attach.zipIdx.filter fun x => bits.testBit x.2).toList.map fun x => ⟨x.1.1, xs.2 _ x.1.2⟩
  let text (i : Nat) := match F.litAt? i with
    | some (.str x) => x.val
    | _ => ""
  let places := (used w.places u.places).toArray.qsort (·.1.1 < ·.1.1)
  let strings := ((used w.strings u.strings).map fun x => (text x.1, x)).toArray.qsort (·.1 < ·.1)
  strings.foldl (fun o x => o.push (.text, x.2.1) x.2.2) (places.foldl (fun o x => o.push (.place x.1.1, x.1.2) x.2) .empty)

/-- What z3 is told of a question that `P` answers yes, and what values the question's variables have in z3's model. -/
structure Told (P : SolverModel → Prop) where
  means : Implied P
  values : List (Nat × Val) → Option (List (Nat × Val))

/-- What z3 is sent. -/
def Told.keyed {P : SolverModel → Prop} (q : Told P) (header : List String) : Keyed := (q.means.script.written header).keyed

theorem Told.keyed_text {P : SolverModel → Prop} (q : Told P) (header : List String) :
    (q.keyed header).text () = q.means.script.text header := rfl

/-- How z3 is asked a question: first in part, then whole, which is none where the part was all of it. -/
structure Asks (P : SolverModel → Prop) where
  first : Told P
  whole : Unit → Option (Told P)

/-- What a question says in places: its goal's own facts, then the others. -/
structure Facts (σ : Sorts) (P : SolverModel → Prop) where
  {t : TermTable}
  reads : Reads σ t
  numbered : Numbered reads.tab
  goal : Each (Stated.Of σ P reads.tab)
  others : Each (Stated.Of σ P reads.tab)

/-- What `goals`, which read the variables `more` too, and `context` say. -/
def Context.with {σ : Sorts} {t t' : TermTable} {context : List (Tm .bool)} (C : Context σ t context) (more : List SmtSort)
    (hle : t.Le t') (goals : List (Tm .bool)) (hg : ∀ x ∈ goals, x.Valid t') :
    Option (Facts (σ.and more) ((σ.and more).AllHold t' (context ++ goals))) := do
  let P := (σ.and more).AllHold t' (context ++ goals)
  have hP : ∀ N, P N → σ.AllHold t context N := fun _ h =>
    ⟨h.1.of_and, fun x hx => (TermTable.Holds.le hle (C.valid x hx).1).1 (h.2 x (List.mem_append_left _ hx))⟩
  let S := C.reads.fork more hle
  let r ← Reads.readAll (S := S.1) P goals (fun x hx => ⟨hg x hx, fun _ h => h.2 x (List.mem_append_right _ hx)⟩) .empty
  let (units, facts) := Claims.known (r.reads.outright r.val)
  let goal := facts.filter fun f => !C.progress.contains f.leaf
  let sofar := facts.filter fun f => C.progress.contains f.leaf
  let g ← Reads.stateAll (S := r.reads) goal.1.toList (fun f hf => goal.2 f (Array.mem_toList_iff.1 hf)) (C.numbered.fork.le (S.2.trans r.le)) {} .empty
  let (same, new) := units.cut (C.facts.weaken fun _ h => (h.le (S.2.trans r.le)).mono hP)
  let o ← Reads.stateAll (S := g.reads) (sofar.1 ++ new.1).toList (fun f hf => (Array.mem_append.1 (Array.mem_toList_iff.1 hf)).elim
    (fun hf => (sofar.2 f hf).le g.le) fun hf => (new.2 f hf).le g.le) g.val.2 {} (same.weaken fun _ h => h.le g.le)
  return ⟨o.reads, o.val.2, g.val.1.weaken fun _ h => h.le o.le, o.val.1⟩

/-- How z3 is told the facts `xs` of a question that `P'` answers yes. -/
def Facts.tell {σ : Sorts} {P P' : SolverModel → Prop} (Q : Facts σ P) (hP : ∀ N, P N → σ.Fits N)
    (h : ∀ M, P' M → ∃ N, P N) (xs : Each (Stated.Of σ P Q.reads.tab)) : Option (Told P') :=
  let named := Q.numbered.named (xs.1.foldl (·.and ·.uses) ⟨0, 0⟩)
  let K : Cut Q.reads.tab := ⟨named.1, named.2⟩
  (K.say (dts := σ.dts.toList) (xs.1.toList.map (·.term)) fun i hi => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hi
    have hf := (xs.2 f (Array.mem_toList_iff.1 hf)).term
    exact ⟨hf.1.1, hf.1.2, fun N hN => hf.2 N (hP N hN) hN⟩).map fun D =>
  ⟨(D.implied fun N hN => ⟨(hP N hN).sorted.2, fun i hi => Reads.has (S := Q.reads) ⟨i, hi, rfl⟩ (hP N hN)⟩).of h, K.values σ⟩

/-- How z3 is asked a question that `P'` answers yes: first with the facts that are the goal's own or read no place but the goal's. -/
def Facts.asks {σ : Sorts} {P P' : SolverModel → Prop} (Q : Facts σ P) (hP : ∀ N, P N → σ.Fits N)
    (h : ∀ M, P' M → ∃ N, P N) : Option (Asks P') := do
  let tell (others : Each (Stated.Of σ P Q.reads.tab)) :=
    Q.tell hP h ⟨Q.goal.1 ++ others.1, fun f hf => (Array.mem_append.1 hf).elim (Q.goal.2 f) (others.2 f)⟩
  let read := Q.goal.1.foldl (· ||| ·.uses.places) 0
  let near := Q.others.filter fun f => f.uses.places ||| read == read
  return ⟨← tell near, fun _ => if near.1.size = Q.others.1.size then none else tell Q.others⟩

end Tazuna.Smt
