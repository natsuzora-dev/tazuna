import Tazuna.Smt.Places

/-! What a question's assertions say, one fact each: a claim under other claims, so that each can be stated or left out
on its own. Which facts are stated is free: each follows from the assertions. -/

namespace Tazuna.Smt

/-- That the boolean term `term` is `holds`. -/
structure Claim where
  term : Nat
  holds : Bool
deriving DecidableEq, Hashable

def Claim.Valid (F : TermTable) (c : Claim) : Prop := (⟨c.term⟩ : Tm .bool).Valid F

def Claim.Holds (F : TermTable) (N : SolverModel) (c : Claim) : Prop := F.den N c.term = .bool c.holds

instance : Stays Claim.Valid := ⟨fun h hle => Tm.Valid.le h hle⟩

abbrev Claims (F : TermTable) := In (AllIn Claim.Valid) F

/-- The claim follows from `P`. -/
def Claim.Of (σ : Sorts) (P : SolverModel → Prop) (F : TermTable) (c : Claim) : Prop :=
  c.Valid F ∧ ∀ N, σ.Fits N → P N → c.Holds F N

theorem Claim.Holds.le {F F' : TermTable} (h : F.Le F') {c : Claim} (hc : c.Valid F) {N : SolverModel} :
    c.Holds F' N ↔ c.Holds F N := by
  rw [Claim.Holds, Claim.Holds, TermTable.den_le h N hc.1]

theorem Claim.Of.le {σ : Sorts} {P : SolverModel → Prop} {F F' : TermTable} {c : Claim} (h : c.Of σ P F) (hle : F.Le F') : c.Of σ P F' :=
  ⟨Tm.Valid.le h.1 hle, fun N hN hP => (Claim.Holds.le hle h.1).2 (h.2 N hN hP)⟩

/-- `leaf` where all of `guards` hold. -/
structure Fact where
  guards : List Claim
  leaf : Claim

/-- The fact follows from `P`. -/
structure Fact.Of (σ : Sorts) (P : SolverModel → Prop) (F : TermTable) (f : Fact) : Prop where
  guards : AllIn Claim.Valid F f.guards
  leaf : f.leaf.Valid F
  means : ∀ N, σ.Fits N → P N → (∀ g ∈ f.guards, g.Holds F N) → f.leaf.Holds F N

theorem Fact.Of.le {σ : Sorts} {P : SolverModel → Prop} {F F' : TermTable} {f : Fact} (h : f.Of σ P F) (hle : F.Le F') :
    f.Of σ P F' where
  guards := h.guards.le hle
  leaf := Tm.Valid.le h.leaf hle
  means N hN hP hg := (Claim.Holds.le hle h.leaf).2 (h.means N hN hP fun g hm => (Claim.Holds.le hle (h.guards g hm)).1 (hg g hm))

/-- Values that each have `R`, one proof for all, so that a weaker `R` costs nothing. -/
abbrev Each {α : Type} (R : α → Prop) := {xs : Array α // ∀ x ∈ xs, R x}

namespace Each
variable {α : Type} {R R' : α → Prop}

def empty : Each R := ⟨#[], by simp⟩

@[inline] def push (xs : Each R) (x : α) (h : R x) : Each R :=
  ⟨xs.1.push x, fun y hy => (Array.mem_push.1 hy).elim (xs.2 y) (· ▸ h)⟩

/-- The members of `xs` where `p` holds. -/
def filter (xs : Each R) (p : α → Bool) : Each R := ⟨xs.1.filter p, fun x hx => xs.2 x (Array.mem_filter.1 hx).1⟩

@[inline] def weaken (xs : Each R) (h : ∀ x, R x → R' x) : Each R' := ⟨xs.1, fun x hx => h x (xs.2 x hx)⟩

end Each

namespace Reads
variable {σ : Sorts} {t : TermTable}

/-- The two terms that are both `holds` where a node is. -/
def _root_.Tazuna.Smt.NodeF.both? {κ : Type} (holds : Bool) : NodeF κ → Option (κ × κ)
  | .and a b => if holds then some (a, b) else none
  | .or a b => if holds then none else some (a, b)
  | _ => none

theorem both_kids (S : Reads σ t) {x : TmIn S.tab .bool} {holds : Bool} {a b : Nat} (h : x.node.both? holds = some (a, b)) :
    ((⟨a⟩ : Tm .bool).Valid S.tab ∧ (⟨b⟩ : Tm .bool).Valid S.tab) ∧ (a < x.id ∧ b < x.id) ∧
      ∀ N, σ.Fits N → (x.den N = .bool holds ↔ S.tab.den N a = .bool holds ∧ S.tab.den N b = .bool holds) := by
  have key {a b : Nat} (hk : x.node.kids = [a, b] ∧ x.node.kidSorts = [some .bool, some .bool])
      (he : ∀ N p q, S.tab.den N a = .bool p → S.tab.den N b = .bool q → (x.den N = .bool holds ↔ p = holds ∧ q = holds)) :
      ((⟨a⟩ : Tm .bool).Valid S.tab ∧ (⟨b⟩ : Tm .bool).Valid S.tab) ∧ (a < x.id ∧ b < x.id) ∧
        ∀ N, σ.Fits N → (x.den N = .bool holds ↔ S.tab.den N a = .bool holds ∧ S.tab.den N b = .bool holds) := by
    have h := TmIn.two_kids (x := x) rfl hk.1 hk.2
    refine ⟨h.1, h.2, fun N hN => ?_⟩
    obtain ⟨p, hp⟩ := isBool (⟨a, h.1.1⟩ : TmIn S.tab .bool) hN
    obtain ⟨q, hq⟩ := isBool (⟨b, h.1.2⟩ : TmIn S.tab .bool) hN
    rw [he N p q hp hq, show S.tab.den N a = _ from hp, show S.tab.den N b = _ from hq, Val.bool.injEq, Val.bool.injEq]
  cases hn : x.node <;> simp only [hn, NodeF.both?] at h <;> first | cases h | (split at h <;> cases h)
  all_goals
    refine key (by rw [hn]; exact ⟨rfl, rfl⟩) fun N p q hp hq => ?_
    rw [TmIn.den, TermTable.den_get (x.get?_id hn)]
    simp only [NodeF.map, NodeF.eval, hp, hq]
    cases p <;> cases q <;> simp_all [Val.toBool]

theorem not_iff (S : Reads σ t) {x : TmIn S.tab .bool} {a : Nat} (hn : x.node = .not a) {N : SolverModel} (hN : σ.Fits N)
    {holds : Bool} : x.den N = .bool holds ↔ S.tab.den N a = .bool !holds := by
  have hk := TmIn.not_kid hn
  obtain ⟨p, hp⟩ := isBool (⟨a, hk.1⟩ : TmIn S.tab .bool) hN
  rw [hk.2.2 N, show S.tab.den N a = _ from hp]
  cases p <;> cases holds <;> simp [Val.toBool]

/-- The claims that say that `x` is `holds`, before `o`. -/
def claims (S : Reads σ t) (x : TmIn S.tab .bool) (holds : Bool) (o : Claims S.tab) :
    {r : Claims S.tab // ∀ N, σ.Fits N → ((∀ c ∈ r.val, c.Holds S.tab N) ↔ x.den N = .bool holds ∧ ∀ c ∈ o.val, c.Holds S.tab N)} :=
  let one (holds : Bool) : {r : Claims S.tab // ∀ N, σ.Fits N → ((∀ c ∈ r.val, c.Holds S.tab N) ↔
      x.den N = .bool holds ∧ ∀ c ∈ o.val, c.Holds S.tab N)} :=
    if h : (⟨x.id, holds⟩ : Claim) ∈ o.val then ⟨o, fun _ _ => ⟨fun ho => ⟨ho _ h, ho⟩, fun h => h.2⟩⟩
    else ⟨⟨⟨x.id, holds⟩ :: o.val, List.forall_mem_cons.2 ⟨x.valid, o.valid⟩⟩, fun _ _ => List.forall_mem_cons⟩
  match hb : x.node.both? holds with
  | some (a, b) =>
    have hk := both_kids S hb
    let r := S.claims ⟨b, hk.1.2⟩ holds o
    let l := S.claims ⟨a, hk.1.1⟩ holds r.1
    ⟨l.1, fun N hN => by rw [l.2 N hN, r.2 N hN, ← and_assoc, hk.2.2 N hN]; exact .rfl⟩
  | none => match hn : x.node with
    | .not a =>
      have hk := TmIn.not_kid hn
      let r := S.claims ⟨a, hk.1⟩ (!holds) o
      ⟨r.1, fun N hN => by rw [r.2 N hN, not_iff S hn hN]; exact .rfl⟩
    | .lit (.bool b) => if h : b = holds then ⟨o, fun N _ =>
        ⟨fun ho => ⟨by rw [TmIn.den, TermTable.den_get (x.get?_id hn), h]; rfl, ho⟩, fun h => h.2⟩⟩ else one holds
    | _ => one holds
termination_by x.id
decreasing_by all_goals first | exact hk.2.1 | exact hk.2.1.1 | exact hk.2.1.2

section
variable {P : SolverModel → Prop}

/-- The facts that `x` is `holds` where all of `gs` hold, after `o`: one for each side of an `and`, the last of an `or`
under the others' denial, and each arm under its condition. -/
def split (S : Reads σ t) (x : TmIn S.tab .bool) (holds : Bool) (gs : Claims S.tab)
    (hx : ∀ N, σ.Fits N → P N → (∀ g ∈ gs.val, g.Holds S.tab N) → x.den N = .bool holds)
    (o : Each (Fact.Of σ P S.tab)) : Each (Fact.Of σ P S.tab) :=
  let one := o.push ⟨gs.val, x.id, holds⟩ ⟨gs.valid, x.valid, hx⟩
  match hb : x.node.both? holds with
  | some (a, b) =>
    have hk := both_kids S hb
    have h N hN hP hg := (hk.2.2 N hN).1 (hx N hN hP hg)
    S.split ⟨b, hk.1.2⟩ holds gs (fun N hN hP hg => (h N hN hP hg).2)
      (S.split ⟨a, hk.1.1⟩ holds gs (fun N hN hP hg => (h N hN hP hg).1) o)
  | none => match hn : x.node, holds, hx with
    | .or a b, true, hx =>
      have hk := TmIn.two_kids (s := .bool) hn rfl rfl
      let a : TmIn S.tab .bool := ⟨a, hk.1.1⟩
      let b : TmIn S.tab .bool := ⟨b, hk.1.2⟩
      let g := S.claims a false gs
      S.split b true g.1 (fun N hN hP hg => by
        obtain ⟨ha, hg⟩ := (g.2 N hN).1 hg
        have := (TermTable.den_get (x.get?_id hn)).symm.trans (hx N hN hP hg)
        have : ((a.den N).toBool || (b.den N).toBool) = true := by injection this
        obtain ⟨q, hq⟩ := isBool b hN
        rw [ha, hq] at this; rw [hq]; exact congrArg _ this) o
    | .not a, holds, hx =>
      have hk := TmIn.not_kid hn
      S.split ⟨a, hk.1⟩ (!holds) gs (fun N hN hP hg => (not_iff S hn hN).1 (hx N hN hP hg)) o
    | .ite _ c a b, true, hx =>
      have hk := TmIn.ite_kids hn
      let c : TmIn S.tab .bool := ⟨c, hk.1.1⟩
      let g := S.claims c true gs
      let g' := S.claims c false gs
      S.split ⟨b, hk.1.2.2⟩ true g'.1 (fun N hN hP hg => by
        obtain ⟨hc, hg⟩ := (g'.2 N hN).1 hg
        have := (hk.2.2 N).symm.trans (hx N hN hP hg)
        rwa [show S.tab.den N _ = _ from hc] at this)
        (S.split ⟨a, hk.1.2.1⟩ true g.1 (fun N hN hP hg => by
          obtain ⟨hc, hg⟩ := (g.2 N hN).1 hg
          have := (hk.2.2 N).symm.trans (hx N hN hP hg)
          rwa [show S.tab.den N _ = _ from hc] at this) o)
    | .lit (.bool b), holds, _ => if b = holds then o else one
    | _, _, _ => one
termination_by x.id
decreasing_by all_goals first | exact hk.2.1 | exact hk.2.2 | exact hk.2.1.1 | exact hk.2.1.2 | exact hk.2.1.2.1 | exact hk.2.1.2.2

end
end Reads

/-- The claims that hold wherever `P` does. -/
abbrev Units (σ : Sorts) (P : SolverModel → Prop) (F : TermTable) :=
  IdMemo Claim Unit fun c _ => c.Of σ P F

section
variable {σ : Sorts} {P : SolverModel → Prop} {F : TermTable}

/-- The fact without the guards that hold; none where one of its guards never holds. -/
def Units.less (u : Units σ P F) (f : Fact) (h : f.Of σ P F) : Option {f : Fact // f.Of σ P F} :=
  if f.guards.any fun g => u.vals.contains ⟨g.term, !g.holds⟩ then none
  else some ⟨⟨f.guards.filter (!u.vals.contains ·), f.leaf⟩, fun g hg => h.guards g (List.mem_filter.1 hg).1, h.leaf,
    fun N hN hP hg => h.means N hN hP fun g hm => by
      by_cases hu : u.vals.contains g
      · exact (u.ok g () (by simp [Std.HashMap.getElem?_eq_some_getElem hu])).2 N hN hP
      · exact hg g (List.mem_filter.2 ⟨hm, by simpa using hu⟩)⟩

/-- `fs` in what holds of them all: each without the guards that others state outright, and those of a guard that others
deny left out. At most `n` rounds, each until one adds no claim that holds. -/
def Units.settle : (n : Nat) → Units σ P F → Each (Fact.Of σ P F) → Each (Fact.Of σ P F)
  | 0, _, fs => fs
  | n + 1, u, fs =>
    let before := u.vals.size
    let (u, fs) := fs.1.attach.foldl (fun (u, o) f => match u.less f.1 (fs.2 f.1 f.2) with
      | none => (u, o)
      | some f =>
        (if h : f.1.guards.isEmpty then u.set f.1.leaf () ⟨f.2.leaf, fun N hN hP => f.2.means N hN hP
            (by simp [List.isEmpty_iff.1 h])⟩ else u, o.push f.1 f.2)) (u, .empty)
    if u.vals.size = before then fs else settle n u fs

end

/-- Whether the fact only says that a value has one of its constructors. -/
def Reads.oneOf {σ : Sorts} {t : TermTable} {P : SolverModel → Prop} (S : Reads σ t) (f : Fact) (h : f.Of σ P S.tab) : Bool :=
  let denied := (S.claims ⟨f.leaf.term, h.leaf⟩ (!f.leaf.holds) ⟨f.guards, h.guards⟩).1.val.filterMap fun c =>
    if c.holds then none else match S.tab.get? c.term with
      | some (.is d k x) => some (d, k, x)
      | _ => none
  denied.any fun (d, _, x) => match σ.dts[d]? with
    | some dt => (List.range dt.ctors.length).all fun k => denied.contains (d, k, x)
    | none => false

/-- What a term is that z3 is told no more of: a place, by the path to it, or a string. -/
inductive Origin where
  | place (path : List Nat)
  | text

/-- What a term's places and strings are, by their numbers in `Numbered`: a bit each. -/
structure Uses where
  places : Nat
  strings : Nat

def Uses.and (a b : Uses) : Uses := ⟨a.places ||| b.places, a.strings ||| b.strings⟩

/-- The places, with their paths, and the strings met in the terms of `F`, each at its number, and what each term met
uses. What a question of its own meets goes to `own`, which leaves the ones before as they are. -/
structure Numbered (F : TermTable) where
  places : Each fun x : List Nat × Nat => x.2 < F.size
  strings : Each (· < F.size)
  older : Std.HashMap Nat Uses
  own : Std.HashMap Nat Uses

def Numbered.empty {F : TermTable} : Numbered F := ⟨.empty, .empty, {}, {}⟩

def Numbered.fork {F : TermTable} (w : Numbered F) : Numbered F := { w with older := w.older.fold (·.insert) w.own, own := {} }

@[inline] def Numbered.le {F F' : TermTable} (w : Numbered F) (h : F.Le F') : Numbered F' :=
  ⟨w.places.weaken fun _ => h.lt, w.strings.weaken fun _ => h.lt, w.older, w.own⟩

/-- A fact as it is stated: its term, and what that uses. -/
structure Stated where
  fact : Fact
  term : Nat
  uses : Uses

structure Stated.Of (σ : Sorts) (P : SolverModel → Prop) (F : TermTable) (f : Stated) : Prop where
  fact : f.fact.Of σ P F
  term : Claim.Of σ P F ⟨f.term, true⟩

theorem Stated.Of.le {σ : Sorts} {P : SolverModel → Prop} {F F' : TermTable} {f : Stated} (h : f.Of σ P F) (hle : F.Le F') :
    f.Of σ P F' := ⟨h.fact.le hle, h.term.le hle⟩

namespace Reads
variable {σ : Sorts} {t : TermTable}

/-- The path to the place that the term `i` is: its variable, then the constructor and the field of each selector. -/
def path? (S : Reads σ t) (i : Nat) : Option (List Nat) := match h : S.tab.get? i with
  | some (.var _ n) => some [n]
  | some (.sel _ d k j a) =>
    have := TermTable.below h (j := a) (by simp [NodeF.kids])
    if (σ.record? d).isSome then (S.path? a).map (· ++ [k, j]) else none
  | _ => none
termination_by i

/-- What the term `i` uses. -/
def uses (S : Reads σ t) (i : Nat) (hi : i < S.tab.size) (w : Numbered S.tab) : Uses × Numbered S.tab :=
  match w.own[i]? <|> w.older[i]? with
  | some u => (u, w)
  | none =>
    let (u, w) : Uses × Numbered S.tab := match S.path? i, S.tab.litAt? i with
      | some path, _ => (⟨1 <<< w.places.1.size, 0⟩, { w with places := w.places.push (path, i) hi })
      | none, some (.str _) => (⟨0, 1 <<< w.strings.1.size⟩, { w with strings := w.strings.push i hi })
      | none, _ => (S.tab.node i hi).kids.attach.foldl (fun (u, w) k =>
        have := TermTable.node_below hi k.2
        let (v, w) := S.uses k.1 (Nat.lt_trans this hi) w
        (u.and v, w)) (⟨0, 0⟩, w)
    (u, { w with own := w.own.insert i u })
termination_by i

/-- The term that says `c`. -/
def claimTerm {S : Reads σ t} (c : Claim) (h : c.Valid S.tab) : S.Found (Is · .bool fun N v => v = .bool true ↔ c.Holds S.tab N) :=
  let x : TmIn S.tab .bool := ⟨c.term, h⟩
  match hc : c.holds with
  | true => .pure ⟨x, fun N _ => by
      show x.den N = _ ↔ x.den N = .bool c.holds
      rw [hc]⟩
  | false => (not x).imp fun N v hN e => by
      obtain ⟨p, hp⟩ := isBool x hN
      show v = _ ↔ x.den N = .bool c.holds
      rw [e, hc, hp]; cases p <;> simp [Val.toBool]

/-- The term that says the fact of `gs` and `leaf`. -/
def factTerm {S : Reads σ t} (leaf : Claim) (h : leaf.Valid S.tab) : (gs : List Claim) → AllIn Claim.Valid S.tab gs →
    S.Found (Is · .bool fun N v => ((∀ g ∈ gs, g.Holds S.tab N) → leaf.Holds S.tab N) → v = .bool true)
  | [], _ => (claimTerm leaf h).imp fun _ _ _ e hf => e.2 (hf nofun)
  | g :: gs, hg =>
    (factTerm leaf h gs fun c hc => hg c (.tail _ hc)).bind fun S' h1 r =>
    have hv : g.Valid S'.tab := (hg g (.head _)).le h1
    (claimTerm ⟨g.term, !g.holds⟩ hv).bind fun _ h2 d =>
    (or d.1 (r.1.lift h2)).imp fun N _ hN e hf => by
      obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro (isBool d.1 hN) (isBool r.1 hN)
      rw [e, TmIn.den_lift, hp, hq]
      by_cases hh : g.Holds S.tab N
      · have := r.2 N hN fun hgs => hf fun c hc => (List.mem_cons.1 hc).elim (· ▸ hh) (hgs c)
        rw [hq] at this; cases this; simp [Val.toBool]
      · have := (d.2 N hN).2 (by
          obtain ⟨b, hb⟩ := isBool (⟨g.term, hv⟩ : TmIn S'.tab .bool) hN
          have hn : ¬g.Holds S'.tab N := fun h => hh ((Claim.Holds.le h1 (hg g (.head _))).1 h)
          change ¬S'.tab.den N g.term = .bool g.holds at hn
          show S'.tab.den N g.term = .bool !g.holds
          rw [show S'.tab.den N g.term = _ from hb] at hn ⊢
          cases b <;> cases hh : g.holds <;> simp_all)
        rw [hp] at this; cases this; rfl

/-- `f` as it is stated. -/
def state {S : Reads σ t} {P : SolverModel → Prop} (f : Fact) (h : f.Of σ P S.tab) (w : Numbered S.tab) :
    S.Found fun S' => {s : Stated // s.Of σ P S'.tab} × Numbered S'.tab :=
  (factTerm f.leaf h.leaf f.guards h.guards).bind fun S' h1 r =>
  let (u, w) := S'.uses r.1.id r.1.id_lt (w.le h1)
  .pure (⟨⟨f, r.1.id, u⟩, h.le h1, r.1.valid, fun N hN hP => r.2 N hN (h.means N hN hP)⟩, w)

/-- The facts of `fs` as they are stated, without those that say nothing or the same as one before. -/
def stateAll {P : SolverModel → Prop} : {S : Reads σ t} → (fs : List Fact) → (∀ f ∈ fs, f.Of σ P S.tab) → Numbered S.tab →
    Std.HashSet Nat → Each (Stated.Of σ P S.tab) → S.Found fun S' => Each (Stated.Of σ P S'.tab) × Numbered S'.tab
  | _, [], _, w, _, o => .pure (o, w)
  | S, f :: fs, h, w, said, o =>
    have hf := h f (.head _)
    have hfs := fun g hg => h g (.tail _ hg)
    if S.oneOf f hf then stateAll fs hfs w said o else
    (state f hf w).bind fun S' h1 (s, w) =>
    have hfs := fun g hg => (hfs g hg).le h1
    let o := o.weaken fun _ hs => hs.le h1
    if said.contains s.1.term || S'.tab.litAt? s.1.term == some (.bool true) then stateAll fs hfs w said o
    else stateAll fs hfs w (said.insert s.1.term) (o.push s.1 s.2)

end Reads

end Tazuna.Smt
