import Tazuna.Smt.Term
import Std.Data.HashMap

/-! Sharing in scripts. The encoding marks with `Term.share` each value it may use more than once; as a tree such a
term repeats wherever it is used, so chained operations on one collection would grow the tree exponentially. A
script instead defines each distinct shared term once, `(define-fun s<i> () S body)`, and refers to it as `s<i>`
(hash-consing, as solvers keep terms internally). `TTerm.extract` finds repeats by the stored hash and confirms each
by equality, so a hash collision costs time, never meaning, and gives the script's terms (`STerm`), which hold
references and no shared terms. `shared_agrees` proves that in every model of the
definitions the shared terms denote the tree's, and `shared_conservative` that every model of the tree's variables
extends to one of the definitions, so the shared script and the tree script are satisfiable together. -/

namespace Tazuna.Smt

/-- The definitions of a script's shared terms: entry `i` is `s<i>`, with the shared term and its body, the term
with each shared term inside it replaced by its reference. A body refers only to earlier definitions. -/
structure Defs where
  /-- Each shared term, at the sort it was built at, with its body. -/
  entries : Array ((Σ s, TTerm s) × STerm) := #[]
  /-- Candidate entries by the shared term's hash. -/
  index : Std.HashMap UInt64 (List Nat) := {}

-- A hash with no bucket has no entries.
set_option linter.tazuna.silentDefault false in
def Defs.find? {s : SmtSort} (D : Defs) (h : UInt64) (t : TTerm s) : Option Nat :=
  (D.index.getD h []).find? fun i => match D.entries[i]? with
    | some (o, _) => o.2.same t
    | none => false

-- A hash with no bucket has no entries.
set_option linter.tazuna.silentDefault false in
def Defs.add {s : SmtSort} (D : Defs) (h : UInt64) (t : TTerm s) (b : STerm) : Defs :=
  { entries := D.entries.push (⟨s, t⟩, b), index := D.index.insert h (D.entries.size :: D.index.getD h []) }

-- A hash with no bucket has no entries.
set_option linter.tazuna.silentDefault false in
/-- `Defs.add` taking the definitions apart first, so neither the entries nor the index is still shared with them
when it is extended and both are extended in place; built from the record's fields, each would be copied. -/
def Defs.addFast {s : SmtSort} : Defs → UInt64 → TTerm s → STerm → Defs
  | ⟨entries, index⟩, h, t, b =>
    let n := entries.size
    let index := index.insert h (n :: index.getD h [])
    ⟨entries.push (⟨s, t⟩, b), index⟩

/-- Compiled code adds with `addFast` (`csimp`, as the printer's `print_eq_printFast`). -/
@[csimp] theorem Defs.add_eq_addFast : @Defs.add = @Defs.addFast := by
  funext s D h t b; cases D; rfl

namespace TTerm

mutual
/-- The term with each shared term replaced by a reference to its definition, and the definitions extended with the
shared terms seen for the first time, inner ones first. -/
def extract {s : SmtSort} : TTerm s → Defs → STerm × Defs
  | .shared h t, D => match D.find? h t with
    | some i => (.ref i, D)
    | none => let (b, D) := t.extract D; let i := D.entries.size; (.ref i, D.add h t b)
  | .not a, D => let (a, D) := a.extract D; (.not a, D)
  | .len a, D => let (a, D) := a.extract D; (.len a, D)
  | .is d k a, D => let (a, D) := a.extract D; (.is d k a, D)
  | .sel d k j a, D => let (a, D) := a.extract D; (.sel d k j a, D)
  | .and a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.and a b, D)
  | .or a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.or a b, D)
  | .eq a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.eq a b, D)
  | .lt a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.lt a b, D)
  | .le a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.le a b, D)
  | .add a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.add a b, D)
  | .sub a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.sub a b, D)
  | .mul a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.mul a b, D)
  | .div a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.div a b, D)
  | .mod a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.mod a b, D)
  | .cat a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.cat a b, D)
  | .slt a b, D => let (a, D) := a.extract D; let (b, D) := b.extract D; (.slt a b, D)
  | .ite c a b, D =>
    let (c, D) := c.extract D; let (a, D) := a.extract D; let (b, D) := b.extract D; (.ite c a b, D)
  | .ctor d k args, D => let (args, D) := TTerm.extracts args D; (.ctor d k args, D)
  | .app f args, D => let (args, D) := args.extracts D; (.app f.num args, D)
  | .var n, D => (.var n, D)
  | .int n, D => (.int n, D)
  | .str s, D => (.str s, D)
  | .bool b, D => (.bool b, D)
def extracts : List (Σ s, TTerm s) → Defs → List STerm × Defs
  | [], D => ([], D)
  | ⟨_, t⟩ :: ts, D => let (t, D) := t.extract D; let (ts, D) := TTerm.extracts ts D; (t :: ts, D)
def _root_.Tazuna.Smt.IntArgs.extracts {n : Nat} : IntArgs n → Defs → List STerm × Defs
  | .nil, D => ([], D)
  | .cons t ts, D => let (t, D) := t.extract D; let (ts, D) := ts.extracts D; (t :: ts, D)
end

end TTerm

/-- `D'` keeps every entry of `D`. -/
def Defs.Le (D D' : Defs) : Prop := ∀ (i : Nat) (e : (Σ s, TTerm s) × STerm), D.entries[i]? = some e → D'.entries[i]? = some e

/-- The model gives each definition its shared term's value. -/
def Defs.Agree (M : Model) (D : Defs) : Prop := ∀ i o b, D.entries[i]? = some (o, b) → M.defs i = o.2.denote M

/-- The model gives each definition its body's value: what `define-fun` means. -/
def Defs.Sat (M : Model) (D : Defs) : Prop := ∀ i o b, D.entries[i]? = some (o, b) → M.defs i = b.denote M

/-- Each body denotes its shared term wherever the earlier definitions have their shared terms' values. -/
def Defs.Wf (D : Defs) : Prop :=
  ∀ i o b, D.entries[i]? = some (o, b) → ∀ M : Model,
    (∀ j o' b', j < i → D.entries[j]? = some (o', b') → M.defs j = o'.2.denote M) → b.denote M = o.2.denote M

theorem Defs.le_refl (D : Defs) : D.Le D := fun _ _ h => h

theorem Defs.le_trans {A B C : Defs} (h1 : A.Le B) (h2 : B.Le C) : A.Le C := fun i e h => h2 i e (h1 i e h)

theorem Defs.agree_of_le {M : Model} {D D' : Defs} (hl : D.Le D') (h : D'.Agree M) : D.Agree M :=
  fun i o b he => h i o b (hl i _ he)

theorem Defs.le_add {s : SmtSort} (D : Defs) (h : UInt64) (t : TTerm s) (b : STerm) : D.Le (D.add h t b) := by
  intro i e he
  simp only [Defs.add, Array.getElem?_push]
  have : i < D.entries.size := (Array.getElem?_eq_some_iff.1 he).1
  simp [Nat.ne_of_lt this, he]

theorem Defs.find?_some {D : Defs} {h : UInt64} {s : SmtSort} {t : TTerm s} {i : Nat} (hf : D.find? h t = some i) :
    ∃ o b, D.entries[i]? = some (o, b) ∧ o.2.raw = t.raw := by
  simp only [Defs.find?] at hf
  have hp := List.find?_some hf
  revert hp
  split
  · rename_i o b he; intro hp; exact ⟨o, b, he, TTerm.raw_eq_of_same hp⟩
  · intro hp; cases hp

theorem Defs.wf_add {D : Defs} (hw : D.Wf) {s : SmtSort} (h : UInt64) (t : TTerm s) (b : STerm)
    (hb : ∀ M, D.Agree M → b.denote M = t.denote M) : (D.add h t b).Wf := by
  intro i o b' he M hj
  simp only [Defs.add, Array.getElem?_push] at he
  split at he
  · cases he; subst_vars
    refine hb M fun j o' b'' hj' => ?_
    have hlt : j < D.entries.size := (Array.getElem?_eq_some_iff.1 hj').1
    exact hj j o' b'' hlt (by simp [Defs.add, Array.getElem?_push, Nat.ne_of_lt hlt, hj'])
  · rename_i hne
    refine hw i o b' he M fun j o' b'' hji hj' => hj j o' b'' hji ?_
    have hlt : j < D.entries.size := (Array.getElem?_eq_some_iff.1 hj').1
    simp [Defs.add, Array.getElem?_push, Nat.ne_of_lt hlt, hj']

/-- What extraction keeps: well-formed definitions, the old entries, and the term's meaning wherever the definitions
agree with their shared terms. -/
def ExtractOk (t : Term) (D : Defs) (r : STerm × Defs) : Prop :=
  r.2.Wf ∧ D.Le r.2 ∧ ∀ M, r.2.Agree M → r.1.denote M = t.denote M

def ExtractsOk (ts : List Term) (D : Defs) (r : List STerm × Defs) : Prop :=
  r.2.Wf ∧ D.Le r.2 ∧ ∀ M, r.2.Agree M → STerm.denotes M r.1 = Term.denotes M ts

theorem extract_one {a : Term} {D : Defs} {r : STerm × Defs} (f : STerm → STerm) (g : Term)
    (hg : ∀ M, (∀ x, x.denote M = a.denote M → (f x).denote M = g.denote M)) (h : ExtractOk a D r) :
    ExtractOk g D (f r.1, r.2) :=
  ⟨h.1, h.2.1, fun M hM => hg M _ (h.2.2 M hM)⟩

theorem extract_two {a b : Term} {D : Defs} {r : STerm × Defs} {r' : STerm × Defs} (f : STerm → STerm → STerm)
    (g : Term)
    (hg : ∀ M, (∀ x y, x.denote M = a.denote M → y.denote M = b.denote M → (f x y).denote M = g.denote M))
    (ha : ExtractOk a D r) (hb : ExtractOk b r.2 r') : ExtractOk g D (f r.1 r'.1, r'.2) :=
  ⟨hb.1, Defs.le_trans ha.2.1 hb.2.1, fun M hM =>
    hg M _ _ (ha.2.2 M (Defs.agree_of_le hb.2.1 hM)) (hb.2.2 M hM)⟩

namespace TTerm

mutual
theorem extract_ok {s : SmtSort} : (t : TTerm s) → (D : Defs) → D.Wf → ExtractOk t.raw D (t.extract D)
  | .shared h t, D, hw => by
    unfold TTerm.extract
    split
    · rename_i i hf
      obtain ⟨o, b, hb, ho⟩ := Defs.find?_some hf
      exact ⟨hw, Defs.le_refl D, fun M hM => by simp [TTerm.raw, Term.denote, STerm.denote, hM i o b hb, denote_eq_of_raw M ho]⟩
    · have ih := extract_ok t D hw
      refine ⟨Defs.wf_add ih.1 h t _ fun M hM => (ih.2.2 M hM).trans (raw_denote M t), Defs.le_trans ih.2.1 (Defs.le_add _ h t _), fun M hM => ?_⟩
      have := hM (t.extract D).2.entries.size ⟨_, t⟩ (t.extract D).1 (by simp [Defs.add])
      simp [TTerm.raw, Term.denote, STerm.denote, this]
  | .not a, D, hw => extract_one .not _ (fun M x hx => by simp [TTerm.raw, Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .len a, D, hw => extract_one .len _ (fun M x hx => by simp [TTerm.raw, Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .is d k a, D, hw => extract_one (.is d k) _ (fun M x hx => by simp [TTerm.raw, Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .sel d k j a, D, hw =>
    extract_one (.sel d k j) _ (fun M x hx => by simp [TTerm.raw, Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .and a b, D, hw | .or a b, D, hw | .eq a b, D, hw | .lt a b, D, hw | .le a b, D, hw | .add a b, D, hw
  | .sub a b, D, hw | .mul a b, D, hw | .div a b, D, hw | .mod a b, D, hw | .cat a b, D, hw
  | .slt a b, D, hw => by
    have ha := extract_ok a D hw
    have hb := extract_ok b _ ha.1
    exact extract_two _ _ (fun M x y hx hy => by simp [TTerm.raw, Term.denote, STerm.denote, hx, hy]) ha hb
  | .ite c a b, D, hw => by
    have hc := extract_ok c D hw
    have ha := extract_ok a _ hc.1
    have hb := extract_ok b _ ha.1
    refine ⟨hb.1, Defs.le_trans hc.2.1 (Defs.le_trans ha.2.1 hb.2.1), fun M hM => ?_⟩
    have ea := ha.2.2 M (Defs.agree_of_le hb.2.1 hM)
    have ec := hc.2.2 M (Defs.agree_of_le (Defs.le_trans ha.2.1 hb.2.1) hM)
    simp [TTerm.extract, TTerm.raw, Term.denote, STerm.denote, ea, ec, hb.2.2 M hM]
  | .ctor d k args, D, hw => by
    have h := extracts_ok args D hw
    exact ⟨h.1, h.2.1, fun M hM => by simp [TTerm.extract, TTerm.raw, Term.denote, STerm.denote, h.2.2 M hM]⟩
  | .app f args, D, hw => by
    have h := IntArgs.extracts_ok args D hw
    exact ⟨h.1, h.2.1, fun M hM => by simp [TTerm.extract, TTerm.raw, Term.denote, STerm.denote, h.2.2 M hM]⟩
  | .var _, D, hw | .int _, D, hw | .str _, D, hw | .bool _, D, hw => ⟨hw, Defs.le_refl D, fun _ _ => rfl⟩
theorem extracts_ok : (ts : List (Σ s, TTerm s)) → (D : Defs) → D.Wf → ExtractsOk (TTerm.raws ts) D (TTerm.extracts ts D)
  | [], D, hw => ⟨hw, Defs.le_refl D, fun _ _ => rfl⟩
  | ⟨_, t⟩ :: ts, D, hw => by
    have ht := extract_ok t D hw
    have hs := extracts_ok ts _ ht.1
    refine ⟨hs.1, Defs.le_trans ht.2.1 hs.2.1, fun M hM => ?_⟩
    simp [TTerm.extracts, TTerm.raws, Term.denotes, STerm.denotes, ht.2.2 M (Defs.agree_of_le hs.2.1 hM), hs.2.2 M hM]
theorem _root_.Tazuna.Smt.IntArgs.extracts_ok {n : Nat} : (ts : IntArgs n) → (D : Defs) → D.Wf → ExtractsOk ts.raws D (ts.extracts D)
  | .nil, D, hw => ⟨hw, Defs.le_refl D, fun _ _ => rfl⟩
  | .cons t ts, D, hw => by
    have ht := extract_ok t D hw
    have hs := IntArgs.extracts_ok ts _ ht.1
    refine ⟨hs.1, Defs.le_trans ht.2.1 hs.2.1, fun M hM => ?_⟩
    simp [IntArgs.extracts, IntArgs.raws, Term.denotes, STerm.denotes, ht.2.2 M (Defs.agree_of_le hs.2.1 hM), hs.2.2 M hM]
end

end TTerm


theorem Defs.wf_empty : ({} : Defs).Wf := by intro i o b h; simp at h

/-- In a model of well-formed definitions, each definition has its shared term's value. -/
theorem Defs.agree_of_sat {D : Defs} (hw : D.Wf) {M : Model} (hs : D.Sat M) : D.Agree M := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro o b he
    rw [hs i o b he]
    exact hw i o b he M fun j o' b' hj he' => ih j hj o' b' he'

/-- Sharing is sound: in every model of the definitions, the shared terms denote what the trees denote. -/
theorem shared_agrees (ts : List (Σ s, TTerm s)) (M : Model) (hs : (TTerm.extracts ts {}).2.Sat M) :
    STerm.denotes M (TTerm.extracts ts {}).1 = Term.denotes M (TTerm.raws ts) := by
  have h := TTerm.extracts_ok ts {} Defs.wf_empty
  exact h.2.2 M (Defs.agree_of_sat h.1 hs)

/-! Conservativity: the definitions constrain nothing else. -/

mutual
/-- A term the encoding builds reads no definition: it holds no reference. -/
theorem Term.denote_defs (M : Model) (f : Nat → Val) : (t : Term) → t.denote { M with defs := f } = t.denote M
  | .shared _ _ a | .not a | .len a | .is _ _ a => by simp [Term.denote, Term.denote_defs M f a]
  | .sel _ _ _ a => by simp only [Term.denote, Term.denote_defs M f a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => by simp [Term.denote, Term.denote_defs M f a, Term.denote_defs M f b]
  | .ite c a b => by simp [Term.denote, Term.denote_defs M f c, Term.denote_defs M f a, Term.denote_defs M f b]
  | .ctor _ _ args | .app _ args => by simp [Term.denote, Term.denotes_defs M f args]
  | .var _ | .int _ | .str _ | .bool _ => rfl
theorem Term.denotes_defs (M : Model) (f : Nat → Val) : (ts : List Term) →
    Term.denotes { M with defs := f } ts = Term.denotes M ts
  | [] => rfl
  | t :: ts => by simp [Term.denotes, Term.denote_defs M f t, Term.denotes_defs M f ts]
end

@[simp] theorem TTerm.denote_defs (M : Model) (f : Nat → Val) {s : SmtSort} (t : TTerm s) :
    t.denote { M with defs := f } = t.denote M := by
  rw [← TTerm.raw_denote, ← TTerm.raw_denote, Term.denote_defs]

/-- Sharing is conservative: every model, whatever it gives the definitions, has a variant that differs only in
the definitions and satisfies them. So a shared script is unsat exactly when the tree script is. -/
theorem shared_conservative (ts : List (Σ s, TTerm s)) (M : Model) :
    ∃ f, (TTerm.extracts ts {}).2.Sat { M with defs := f } := by
  let D := (TTerm.extracts ts {}).2
  let f : Nat → Val := fun i => match D.entries[i]? with
    | some (o, _) => o.2.denote M
    | none => M.defs i
  have hag : D.Agree { M with defs := f } := by
    intro i o b he
    simp only [f, he]
    exact (TTerm.denote_defs M f o.2).symm
  refine ⟨f, fun i o b he => ?_⟩
  have hw := (TTerm.extracts_ok ts {} Defs.wf_empty).1
  rw [hag i o b he]
  exact (hw i o b he _ fun j o' b' _ he' => hag j o' b' he').symm

end Tazuna.Smt
