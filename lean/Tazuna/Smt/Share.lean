import Tazuna.Smt.Term
import Std.Data.HashMap

namespace Tazuna.Smt

/-- A function a script defines, `f<k>`: the body its calls carry, its parameters' sorts, the body's shared terms
in order, each with its body (as `Defs.entries` holds them), and the body with those as references. The text binds the
shared terms with `let`. -/
structure FunEntry where
  body : Σ s, Term s
  params : List SmtSort
  locals : Array ((Σ s, Term s) × STerm)
  text : STerm

/-- The definitions of a script's shared terms and functions: entry `i` is `s<i>`, with the shared term and its body,
the term with each shared term inside it replaced by its reference; function `k` is `f<k>`. A body refers only to
earlier definitions, and a function's only to earlier functions. -/
structure Defs where
  entries : Array ((Σ s, Term s) × STerm) := #[]
  index : Std.HashMap UInt64 (List Nat) := {}
  funs : Array FunEntry := #[]
  funIndex : Std.HashMap UInt64 (List Nat) := {}

-- A hash with no bucket has no entries.
set_option linter.tazuna.silentDefault false in
def bucket (index : Std.HashMap UInt64 (List Nat)) (h : UInt64) : List Nat := index.getD h []

def Defs.find? {s : SmtSort} (D : Defs) (h : UInt64) (t : Term s) : Option Nat :=
  (bucket D.index h).find? fun i => match D.entries[i]? with
    | some (o, _) => o.2.same t
    | none => false

def Defs.add {s : SmtSort} (D : Defs) (h : UInt64) (t : Term s) (b : STerm) : Defs :=
  { D with entries := D.entries.push (⟨s, t⟩, b), index := D.index.insert h (D.entries.size :: bucket D.index h) }

/-- `Defs.add` taking the definitions apart first, so neither the entries nor the index is still shared with them
when it is extended and both are extended in place; built from the record's fields, each would be copied. -/
def Defs.addFast {s : SmtSort} : Defs → UInt64 → Term s → STerm → Defs
  | ⟨entries, index, funs, funIndex⟩, h, t, b =>
    let n := entries.size
    let index := index.insert h (n :: bucket index h)
    ⟨entries.push (⟨s, t⟩, b), index, funs, funIndex⟩

@[csimp] theorem Defs.add_eq_addFast : @Defs.add = @Defs.addFast := by
  funext s D h t b; cases D; rfl

def Defs.findFun? {s : SmtSort} (D : Defs) (h : UInt64) (b : Term s) (ps : List SmtSort) : Option Nat :=
  (bucket D.funIndex h).find? fun k => match D.funs[k]? with
    | some e => e.body.2.same b && e.params == ps
    | none => false

/-- The function `e` added, the definitions taken apart first as `Defs.addFast` does. -/
def Defs.addFun : Defs → UInt64 → FunEntry → Defs
  | ⟨entries, index, funs, funIndex⟩, h, e =>
    let k := funs.size
    let funIndex := funIndex.insert h (k :: bucket funIndex h)
    ⟨entries, index, funs.push e, funIndex⟩

mutual
/-- The term with each reference to a shared term read as a `let`-bound name: a function's text, whose shared terms
are its own. -/
def STerm.localize : STerm → STerm
  | .ref i => .lref i
  | .not a => .not a.localize
  | .len a => .len a.localize
  | .and a b => .and a.localize b.localize
  | .or a b => .or a.localize b.localize
  | .ite c a b => .ite c.localize a.localize b.localize
  | .eq a b => .eq a.localize b.localize
  | .lt a b => .lt a.localize b.localize
  | .le a b => .le a.localize b.localize
  | .add a b => .add a.localize b.localize
  | .sub a b => .sub a.localize b.localize
  | .mul a b => .mul a.localize b.localize
  | .div a b => .div a.localize b.localize
  | .mod a b => .mod a.localize b.localize
  | .cat a b => .cat a.localize b.localize
  | .slt a b => .slt a.localize b.localize
  | .ctor d k args => .ctor d k (STerm.localizes args)
  | .is d k a => .is d k a.localize
  | .sel d k j a => .sel d k j a.localize
  | .app f args => .app f (STerm.localizes args)
  | .call k args => .call k (STerm.localizes args)
  | t => t
def STerm.localizes : List STerm → List STerm
  | [] => []
  | t :: ts => t.localize :: STerm.localizes ts
end

/-- The `let`s of the function's text, in order. -/
def FunEntry.lets (e : FunEntry) : List STerm := e.locals.toList.map (·.2.localize)

namespace Term

/-- The call of `b` at the arguments `as`, defining `b` as the next function where no function so far has its body:
`body` gives the text of `b` from a table of no shared terms and the functions so far. -/
def _root_.Tazuna.Smt.Defs.call {s : SmtSort} (D : Defs) (b : Term s) (ps : List SmtSort) (as : List STerm)
    (body : Defs → STerm × Defs) : STerm × Defs :=
  let h := b.hash0
  match D.findFun? h b ps with
  | some k => (.call k as, D)
  | none =>
    let (t, D1) := body ⟨#[], {}, D.funs, D.funIndex⟩
    (.call D1.funs.size as, Defs.addFun ⟨D.entries, D.index, D1.funs, D1.funIndex⟩ h ⟨⟨_, b⟩, ps, D1.entries, t⟩)

mutual
/-- The term with each shared term replaced by a reference to its definition, and the definitions extended with the
shared terms seen for the first time, inner ones first. -/
def extract {s : SmtSort} : Term s → Defs → STerm × Defs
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
  | .ctor d k args, D => let (args, D) := Term.extracts args D; (.ctor d k args, D)
  | .app f args, D => let (args, D) := args.extracts D; (.app f.num args, D)
  | .call b args, D => let (as, D) := Term.extracts args D; D.call b (args.map (·.1)) as b.extract
  | .param i, D => (.param i, D)
  | .var n, D => (.var n, D)
  | .int n, D => (.int n, D)
  | .str s, D => (.str s, D)
  | .bool b, D => (.bool b, D)
def extracts : List (Σ s, Term s) → Defs → List STerm × Defs
  | [], D => ([], D)
  | ⟨_, t⟩ :: ts, D => let (t, D) := t.extract D; let (ts, D) := Term.extracts ts D; (t :: ts, D)
def _root_.Tazuna.Smt.IntArgs.extracts {n : Nat} : IntArgs n → Defs → List STerm × Defs
  | .nil, D => ([], D)
  | .cons t ts, D => let (t, D) := t.extract D; let (ts, D) := ts.extracts D; (t :: ts, D)
end

end Term

def Defs.Le (D D' : Defs) : Prop :=
  (∀ (i : Nat) (e : (Σ s, Term s) × STerm), D.entries[i]? = some e → D'.entries[i]? = some e) ∧
    ∀ (k : Nat) (e : FunEntry), D.funs[k]? = some e → D'.funs[k]? = some e

/-- The model gives the function its body's value at each list of arguments. -/
def FunEntry.Agree (M : SolverModel) (k : Nat) (e : FunEntry) : Prop := ∀ vs, M.calls k vs = e.body.2.denote (M.at vs)

abbrev Defs.FunsAgree (M : SolverModel) (D : Defs) : Prop := ∀ (k : Nat) (e : FunEntry), D.funs[k]? = some e → e.Agree M k

def Defs.Agree (M : SolverModel) (D : Defs) : Prop :=
  (∀ i o b, D.entries[i]? = some (o, b) → M.defs i = o.2.denote M) ∧ D.FunsAgree M

/-- The model gives the function its text's value at each list of arguments, the text's `let`s bound in order: what
`define-fun` with parameters and `let` mean. -/
def FunEntry.Sat (M : SolverModel) (k : Nat) (e : FunEntry) : Prop :=
  ∀ vs ls, (∀ i b, e.lets[i]? = some b → ls i = b.denote { M.at vs with lets := ls }) →
    M.calls k vs = e.text.localize.denote { M.at vs with lets := ls }

/-- The model gives each definition its body's value: what `define-fun` means. -/
def Defs.Sat (M : SolverModel) (D : Defs) : Prop :=
  (∀ i o b, D.entries[i]? = some (o, b) → M.defs i = b.denote M) ∧ ∀ (k : Nat) (e : FunEntry), D.funs[k]? = some e → e.Sat M k

/-- The function's shared terms and text read as its body does, in a model whose definitions are the shared terms
and where the functions before it agree. -/
def FunEntry.Wf (fs : Array FunEntry) (k : Nat) (e : FunEntry) : Prop :=
  ∀ M : SolverModel, (∀ j (e' : FunEntry), j < k → fs[j]? = some e' → e'.Agree M j) →
    (∀ i o b, e.locals[i]? = some (o, b) →
      (∀ j o' b', j < i → e.locals[j]? = some (o', b') → M.defs j = o'.2.denote M) → b.denote M = o.2.denote M) ∧
    ((∀ i o b, e.locals[i]? = some (o, b) → M.defs i = o.2.denote M) → e.text.denote M = e.body.2.denote M)

def Defs.Wf (D : Defs) : Prop :=
  (∀ i o b, D.entries[i]? = some (o, b) → ∀ M : SolverModel, D.FunsAgree M →
    (∀ j o' b', j < i → D.entries[j]? = some (o', b') → M.defs j = o'.2.denote M) → b.denote M = o.2.denote M) ∧
    ∀ (k : Nat) (e : FunEntry), D.funs[k]? = some e → e.Wf D.funs k

theorem Defs.le_refl (D : Defs) : D.Le D := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Defs.le_trans {A B C : Defs} (h1 : A.Le B) (h2 : B.Le C) : A.Le C :=
  ⟨fun i e h => h2.1 i e (h1.1 i e h), fun k e h => h2.2 k e (h1.2 k e h)⟩

theorem Defs.funsAgree_of_le {M : SolverModel} {D D' : Defs} (hl : D.Le D') (h : D'.FunsAgree M) : D.FunsAgree M :=
  fun k e he => h k e (hl.2 k e he)

theorem Defs.agree_of_le {M : SolverModel} {D D' : Defs} (hl : D.Le D') (h : D'.Agree M) : D.Agree M :=
  ⟨fun i o b he => h.1 i o b (hl.1 i _ he), Defs.funsAgree_of_le hl h.2⟩

theorem FunEntry.wf_of_le {fs fs' : Array FunEntry} (hl : ∀ (k : Nat) (e : FunEntry), fs[k]? = some e → fs'[k]? = some e) {k : Nat}
    {e : FunEntry} (hw : e.Wf fs k) : e.Wf fs' k :=
  fun M hM => hw M fun j e' hj hj' => hM j e' hj (hl j e' hj')

theorem Defs.le_add {s : SmtSort} (D : Defs) (h : UInt64) (t : Term s) (b : STerm) : D.Le (D.add h t b) := by
  refine ⟨fun i e he => ?_, fun k e he => he⟩
  simp only [Defs.add, Array.getElem?_push]
  have : i < D.entries.size := (Array.getElem?_eq_some_iff.1 he).1
  simp [Nat.ne_of_lt this, he]

theorem Defs.find?_some {D : Defs} {h : UInt64} {s : SmtSort} {t : Term s} {i : Nat} (hf : D.find? h t = some i) :
    ∃ b, D.entries[i]? = some (⟨s, t⟩, b) := by
  simp only [Defs.find?] at hf
  have hp := List.find?_some hf
  revert hp
  split
  · rename_i o b he; intro hp; exact ⟨b, Term.eq_of_same hp ▸ he⟩
  · intro hp; cases hp

theorem Defs.findFun?_some {D : Defs} {h : UInt64} {s : SmtSort} {b : Term s} {ps : List SmtSort} {k : Nat}
    (hf : D.findFun? h b ps = some k) : ∃ e, D.funs[k]? = some e ∧ e.body = ⟨s, b⟩ := by
  simp only [Defs.findFun?] at hf
  have hp := List.find?_some hf
  revert hp
  split
  · rename_i e he; intro hp
    simp only [Bool.and_eq_true] at hp
    exact ⟨e, he, Term.eq_of_same hp.1⟩
  · intro hp; cases hp

theorem Defs.wf_add {D : Defs} (hw : D.Wf) {s : SmtSort} (h : UInt64) (t : Term s) (b : STerm)
    (hb : ∀ M, D.Agree M → b.denote M = t.denote M) : (D.add h t b).Wf := by
  refine ⟨fun i o b' he M hF hj => ?_, fun k e he => hw.2 k e he⟩
  simp only [Defs.add, Array.getElem?_push] at he
  split at he
  · cases he; subst_vars
    refine hb M ⟨fun j o' b'' hj' => ?_, hF⟩
    have hlt : j < D.entries.size := (Array.getElem?_eq_some_iff.1 hj').1
    exact hj j o' b'' hlt (by simp [Defs.add, Array.getElem?_push, Nat.ne_of_lt hlt, hj'])
  · rename_i hne
    refine hw.1 i o b' he M hF fun j o' b'' hji hj' => hj j o' b'' hji ?_
    have hlt : j < D.entries.size := (Array.getElem?_eq_some_iff.1 hj').1
    simp [Defs.add, Array.getElem?_push, Nat.ne_of_lt hlt, hj']

theorem Defs.addFun_entries (D : Defs) (h : UInt64) (e : FunEntry) : (D.addFun h e).entries = D.entries := by
  cases D; rfl

theorem Defs.addFun_funs (D : Defs) (h : UInt64) (e : FunEntry) : (D.addFun h e).funs = D.funs.push e := by
  cases D; rfl

mutual
@[simp] theorem Term.denote_fields (M : SolverModel) (f : Nat → Val) (g : Nat → List Val → Val) (l : Nat → Val)
    {s : SmtSort} : (t : Term s) → t.denote { M with defs := f, calls := g, lets := l } = t.denote M
  | .shared _ a | .not a | .len a | .is _ _ a => by simp only [Term.denote, Term.denote_fields M f g l a]
  | .sel _ _ _ a => by simp only [Term.denote, Term.denote_fields M f g l a]; rfl
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => by simp only [Term.denote, Term.denote_fields M f g l a, Term.denote_fields M f g l b]
  | .ite c a b => by
    simp only [Term.denote, Term.denote_fields M f g l c, Term.denote_fields M f g l a, Term.denote_fields M f g l b]
  | .ctor _ _ args => by simp only [Term.denote, Term.denotes_fields M f g l args]
  | .app _ args => by simp only [Term.denote, IntArgs.denotes_fields M f g l args]
  | .call b args => by
    simp only [Term.denote, Term.denotes_fields M f g l args]
    exact Term.denote_fields (M.at (Term.denotes M args)) f g l b
  | .var _ | .int _ | .str _ | .bool _ | .param _ => rfl
theorem Term.denotes_fields (M : SolverModel) (f : Nat → Val) (g : Nat → List Val → Val) (l : Nat → Val) :
    (ts : List (Σ s, Term s)) → Term.denotes { M with defs := f, calls := g, lets := l } ts = Term.denotes M ts
  | [] => rfl
  | ⟨_, t⟩ :: ts => by simp only [Term.denotes, Term.denote_fields M f g l t, Term.denotes_fields M f g l ts]
theorem _root_.Tazuna.Smt.IntArgs.denotes_fields (M : SolverModel) (f : Nat → Val) (g : Nat → List Val → Val)
    (l : Nat → Val) {n : Nat} : (ts : IntArgs n) → IntArgs.denotes { M with defs := f, calls := g, lets := l } ts = IntArgs.denotes M ts
  | .nil => rfl
  | .cons t ts => by simp only [IntArgs.denotes, Term.denote_fields M f g l t, IntArgs.denotes_fields M f g l ts]
end

mutual
theorem STerm.denote_localize (M : SolverModel) : (t : STerm) → t.localize.denote M = t.denote { M with defs := M.lets }
  | .ref _ => rfl
  | .not a | .len a | .is _ _ a => by simp only [STerm.localize, STerm.denote, STerm.denote_localize M a]
  | .sel _ _ _ a => by simp only [STerm.localize, STerm.denote, STerm.denote_localize M a]; rfl
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .cat a b | .slt a b => by
    simp only [STerm.localize, STerm.denote, STerm.denote_localize M a, STerm.denote_localize M b]
  | .ite c a b => by
    simp only [STerm.localize, STerm.denote, STerm.denote_localize M c, STerm.denote_localize M a,
      STerm.denote_localize M b]
  | .ctor _ _ args => by simp only [STerm.localize, STerm.denote, STerm.denotes_localize M args]
  | .app _ args => by simp only [STerm.localize, STerm.denote, STerm.denotes_localize M args]
  | .call _ args => by simp only [STerm.localize, STerm.denote, STerm.denotes_localize M args]
  | .var _ | .int _ | .str _ | .bool _ | .param _ | .lref _ => rfl
theorem STerm.denotes_localize (M : SolverModel) : (ts : List STerm) →
    STerm.denotes M (STerm.localizes ts) = STerm.denotes { M with defs := M.lets } ts
  | [] => rfl
  | t :: ts => by simp only [STerm.localizes, STerm.denotes, STerm.denote_localize M t, STerm.denotes_localize M ts]
end

def ExtractOk (v : SolverModel → Val) (D : Defs) (r : STerm × Defs) : Prop :=
  r.2.Wf ∧ D.Le r.2 ∧ ∀ M, r.2.Agree M → r.1.denote M = v M

def ExtractsOk (vs : SolverModel → List Val) (D : Defs) (r : List STerm × Defs) : Prop :=
  r.2.Wf ∧ D.Le r.2 ∧ ∀ M, r.2.Agree M → STerm.denotes M r.1 = vs M

theorem extract_one {a : SolverModel → Val} {D : Defs} {r : STerm × Defs} (f : STerm → STerm) (g : SolverModel → Val)
    (hg : ∀ M, (∀ x, x.denote M = a M → (f x).denote M = g M)) (h : ExtractOk a D r) :
    ExtractOk g D (f r.1, r.2) :=
  ⟨h.1, h.2.1, fun M hM => hg M _ (h.2.2 M hM)⟩

theorem extract_two {a b : SolverModel → Val} {D : Defs} {r : STerm × Defs} {r' : STerm × Defs} (f : STerm → STerm → STerm)
    (g : SolverModel → Val)
    (hg : ∀ M, (∀ x y, x.denote M = a M → y.denote M = b M → (f x y).denote M = g M))
    (ha : ExtractOk a D r) (hb : ExtractOk b r.2 r') : ExtractOk g D (f r.1 r'.1, r'.2) :=
  ⟨hb.1, Defs.le_trans ha.2.1 hb.2.1, fun M hM =>
    hg M _ _ (ha.2.2 M (Defs.agree_of_le hb.2.1 hM)) (hb.2.2 M hM)⟩

theorem Defs.call_ok {s : SmtSort} {b : Term s} {args : List (Σ s, Term s)} {D : Defs} {r : List STerm × Defs}
    {body : Defs → STerm × Defs} (ha : ExtractsOk (Term.denotes · args) D r)
    (hb : ∀ E : Defs, E.Wf → ExtractOk b.denote E (body E)) :
    ExtractOk (Term.call b args).denote D (r.2.call b (args.map (·.1)) r.1 body) := by
  rcases r with ⟨as, D2⟩
  rcases hk : D2.findFun? b.hash0 b (args.map (·.1)) with _ | k
  rotate_left
  · simp only [Defs.call, hk]
    obtain ⟨⟨body, ps, ls, tx⟩, he, hb⟩ := Defs.findFun?_some hk
    subst hb
    refine ⟨ha.1, ha.2.1, fun M hM => ?_⟩
    simp only [STerm.denote, Term.denote, ha.2.2 M hM]
    exact hM.2 k _ he _
  · have hw0 : (⟨#[], {}, D2.funs, D2.funIndex⟩ : Defs).Wf := ⟨fun i o b h => by simp at h, ha.1.2⟩
    have hb := hb _ hw0
    rcases hy : body ⟨#[], {}, D2.funs, D2.funIndex⟩ with ⟨t, D1⟩
    rw [hy] at hb
    simp only [Defs.call, hk, hy]
    have hpre : ∀ (k : Nat) (e : FunEntry), D1.funs[k]? = some e → (D1.funs.push ⟨⟨_, b⟩, args.map (·.1), D1.entries, t⟩)[k]? = some e :=
      fun k e he => by
        have : k < D1.funs.size := (Array.getElem?_eq_some_iff.1 he).1
        simp [Array.getElem?_push, Nat.ne_of_lt this, he]
    have hle : D2.Le (Defs.addFun ⟨D2.entries, D2.index, D1.funs, D1.funIndex⟩ b.hash0
        ⟨⟨_, b⟩, args.map (·.1), D1.entries, t⟩) := by
      refine ⟨fun i e he => by simpa [Defs.addFun_entries] using he, fun k e he => ?_⟩
      rw [Defs.addFun_funs]
      exact hpre k e (hb.2.1.2 k e he)
    have hagree1 : ∀ M, (∀ j e', j < D1.funs.size →
        (D1.funs.push ⟨⟨_, b⟩, args.map (·.1), D1.entries, t⟩)[j]? = some e' → e'.Agree M j) → D1.FunsAgree M :=
      fun M hM j e' hj => hM j e' (Array.getElem?_eq_some_iff.1 hj).1 (hpre j e' hj)
    refine ⟨⟨fun i o b' he M hF hj => ?_, fun k e he => ?_⟩, Defs.le_trans ha.2.1 hle, fun M hM => ?_⟩
    · rw [Defs.addFun_entries] at he
      exact ha.1.1 i o b' he M (Defs.funsAgree_of_le hle hF) hj
    · rw [Defs.addFun_funs, Array.getElem?_push] at he
      split at he
      · cases he; subst_vars
        intro M hM
        exact ⟨fun i o b' he hj => hb.1.1 i o b' he M (hagree1 M hM) hj,
          fun hl => hb.2.2 M ⟨hl, hagree1 M hM⟩⟩
      · exact FunEntry.wf_of_le hpre (hb.1.2 k e he)
    · dsimp only at hM
      have e1 := hM.2 D1.funs.size ⟨⟨_, b⟩, args.map (·.1), D1.entries, t⟩ (by rw [Defs.addFun_funs]; simp)
      simp only [STerm.denote, Term.denote, ha.2.2 M (Defs.agree_of_le hle hM)]
      exact e1 _

namespace Term

mutual
theorem extract_ok {s : SmtSort} : (t : Term s) → (D : Defs) → D.Wf → ExtractOk t.denote D (t.extract D)
  | .shared h t, D, hw => by
    unfold Term.extract
    split
    · rename_i i hf
      obtain ⟨b, hb⟩ := Defs.find?_some hf
      exact ⟨hw, Defs.le_refl D, fun M hM => by simp [Term.denote, STerm.denote, hM.1 i _ b hb]⟩
    · have ih := extract_ok t D hw
      refine ⟨Defs.wf_add ih.1 h t _ fun M hM => ih.2.2 M hM, Defs.le_trans ih.2.1 (Defs.le_add _ h t _), fun M hM => ?_⟩
      have := hM.1 (t.extract D).2.entries.size ⟨_, t⟩ (t.extract D).1 (by simp [Defs.add])
      simp [Term.denote, STerm.denote, this]
  | .not a, D, hw => extract_one .not _ (fun M x hx => by simp [Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .len a, D, hw => extract_one .len _ (fun M x hx => by simp [Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .is d k a, D, hw => extract_one (.is d k) _ (fun M x hx => by simp [Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .sel d k j a, D, hw =>
    extract_one (.sel d k j) _ (fun M x hx => by simp [Term.denote, STerm.denote, hx]) (extract_ok a D hw)
  | .and a b, D, hw | .or a b, D, hw | .eq a b, D, hw | .lt a b, D, hw | .le a b, D, hw | .add a b, D, hw
  | .sub a b, D, hw | .mul a b, D, hw | .div a b, D, hw | .mod a b, D, hw | .cat a b, D, hw
  | .slt a b, D, hw => by
    have ha := extract_ok a D hw
    have hb := extract_ok b _ ha.1
    exact extract_two _ _ (fun M x y hx hy => by simp [Term.denote, STerm.denote, hx, hy]) ha hb
  | .ite c a b, D, hw => by
    have hc := extract_ok c D hw
    have ha := extract_ok a _ hc.1
    have hb := extract_ok b _ ha.1
    refine ⟨hb.1, Defs.le_trans hc.2.1 (Defs.le_trans ha.2.1 hb.2.1), fun M hM => ?_⟩
    have ea := ha.2.2 M (Defs.agree_of_le hb.2.1 hM)
    have ec := hc.2.2 M (Defs.agree_of_le (Defs.le_trans ha.2.1 hb.2.1) hM)
    simp [Term.extract, Term.denote, STerm.denote, ea, ec, hb.2.2 M hM]
  | .ctor d k args, D, hw => by
    have h := extracts_ok args D hw
    exact ⟨h.1, h.2.1, fun M hM => by simp [Term.extract, Term.denote, STerm.denote, h.2.2 M hM]⟩
  | .app f args, D, hw => by
    have h := IntArgs.extracts_ok args D hw
    exact ⟨h.1, h.2.1, fun M hM => by simp [Term.extract, Term.denote, STerm.denote, h.2.2 M hM]⟩
  | .var _, D, hw | .int _, D, hw | .str _, D, hw | .bool _, D, hw | .param _, D, hw =>
    ⟨hw, Defs.le_refl D, fun _ _ => rfl⟩
  | .call b args, D, hw =>
    have hb : ∀ E : Defs, E.Wf → ExtractOk b.denote E (b.extract E) := fun E hE => extract_ok b E hE
    by simp only [Term.extract]; exact Defs.call_ok (extracts_ok args D hw) hb
theorem extracts_ok : (ts : List (Σ s, Term s)) → (D : Defs) → D.Wf →
    ExtractsOk (Term.denotes · ts) D (Term.extracts ts D)
  | [], D, hw => ⟨hw, Defs.le_refl D, fun _ _ => rfl⟩
  | ⟨_, t⟩ :: ts, D, hw => by
    have ht := extract_ok t D hw
    have hs := extracts_ok ts _ ht.1
    refine ⟨hs.1, Defs.le_trans ht.2.1 hs.2.1, fun M hM => ?_⟩
    simp [Term.extracts, Term.denotes, STerm.denotes, ht.2.2 M (Defs.agree_of_le hs.2.1 hM), hs.2.2 M hM]
theorem _root_.Tazuna.Smt.IntArgs.extracts_ok {n : Nat} : (ts : IntArgs n) → (D : Defs) → D.Wf →
    ExtractsOk ts.denotes D (ts.extracts D)
  | .nil, D, hw => ⟨hw, Defs.le_refl D, fun _ _ => rfl⟩
  | .cons t ts, D, hw => by
    have ht := extract_ok t D hw
    have hs := IntArgs.extracts_ok ts _ ht.1
    refine ⟨hs.1, Defs.le_trans ht.2.1 hs.2.1, fun M hM => ?_⟩
    simp [IntArgs.extracts, IntArgs.denotes, STerm.denotes, ht.2.2 M (Defs.agree_of_le hs.2.1 hM), hs.2.2 M hM]
end

end Term


theorem Defs.wf_empty : ({} : Defs).Wf := ⟨fun i o b h => by simp at h, fun k e h => by simp at h⟩

theorem agree_of_sat_entries {es : Array ((Σ s, Term s) × STerm)} {M : SolverModel}
    (hw : ∀ i o b, es[i]? = some (o, b) →
      (∀ j o' b', j < i → es[j]? = some (o', b') → M.defs j = o'.2.denote M) → b.denote M = o.2.denote M)
    (hs : ∀ i o b, es[i]? = some (o, b) → M.defs i = b.denote M) :
    ∀ i o b, es[i]? = some (o, b) → M.defs i = o.2.denote M := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro o b he
    rw [hs i o b he]
    exact hw i o b he fun j o' b' hj he' => ih j hj o' b' he'

theorem FunEntry.lets_getElem? {e : FunEntry} {i : Nat} {b : STerm} (h : e.lets[i]? = some b) :
    ∃ o b0, e.locals[i]? = some (o, b0) ∧ b = b0.localize := by
  simp only [FunEntry.lets, List.getElem?_map, Array.getElem?_toList, Option.map_eq_some_iff] at h
  obtain ⟨⟨o, b0⟩, h1, rfl⟩ := h
  exact ⟨o, b0, h1, rfl⟩

theorem SolverModel.at_fields (M : SolverModel) (vs : List Val) (f : Nat → Val) (g : Nat → List Val → Val)
    (l : Nat → Val) : ({ M with defs := f, calls := g, lets := l } : SolverModel).at vs =
      { M.at vs with defs := f, calls := g, lets := l } := rfl

/-- A function's text reads as its body in a model whose functions before it agree, wherever its `let`s are bound as
its text says. -/
theorem FunEntry.sat_of_wf {fs : Array FunEntry} {k : Nat} {e : FunEntry} (hw : e.Wf fs k) {M : SolverModel}
    (hb : ∀ (j : Nat) (e' : FunEntry), j < k → fs[j]? = some e' → e'.Agree M j) (vs : List Val) (ls : Nat → Val)
    (hl : ∀ i b, e.lets[i]? = some b → ls i = b.denote { M.at vs with lets := ls }) :
    e.text.localize.denote { M.at vs with lets := ls } = e.body.2.denote (M.at vs) := by
  let Mi : SolverModel := { M.at vs with defs := ls, calls := M.calls, lets := ls }
  have hwf := hw Mi fun j e' hj he' vs' => by
    show M.calls j vs' = e'.body.2.denote ({ M.at vs' with defs := ls, calls := M.calls, lets := ls })
    rw [Term.denote_fields]; exact hb j e' hj he' vs'
  have hag := agree_of_sat_entries (M := Mi) hwf.1 fun i o b0 he => by
    have := hl i b0.localize (by simp [FunEntry.lets, List.getElem?_map, Array.getElem?_toList, he])
    show ls i = _
    rw [this, STerm.denote_localize]; rfl
  rw [STerm.denote_localize]
  have := hwf.2 hag
  have e2 : e.body.2.denote Mi = e.body.2.denote (M.at vs) := Term.denote_fields (M.at vs) ls M.calls ls e.body.2
  exact this.trans e2

theorem Defs.agree_of_sat {D : Defs} (hw : D.Wf) {M : SolverModel} (hs : D.Sat M) : D.Agree M := by
  have hF : D.FunsAgree M := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro e he vs
      have hb : ∀ (j : Nat) (e' : FunEntry), j < k → D.funs[j]? = some e' → e'.Agree M j :=
        fun j e' hj he' => ih j hj e' he'
      let ls : Nat → Val := fun i => match e.locals[i]? with
        | some (o, _) => o.2.denote (M.at vs)
        | none => .bool false
      let Mi : SolverModel := { M.at vs with defs := ls, calls := M.calls, lets := ls }
      have hwf := hw.2 k e he Mi fun j e' hj he' vs' => by
        show M.calls j vs' = e'.body.2.denote ({ M.at vs' with defs := ls, calls := M.calls, lets := ls })
        rw [Term.denote_fields]; exact hb j e' hj he' vs'
      have hloc : ∀ i o b, e.locals[i]? = some (o, b) → Mi.defs i = o.2.denote Mi := fun i o b he' => by
        show ls i = _
        simp only [ls, he']
        exact (Term.denote_fields (M.at vs) ls M.calls ls o.2).symm
      have hl : ∀ i b, e.lets[i]? = some b → ls i = b.denote { M.at vs with lets := ls } := fun i b hb' => by
        obtain ⟨o, b0, h1, rfl⟩ := FunEntry.lets_getElem? hb'
        rw [STerm.denote_localize]
        exact (hloc i o b0 h1).trans (hwf.1 i o b0 h1 fun j o' b' _ hj => hloc j o' b' hj).symm
      rw [hs.2 k e he vs ls hl]
      exact FunEntry.sat_of_wf (hw.2 k e he) hb vs ls hl
  exact ⟨agree_of_sat_entries (fun i o b he => hw.1 i o b he M hF) hs.1, hF⟩

theorem shared_agrees (ts : List (Σ s, Term s)) (M : SolverModel) (hs : (Term.extracts ts {}).2.Sat M) :
    STerm.denotes M (Term.extracts ts {}).1 = Term.denotes M ts := by
  have h := Term.extracts_ok ts {} Defs.wf_empty
  exact h.2.2 M (Defs.agree_of_sat h.1 hs)

theorem shared_conservative (ts : List (Σ s, Term s)) (M : SolverModel) :
    ∃ f g l, (Term.extracts ts {}).2.Sat { M with defs := f, calls := g, lets := l } := by
  let D := (Term.extracts ts {}).2
  have hw : D.Wf := (Term.extracts_ok ts {} Defs.wf_empty).1
  let f : Nat → Val := fun i => match D.entries[i]? with
    | some (o, _) => o.2.denote M
    | none => M.defs i
  let g : Nat → List Val → Val := fun k vs => match D.funs[k]? with
    | some e => e.body.2.denote (M.at vs)
    | none => M.calls k vs
  let M' : SolverModel := { M with defs := f, calls := g, lets := M.lets }
  have hF : D.FunsAgree M' := fun k e he vs => by
    show g k vs = e.body.2.denote ({ M.at vs with defs := f, calls := g, lets := M.lets })
    simp only [g, he, Term.denote_fields]
  have hag : ∀ i o b, D.entries[i]? = some (o, b) → M'.defs i = o.2.denote M' := fun i o b he => by
    show f i = _
    simp only [f, he]
    exact (Term.denote_fields M f g M.lets o.2).symm
  refine ⟨f, g, M.lets, fun i o b he => ?_, fun k e he vs ls hl => ?_⟩
  · rw [hag i o b he]
    exact (hw.1 i o b he M' hF fun j o' b' _ he' => hag j o' b' he').symm
  · rw [FunEntry.sat_of_wf (hw.2 k e he) (fun j e' _ he' => hF j e' he') vs ls hl]
    exact hF k e he vs

end Tazuna.Smt
