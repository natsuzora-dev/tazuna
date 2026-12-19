import Tazuna.Smt.TermTable

/-! The printer: an assertion's term as text over the term table. A node the assertion's region reaches twice or more
is defined once, `s<k>` in the script and a `let` in a function's text, after its children and before its first user;
a `call`'s body is a function `f<k>`, one per body and parameter sorts. The region of an assertion stops at nodes
earlier assertions named, and names are numbered in print order, so the text is a function of the asserted trees
(`Script.text_of_trees`), not of the ids the table gave them. -/

namespace Tazuna.Smt

/-- A function `f<k>` a script defines: its parameters' sorts, its result's sort, its `let`s in order, each reading
only those before it (`lref`), and its text. -/
structure FunText where
  params : List SmtSort
  sort : SmtSort
  lets : Array STerm
  text : STerm

/-- What a script's text defines: definition `k` is `s<k>`, with its sort and body, and function `k` is `f<k>`. A body
reads only earlier definitions and functions, and a function's text only earlier functions. -/
structure Plan where
  defs : Array (SmtSort × STerm)
  funs : Array FunText

/-- The model gives the function its text's value at each list of arguments, the text's `let`s bound in order: what
`define-fun` with parameters and `let` mean. -/
def FunText.Sat (M : SolverModel) (k : Nat) (f : FunText) : Prop :=
  ∀ vs ls, (∀ (l : Nat) (c : STerm), f.lets[l]? = some c → ls l = c.denote { M.at vs with lets := ls }) →
    M.calls k vs = f.text.denote { M.at vs with lets := ls }

/-- The model gives each definition its body's value and each function its text's: what `define-fun` means. -/
def Plan.Sat (M : SolverModel) (p : Plan) : Prop :=
  (∀ (k : Nat) (s : SmtSort) (b : STerm), p.defs[k]? = some (s, b) → M.defs k = b.denote M) ∧
    ∀ (k : Nat) (f : FunText), p.funs[k]? = some f → f.Sat M k

mutual
@[simp] theorem Term.denote_fields (M : SolverModel) (f : Nat → Val) (g : Nat → List Val → Val) (l : Nat → Val)
    {s : SmtSort} : (t : Term s) → t.denote { M with defs := f, calls := g, lets := l } = t.denote M
  | .not a | .len a | .is _ _ a => by simp only [Term.denote, Term.denote_fields M f g l a]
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

namespace Op

/-- The term of a leaf: a node no definition names. -/
def leafTerm : Op → Option STerm
  | .var n => some (.var n)
  | .int n => some (.int n)
  | .str x => some (.str x)
  | .bool b => some (.bool b)
  | .param i => some (.param i)
  | _ => none

/-- The term of a node that is no leaf and no call, from its children's terms. -/
def sterm : Op → List STerm → STerm
  | .not, [a] => .not a
  | .and, [a, b] => .and a b
  | .or, [a, b] => .or a b
  | .ite, [c, a, b] => .ite c a b
  | .eq, [a, b] => .eq a b
  | .lt, [a, b] => .lt a b
  | .le, [a, b] => .le a b
  | .add, [a, b] => .add a b
  | .sub, [a, b] => .sub a b
  | .mul, [a, b] => .mul a b
  | .div, [a, b] => .div a b
  | .mod, [a, b] => .mod a b
  | .len, [a] => .len a
  | .cat, [a, b] => .cat a b
  | .slt, [a, b] => .slt a b
  | .ctor d k, as => .ctor d k as
  | .is d k, [a] => .is d k a
  | .sel d k j, [a] => .sel d k j a
  | .app f, as => .app f as
  | _, _ => .bool false

end Op

/-- The names one scope gives, the script's (`s<k>`) or a function's (`let`): node `i` is name `names[i]`, and name
`k` is node `ids[k]`, with its sort and its text. -/
structure Scope where
  names : Std.HashMap Nat Nat
  ids : Array Nat
  defs : Array (SmtSort × STerm)

instance : EmptyCollection Scope := ⟨⟨{}, #[], #[]⟩⟩

/-- `sc` with node `i` named next, its text `b`. It takes `sc` apart first so each part grows in place. -/
def Scope.add : Scope → Nat → SmtSort → STerm → Scope
  | ⟨names, ids, defs⟩, i, s, b => ⟨names.insert i defs.size, ids.push i, defs.push (s, b)⟩

/-- The functions a script defines: the body and parameter sorts `key` are function `index[key]`, whose body is
`bodies[k]` and whose text is `texts[k]`. -/
structure Funs where
  index : Std.HashMap (Nat × List SmtSort) Nat
  bodies : Array Nat
  texts : Array FunText

instance : EmptyCollection Funs := ⟨⟨{}, #[], #[]⟩⟩

/-- `fs` with the function of `key` added next, taken apart first as `Scope.add` does. -/
def Funs.add : Funs → (Nat × List SmtSort) → FunText → Funs
  | ⟨index, bodies, texts⟩, key, f => ⟨index.insert key texts.size, bodies.push key.1, texts.push f⟩

/-- A reference to name `k`: a definition in the script, a `let` in a function. -/
def refTerm (loc : Bool) (k : Nat) : STerm := if loc then .lref k else .ref k

/-- The children a node's region goes on to: all but a call's body, which is a function of its own. -/
def regionKids (n : Node) : List Nat := match n.op with
  | .call => n.kids.toList.drop 1
  | _ => n.kids.toList

theorem mem_regionKids {n : Node} {j : Nat} (h : j ∈ regionKids n) : j ∈ n.kids.toList := by
  unfold regionKids at h; split at h
  · exact List.mem_of_mem_drop h
  · exact h

namespace TermTable

/-- `u` with the edges into each node of `i`'s region counted, the edge to `i` included. The region stops at leaves
and at nodes `names` names. -/
def uses (t : TermTable) (names : Std.HashMap Nat Nat) (i : Nat) (u : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
  match h : t.get? i with
  | none => u
  | some n =>
    if n.op.leafTerm.isSome || names.contains i then u else
    match u[i]? with
    | some c => u.insert i (c + 1)
    | none => (regionKids n).attach.foldl (fun u (x : {j // j ∈ regionKids n}) =>
        have : x.1 < i := (t.wf.fits i n h).below x.1 (Array.mem_toList_iff.1 (mem_regionKids x.2))
        t.uses names x.1 u) (u.insert i 1)
termination_by i

/-- The printer names a node used twice or more. -/
def nameIf (u : Std.HashMap Nat Nat) (loc : Bool) (i : Nat) (s : SmtSort) (r : STerm × Scope × Funs) :
    STerm × Scope × Funs :=
  match u[i]? with
  | some c => if 2 ≤ c then
      match r with
      | (e, sc, fs) => (refTerm loc sc.defs.size, sc.add i s e, fs)
    else r
  | none => r

/-- One more than the largest id of `ks`: what the walks over `ks` recurse below. -/
def kidsBound (ks : List Nat) : Nat := ks.foldr (fun j m => max (j + 1) m) 0

theorem lt_kidsBound {ks : List Nat} {j : Nat} (h : j ∈ ks) : j < kidsBound ks := by
  induction ks with
  | nil => cases h
  | cons a ks ih =>
    simp only [kidsBound, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem kidsBound_cons (a : Nat) (ks : List Nat) : kidsBound ks ≤ kidsBound (a :: ks) := by
  simp only [kidsBound, List.foldr_cons]; omega

theorem kidsBound_le {ks : List Nat} {i : Nat} (h : ∀ j ∈ ks, j < i) : kidsBound ks ≤ i := by
  induction ks with
  | nil => simp [kidsBound]
  | cons a ks ih =>
    simp only [kidsBound, List.foldr_cons] at ih ⊢
    have := h a List.mem_cons_self
    have := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    omega

mutual

/-- The text of node `i` in scope `sc`, with the functions `fs`, where `u` counts the uses in its region: a node with
two uses or more gets a name, after its children and before its first user. -/
def emit (t : TermTable) (u : Std.HashMap Nat Nat) (loc : Bool) (i : Nat) (sc : Scope) (fs : Funs) :
    STerm × Scope × Funs :=
  match h : t.get? i with
  | none => (.bool false, sc, fs)
  | some n =>
    match n.op.leafTerm with
    | some x => (x, sc, fs)
    | none =>
      match sc.names[i]? with
      | some k => (refTerm loc k, sc, fs)
      | none =>
        have : kidsBound n.kids.toList ≤ i :=
          kidsBound_le fun j hj => (t.wf.fits i n h).below j (Array.mem_toList_iff.1 hj)
        nameIf u loc i n.sort (t.emitRest u loc n.op n.kids.toList sc fs)
termination_by (i, 2)
decreasing_by
  rcases Nat.lt_or_eq_of_le this with h | h
  · exact Prod.Lex.left _ _ h
  · rw [h]; exact Prod.Lex.right _ (by decide)

/-- The text of a node of `op` over the children `ks`, neither a leaf nor named yet, before naming it. A call's body
is the function the body and its parameter sorts key, printed the first time with a region and scope of its own. -/
def emitRest (t : TermTable) (u : Std.HashMap Nat Nat) (loc : Bool) (op : Op) (ks : List Nat) (sc : Scope)
    (fs : Funs) : STerm × Scope × Funs :=
  match ks, op with
  | b :: as, .call =>
    match t.emitKids u loc as sc fs with
    | (ts, sc, fs) =>
      match fs.index[(b, as.map t.sortAt)]? with
      | some k => (.call k ts.reverse, sc, fs)
      | none =>
        match t.emit (t.uses {} b {}) true b {} fs with
        | (e, lsc, fs') =>
          (.call fs'.texts.size ts.reverse, sc,
            fs'.add (b, as.map t.sortAt) ⟨as.map t.sortAt, t.sortAt b, lsc.defs.map (·.2), e⟩)
  | ks, op =>
    match t.emitKids u loc ks sc fs with
    | (ts, sc, fs) => (op.sterm ts.reverse, sc, fs)
termination_by (kidsBound ks, 1)
decreasing_by
  · rcases Nat.lt_or_eq_of_le (kidsBound_cons b as) with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]; exact Prod.Lex.right _ (by decide)
  · exact Prod.Lex.left _ _ (lt_kidsBound List.mem_cons_self)
  · exact Prod.Lex.right _ (by decide)

/-- The printer's walk over a list of kids, in order. -/
def emitKids (t : TermTable) (u : Std.HashMap Nat Nat) (loc : Bool) (ks : List Nat) (sc : Scope) (fs : Funs) :
    List STerm × Scope × Funs :=
  ks.foldl (fun acc j => match acc with
    | (ts, sc, fs) => match t.emit u loc j sc fs with
      | (e, sc, fs) => (e :: ts, sc, fs)) ([], sc, fs)
termination_by (kidsBound ks, 0)
decreasing_by exact Prod.Lex.left _ _ (lt_kidsBound ‹_›)

end

end TermTable

/-- The value a scope's name `k` has in `M`: a definition's or a `let`'s. -/
def Scope.val (loc : Bool) (M : SolverModel) (k : Nat) : Val := if loc then M.lets k else M.defs k

/-- `M` gives each name of the scope its node's value. -/
def Scope.Agree (t : TermTable) (loc : Bool) (sc : Scope) (M : SolverModel) : Prop :=
  ∀ k i : Nat, sc.ids[k]? = some i → Scope.val loc M k = t.den M i

/-- `M` gives each function its body's value at each list of arguments. -/
def Funs.Agree (t : TermTable) (fs : Funs) (M : SolverModel) : Prop :=
  ∀ k b : Nat, fs.bodies[k]? = some b → ∀ vs, M.calls k vs = t.den (M.at vs) b

/-- Each name of the scope is a node of `t`, and its text reads as the node wherever the names before it and the
functions agree. -/
structure Scope.Ok (t : TermTable) (loc : Bool) (sc : Scope) (fs : Funs) : Prop where
  names : ∀ i k : Nat, sc.names[i]? = some k → sc.ids[k]? = some i
  size : sc.ids.size = sc.defs.size
  valid : ∀ k i : Nat, sc.ids[k]? = some i → i < t.size
  defs : ∀ k i : Nat, sc.ids[k]? = some i → ∃ s b, sc.defs[k]? = some (s, b) ∧ ∀ M,
    (∀ k' i' : Nat, k' < k → sc.ids[k']? = some i' → Scope.val loc M k' = t.den M i') → fs.Agree t M → b.denote M = t.den M i

/-- Function `k`'s `let`s read as nodes of `t` (`lids`), and its text as its body `b`, wherever the functions before
it agree. -/
def FunText.Wf (t : TermTable) (fs : Funs) (k b : Nat) (f : FunText) : Prop :=
  ∃ lids : Array Nat, lids.size = f.lets.size ∧ (∀ l i : Nat, lids[l]? = some i → i < t.size) ∧ ∀ M : SolverModel,
    (∀ j b' : Nat, j < k → fs.bodies[j]? = some b' → ∀ vs, M.calls j vs = t.den (M.at vs) b') →
    (∀ (l i : Nat) (c : STerm), lids[l]? = some i → f.lets[l]? = some c →
      (∀ l' i' : Nat, l' < l → lids[l']? = some i' → M.lets l' = t.den M i') → c.denote M = t.den M i) ∧
    ((∀ l i : Nat, lids[l]? = some i → M.lets l = t.den M i) → f.text.denote M = t.den M b)

structure Funs.Ok (t : TermTable) (fs : Funs) : Prop where
  index : ∀ (key : Nat × List SmtSort) (k : Nat), fs.index[key]? = some k → fs.bodies[k]? = some key.1
  size : fs.bodies.size = fs.texts.size
  valid : ∀ k b : Nat, fs.bodies[k]? = some b → b < t.size
  texts : ∀ k b : Nat, fs.bodies[k]? = some b → ∃ f, fs.texts[k]? = some f ∧ f.Wf t fs k b

theorem lt_of_getElem?_some {α : Type} {a : Array α} {k : Nat} {x : α} (h : a[k]? = some x) : k < a.size := by
  by_cases hk : k < a.size
  · exact hk
  · rw [Array.getElem?_eq_none (by omega)] at h; cases h

theorem getElem?_push_lt' {α : Type} {a : Array α} {x : α} {k : Nat} (h : k < a.size) : (a.push x)[k]? = a[k]? := by
  rw [Array.getElem?_push]; simp [show k ≠ a.size by omega]

theorem STerm.denotes_eq (M : SolverModel) : (ts : List STerm) → STerm.denotes M ts = ts.map (·.denote M)
  | [] => rfl
  | t :: ts => by simp [STerm.denotes, STerm.denotes_eq M ts]

namespace TermTable

theorem den_fields (t : TermTable) (M : SolverModel) (f : Nat → Val) (g : Nat → List Val → Val) (l : Nat → Val)
    (i : Nat) : t.den { M with defs := f, calls := g, lets := l } i = t.den M i := by
  rw [den_eq, den_eq, Term.denote_fields]

theorem den_lets (t : TermTable) (M : SolverModel) (l : Nat → Val) (i : Nat) :
    t.den { M with lets := l } i = t.den M i := den_fields t M M.defs M.calls l i

end TermTable

theorem Op.leafTerm_denote {op : Op} {x : STerm} (h : op.leafTerm = some x) (M : SolverModel)
    (fs : List (SolverModel → Val)) : x.denote M = op.eval M fs := by
  cases op <;> simp [Op.leafTerm] at h <;> subst h <;> rfl

/-- A node that is no leaf and no call with children reads as its children's terms do. -/
theorem Op.sterm_denote (M : SolverModel) {op : Op} (hl : op.leafTerm = none) {ts : List STerm}
    {fs : List (SolverModel → Val)} (hc : op = .call → fs = []) (h : ts.map (·.denote M) = fs.map (· M)) :
    (op.sterm ts).denote M = op.eval M fs := by
  cases op
  case ctor d k =>
    simp only [Op.sterm, Op.eval, STerm.denote, STerm.denotes_eq, h]
  case app f =>
    simp only [Op.sterm, Op.eval, STerm.denote, STerm.denotes_eq, h, List.map_map, Function.comp_def]
  case call =>
    have := hc rfl; subst this
    rcases ts with _ | ⟨a, ts⟩
    · rfl
    · simp at h
  all_goals first
    | (simp [Op.leafTerm] at hl; done)
    | skip
  all_goals
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ts⟩⟩⟩⟩ <;>
    rcases fs with _ | ⟨fa, _ | ⟨fb, _ | ⟨fc, _ | ⟨fd, fs⟩⟩⟩⟩ <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, and_false,
      List.nil_eq, List.cons_ne_nil, and_true] at h <;>
    simp only [Op.sterm, Op.eval, STerm.denote, h]
  all_goals (generalize fa M = v; cases v <;> rfl)

namespace Scope

/-- `sc'` keeps every name of `sc`. -/
def Ext (sc sc' : Scope) : Prop := ∀ k j : Nat, sc.ids[k]? = some j → sc'.ids[k]? = some j

theorem Ext.refl (sc : Scope) : sc.Ext sc := fun _ _ h => h

theorem Ext.trans {a b c : Scope} (h₁ : a.Ext b) (h₂ : b.Ext c) : a.Ext c := fun k j h => h₂ k j (h₁ k j h)

theorem Agree.of_ext {t : TermTable} {loc : Bool} {sc sc' : Scope} {M : SolverModel} (h : sc.Ext sc')
    (ha : Scope.Agree t loc sc' M) : Scope.Agree t loc sc M := fun k i hk => ha k i (h k i hk)

@[simp] theorem add_ids (sc : Scope) (i : Nat) (s : SmtSort) (b : STerm) : (sc.add i s b).ids = sc.ids.push i := by
  cases sc; rfl

@[simp] theorem add_defs (sc : Scope) (i : Nat) (s : SmtSort) (b : STerm) :
    (sc.add i s b).defs = sc.defs.push (s, b) := by
  cases sc; rfl

@[simp] theorem add_names (sc : Scope) (i : Nat) (s : SmtSort) (b : STerm) :
    (sc.add i s b).names = sc.names.insert i sc.defs.size := by
  cases sc; rfl

theorem ext_add (sc : Scope) (i : Nat) (s : SmtSort) (b : STerm) : sc.Ext (sc.add i s b) := fun k j h => by
  rw [add_ids, getElem?_push_lt' (by have := lt_of_getElem?_some h; omega)]; exact h

@[simp] theorem empty_ids : ({} : Scope).ids = #[] := rfl
@[simp] theorem empty_defs : ({} : Scope).defs = #[] := rfl
@[simp] theorem empty_names : ({} : Scope).names = {} := rfl

end Scope

namespace Funs

/-- `fs'` keeps every function of `fs`. -/
def Ext (fs fs' : Funs) : Prop := ∀ k b : Nat, fs.bodies[k]? = some b → fs'.bodies[k]? = some b

theorem Ext.refl (fs : Funs) : fs.Ext fs := fun _ _ h => h

theorem Ext.trans {a b c : Funs} (h₁ : a.Ext b) (h₂ : b.Ext c) : a.Ext c := fun k j h => h₂ k j (h₁ k j h)

theorem Agree.of_ext {t : TermTable} {fs fs' : Funs} {M : SolverModel} (h : fs.Ext fs') (ha : fs'.Agree t M) :
    fs.Agree t M := fun k b hk => ha k b (h k b hk)

@[simp] theorem add_bodies (fs : Funs) (key : Nat × List SmtSort) (f : FunText) :
    (fs.add key f).bodies = fs.bodies.push key.1 := by
  cases fs; rfl

@[simp] theorem add_texts (fs : Funs) (key : Nat × List SmtSort) (f : FunText) :
    (fs.add key f).texts = fs.texts.push f := by
  cases fs; rfl

@[simp] theorem add_index (fs : Funs) (key : Nat × List SmtSort) (f : FunText) :
    (fs.add key f).index = fs.index.insert key fs.texts.size := by
  cases fs; rfl

theorem ext_add (fs : Funs) (key : Nat × List SmtSort) (f : FunText) : fs.Ext (fs.add key f) := fun k j h => by
  rw [add_bodies, getElem?_push_lt' (by have := lt_of_getElem?_some h; omega)]; exact h

@[simp] theorem empty_bodies : ({} : Funs).bodies = #[] := rfl
@[simp] theorem empty_texts : ({} : Funs).texts = #[] := rfl
@[simp] theorem empty_index : ({} : Funs).index = {} := rfl

end Funs

theorem FunText.Wf.mono {t : TermTable} {fs fs' : Funs} {k b : Nat} {f : FunText} (h : f.Wf t fs k b)
    (he : fs.Ext fs') : f.Wf t fs' k b := by
  obtain ⟨lids, hs, hv, hw⟩ := h
  exact ⟨lids, hs, hv, fun M hc => hw M fun j b' hj hb vs => hc j b' hj (he j b' hb) vs⟩

theorem Scope.Ok.funs {t : TermTable} {loc : Bool} {sc : Scope} {fs fs' : Funs} (h : sc.Ok t loc fs)
    (he : fs.Ext fs') : sc.Ok t loc fs' :=
  ⟨h.names, h.size, h.valid, fun k i hk => by
    obtain ⟨s, b, hd, hb⟩ := h.defs k i hk
    exact ⟨s, b, hd, fun M hp ha => hb M hp (Funs.Agree.of_ext he ha)⟩⟩

theorem Scope.ok_empty (t : TermTable) (loc : Bool) (fs : Funs) : ({} : Scope).Ok t loc fs :=
  ⟨fun i k h => by simp at h, rfl, fun k i h => by simp at h, fun k i h => by simp at h⟩

theorem Funs.ok_empty (t : TermTable) : ({} : Funs).Ok t :=
  ⟨fun key k h => by simp at h, rfl, fun k b h => by simp at h, fun k b h => by simp at h⟩

/-- Naming node `i` next keeps a scope sound, where its text reads as the node. -/
theorem Scope.Ok.add {t : TermTable} {loc : Bool} {sc : Scope} {fs : Funs} {i : Nat} {s : SmtSort} {b : STerm}
    (h : sc.Ok t loc fs) (hi : i < t.size)
    (hb : ∀ M, Scope.Agree t loc sc M → fs.Agree t M → b.denote M = t.den M i) : (sc.add i s b).Ok t loc fs where
  names i' k hk := by
    rw [Scope.add_names, Std.HashMap.getElem?_insert] at hk
    rw [Scope.add_ids, Array.getElem?_push]
    split at hk
    · rename_i he
      simp only [beq_iff_eq] at he; subst he
      simp only [Option.some.injEq] at hk; subst hk
      simp [h.size]
    · have := h.names i' k hk
      have := lt_of_getElem?_some this
      simpa [show k ≠ sc.ids.size by omega] using h.names i' k hk
  size := by simp [h.size]
  valid k i' hk := by
    rw [Scope.add_ids, Array.getElem?_push] at hk
    split at hk
    · cases hk; exact hi
    · exact h.valid k i' hk
  defs k i' hk := by
    rw [Scope.add_ids, Array.getElem?_push] at hk
    split at hk
    · rename_i hks
      cases hk
      refine ⟨s, b, by simp [hks, h.size], fun M hp ha => hb M (fun k' j hj => ?_) ha⟩
      have hlt := lt_of_getElem?_some hj
      exact hp k' j (by omega) (by rw [Scope.add_ids, getElem?_push_lt' (by omega)]; exact hj)
    · rename_i hks
      obtain ⟨s', b', hd, hb'⟩ := h.defs k i' hk
      have hlt := lt_of_getElem?_some hk
      refine ⟨s', b', ?_, fun M hp ha => hb' M (fun k' j hk' hj => hp k' j hk' ?_) ha⟩
      · rw [Scope.add_defs, getElem?_push_lt' (by rw [← h.size]; omega)]; exact hd
      · have := lt_of_getElem?_some hj
        rw [Scope.add_ids, getElem?_push_lt' (by omega)]; exact hj

/-- Adding a function next keeps the functions sound, where its text reads as its body. -/
theorem Funs.Ok.add {t : TermTable} {fs : Funs} {key : Nat × List SmtSort} {f : FunText} (h : fs.Ok t)
    (hb : key.1 < t.size) (hw : f.Wf t fs fs.texts.size key.1) : (fs.add key f).Ok t where
  index key' k hk := by
    rw [Funs.add_index, Std.HashMap.getElem?_insert] at hk
    rw [Funs.add_bodies, Array.getElem?_push]
    split at hk
    · rename_i he
      simp only [beq_iff_eq] at he; subst he
      simp only [Option.some.injEq] at hk; subst hk
      simp [h.size]
    · have := h.index key' k hk
      have := lt_of_getElem?_some this
      simpa [show k ≠ fs.bodies.size by omega] using h.index key' k hk
  size := by simp [h.size]
  valid k b' hk := by
    rw [Funs.add_bodies, Array.getElem?_push] at hk
    split at hk
    · cases hk; exact hb
    · exact h.valid k b' hk
  texts k b' hk := by
    rw [Funs.add_bodies, Array.getElem?_push] at hk
    split at hk
    · rename_i hks
      cases hk
      have hk : k = fs.texts.size := by rw [hks, h.size]
      subst hk
      exact ⟨f, by simp, hw.mono (Funs.ext_add fs key f)⟩
    · obtain ⟨g, hg, hgw⟩ := h.texts k b' hk
      have hlt := lt_of_getElem?_some hk
      refine ⟨g, ?_, hgw.mono (Funs.ext_add fs key f)⟩
      rw [Funs.add_texts, getElem?_push_lt' (by rw [← h.size]; omega)]; exact hg

/-- What `emit` keeps and gives: sound names and functions, the old ones kept, and a text that reads as node `i`
wherever they agree. -/
structure EmitOk (t : TermTable) (loc : Bool) (i : Nat) (sc : Scope) (fs : Funs) (r : STerm × Scope × Funs) :
    Prop where
  scope : r.2.1.Ok t loc r.2.2
  funs : r.2.2.Ok t
  sext : sc.Ext r.2.1
  fext : fs.Ext r.2.2
  den : ∀ M, Scope.Agree t loc r.2.1 M → r.2.2.Agree t M → r.1.denote M = t.den M i

/-- The children's walk keeps names and functions sound, and their texts read as the children. -/
def KidsOk (t : TermTable) (loc : Bool) (sc : Scope) (fs : Funs) (pre : List Nat)
    (acc : List STerm × Scope × Funs) : Prop :=
  acc.2.1.Ok t loc acc.2.2 ∧ acc.2.2.Ok t ∧ sc.Ext acc.2.1 ∧ fs.Ext acc.2.2 ∧
    ∀ M, Scope.Agree t loc acc.2.1 M → acc.2.2.Agree t M → acc.1.reverse.map (·.denote M) = pre.map (t.den M)

theorem List.foldl_inv {α β : Type} (P : List α → β → Prop) (f : β → α → β) :
    (l pre : List α) → (b : β) → P pre b → (∀ x ∈ l, ∀ pre b, P pre b → P (pre ++ [x]) (f b x)) →
      P (pre ++ l) (l.foldl f b)
  | [], pre, b, h, _ => by simpa using h
  | x :: l, pre, b, h, hs => by
    have := List.foldl_inv P f l (pre ++ [x]) (f b x) (hs x (by simp) pre b h) fun y hy => hs y (by simp [hy])
    simpa using this

theorem KidsOk.step {t : TermTable} {loc : Bool} {sc : Scope} {fs : Funs} {pre : List Nat} {j : Nat}
    {acc : List STerm × Scope × Funs} (h : KidsOk t loc sc fs pre acc) {r : STerm × Scope × Funs}
    (hr : EmitOk t loc j acc.2.1 acc.2.2 r) : KidsOk t loc sc fs (pre ++ [j]) (r.1 :: acc.1, r.2.1, r.2.2) := by
  obtain ⟨_, _, hs, hf, hd⟩ := h
  refine ⟨hr.scope, hr.funs, hs.trans hr.sext, hf.trans hr.fext, fun M ha hfa => ?_⟩
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
  rw [hd M (Scope.Agree.of_ext hr.sext ha) (Funs.Agree.of_ext hr.fext hfa), hr.den M ha hfa]

/-- Naming the node keeps `emit`'s guarantees. -/
theorem EmitOk.name {t : TermTable} {loc : Bool} {i : Nat} {sc : Scope} {fs : Funs} {r : STerm × Scope × Funs}
    (h : EmitOk t loc i sc fs r) (hi : i < t.size) (s : SmtSort) :
    EmitOk t loc i sc fs (refTerm loc r.2.1.defs.size, r.2.1.add i s r.1, r.2.2) where
  scope := h.scope.add hi fun M ha hfa => h.den M ha hfa
  funs := h.funs
  sext := h.sext.trans (Scope.ext_add _ _ _ _)
  fext := h.fext
  den M ha hfa := by
    have hk : (r.2.1.add i s r.1).ids[r.2.1.defs.size]? = some i := by simp [← h.scope.size]
    have := ha _ _ hk
    simp only [Scope.val] at this
    cases loc <;> simpa [refTerm, STerm.denote] using this

/-- The printer's state for a script over `t`: its definitions and functions, each with what it reads as. -/
structure Printed (t : TermTable) where
  scope : Scope
  funs : Funs
  ok : scope.Ok t false funs ∧ funs.Ok t


theorem TermTable.emit_ok (t : TermTable) (u : Std.HashMap Nat Nat) (loc : Bool) (i : Nat) (sc : Scope) (fs : Funs)
    (hs : sc.Ok t loc fs) (hf : fs.Ok t) : EmitOk t loc i sc fs (t.emit u loc i sc fs) := by
  induction i using Nat.strongRecOn generalizing u loc sc fs with
  | _ i ih =>
  rw [TermTable.emit]
  split
  · rename_i h
    exact ⟨hs, hf, .refl _, .refl _, fun M _ _ => by simp [STerm.denote, den_none h]⟩
  rename_i n h
  have below : ∀ j ∈ n.kids.toList, j < i := fun j hj => (t.wf.fits i n h).below j (Array.mem_toList_iff.1 hj)
  have kids : ∀ ks : List Nat, (∀ j ∈ ks, j < i) → KidsOk t loc sc fs ks (t.emitKids u loc ks sc fs) := by
    intro ks hks
    rw [emitKids]
    have := List.foldl_inv (KidsOk t loc sc fs) (fun acc j => match acc with
      | (ts, sc, fs) => match t.emit u loc j sc fs with
        | (e, sc, fs) => (e :: ts, sc, fs)) ks [] ([], sc, fs)
      ⟨hs, hf, .refl _, .refl _, fun _ _ _ => rfl⟩ fun x hx pre acc hacc => by
        obtain ⟨ts, sc1, fs1⟩ := acc
        have hx := ih x (hks x hx) u loc sc1 fs1 hacc.1 hacc.2.1
        dsimp only
        generalize t.emit u loc x sc1 fs1 = r at hx ⊢
        obtain ⟨e, sc2, fs2⟩ := r
        exact KidsOk.step hacc hx
    simpa using this
  split
  · rename_i x hx
    exact ⟨hs, hf, .refl _, .refl _, fun M _ _ => by rw [den_get h]; exact Op.leafTerm_denote hx M _⟩
  rename_i hx
  split
  · rename_i k hk
    refine ⟨hs, hf, .refl _, .refl _, fun M ha _ => ?_⟩
    have := ha k i (hs.names i k hk)
    cases loc <;> simpa [refTerm, STerm.denote, Scope.val] using this
  rename_i hnm
  have hr : EmitOk t loc i sc fs (t.emitRest u loc n.op n.kids.toList sc fs) := by
    unfold emitRest
    split
    · rename_i b as hk hop
      have hks : ∀ j ∈ as, j < i := fun j hj => below j (by rw [hk]; exact List.mem_cons_of_mem _ hj)
      have ha := kids as hks
      generalize t.emitKids u loc as sc fs = a at ha ⊢
      obtain ⟨ts, sc1, fs1⟩ := a
      obtain ⟨hs1, hf1, hse, hfe, hd⟩ := ha
      simp only at hs1 hf1 hse hfe hd ⊢
      have hden : ∀ M, t.den M i = t.den (M.at (as.map (t.den M))) b := fun M => by
        rw [den_get h, hk, hop]; simp [Op.eval, List.map_map, Function.comp_def]
      split
      · rename_i k hk'
        refine ⟨hs1, hf1, hse, hfe, fun M ha hfa => ?_⟩
        simp only [STerm.denote, STerm.denotes_eq]
        rw [hd M ha hfa, hden M]
        exact hfa k b (hf1.index _ k hk') _
      · rename_i hnone
        have hb : b < i := below b (by rw [hk]; exact List.mem_cons_self)
        have hi := ih b hb (t.uses {} b {}) true {} fs1 (Scope.ok_empty _ _ _) hf1
        generalize t.emit (t.uses {} b {}) true b {} fs1 = r2 at hi ⊢
        obtain ⟨e, lsc, fs2⟩ := r2
        obtain ⟨hls, hf2, -, hfe2, hd2⟩ := hi
        simp only at hls hf2 hfe2 hd2 ⊢
        have hbt : b < t.size := by have := get?_lt h; omega
        refine ⟨hs1.funs (hfe2.trans (Funs.ext_add _ _ _)), hf2.add hbt ?_, hse,
          hfe.trans (hfe2.trans (Funs.ext_add _ _ _)), fun M ha hfa => ?_⟩
        · refine ⟨lsc.ids, by simp [hls.size], fun l i' hl => hls.valid l i' hl, fun M hc => ?_⟩
          have hfa2 : fs2.Agree t M := fun j b' hj vs =>
            hc j b' (by rw [← hf2.size]; exact lt_of_getElem?_some hj) hj vs
          refine ⟨fun l i' c hl hc' hp => ?_, fun hl => ?_⟩
          · obtain ⟨s', b', hd', hb'⟩ := hls.defs l i' hl
            have : c = b' := by
              simp only [Array.getElem?_map, hd', Option.map_some, Option.some.injEq] at hc'; exact hc'.symm
            subst this
            exact hb' M (fun k' i'' hk' hj => by simpa [Scope.val] using hp k' i'' hk' hj) hfa2
          · exact hd2 M (fun k i' hk => by simpa [Scope.val] using hl k i' hk) hfa2
        · simp only [STerm.denote, STerm.denotes_eq]
          rw [hd M ha (Funs.Agree.of_ext (hfe2.trans (Funs.ext_add _ _ _)) hfa), hden M]
          exact hfa _ b (by simp [← hf2.size]) _
    · rename_i ks op' hne
      have ha := kids n.kids.toList below
      generalize t.emitKids u loc n.kids.toList sc fs = a at ha ⊢
      obtain ⟨ts, sc1, fs1⟩ := a
      obtain ⟨hs1, hf1, hse, hfe, hd⟩ := ha
      simp only at hs1 hf1 hse hfe hd ⊢
      refine ⟨hs1, hf1, hse, hfe, fun M ha hfa => ?_⟩
      rw [den_get h]
      exact Op.sterm_denote M hx (fun hop => by
        rcases hl : n.kids.toList with _ | ⟨b, as⟩
        · simp
        · exact (hne b as hl hop).elim) (by rw [hd M ha hfa]; simp [List.map_map, Function.comp_def])
  unfold nameIf
  split
  · split
    · generalize t.emitRest u loc n.op n.kids.toList sc fs = r at hr ⊢
      obtain ⟨e, sc1, fs1⟩ := r
      exact hr.name (get?_lt h) n.sort
    · exact hr
  · exact hr

/-- A function's text reads as its body where the functions before it agree and its `let`s are bound as its text
says. -/
theorem FunText.Wf.text_eq {t : TermTable} {fs : Funs} {k b : Nat} {f : FunText} (hw : f.Wf t fs k b)
    {M : SolverModel} (hc : ∀ j b' : Nat, j < k → fs.bodies[j]? = some b' → ∀ vs, M.calls j vs = t.den (M.at vs) b')
    (vs : List Val) (ls : Nat → Val) (hl : ∀ (l : Nat) (c : STerm), f.lets[l]? = some c →
      ls l = c.denote { M.at vs with lets := ls }) :
    f.text.denote { M.at vs with lets := ls } = t.den (M.at vs) b := by
  obtain ⟨lids, hsz, _, hw⟩ := hw
  have hw' := hw { M.at vs with lets := ls } fun j b' hj hb vs' => by
    show M.calls j vs' = t.den { M.at vs' with lets := ls } b'
    rw [hc j b' hj hb vs']; exact (t.den_lets (M.at vs') ls b').symm
  have hag : ∀ l i : Nat, lids[l]? = some i → ls l = t.den { M.at vs with lets := ls } i := by
    intro l
    induction l using Nat.strongRecOn with
    | _ l ih =>
      intro i hi
      have hlt := lt_of_getElem?_some hi
      have hc' : f.lets[l]? = some f.lets[l] := Array.getElem?_eq_getElem (by omega)
      rw [hl l _ hc']
      exact hw'.1 l i _ hi hc' fun l' i' hl' hi' => ih l' hl' i' hi'
  rw [hw'.2 hag, t.den_lets]

theorem Scope.Ok.le {t t' : TermTable} {loc : Bool} {sc : Scope} {fs : Funs} (h : sc.Ok t loc fs) (hf : fs.Ok t)
    (hle : t.Le t') : sc.Ok t' loc fs where
  names := h.names
  size := h.size
  valid k i hk := hle.lt (h.valid k i hk)
  defs k i hk := by
    obtain ⟨s, b, hd, hb⟩ := h.defs k i hk
    refine ⟨s, b, hd, fun M hp ha => ?_⟩
    rw [t.den_le hle M (h.valid k i hk)]
    exact hb M (fun k' i' hk' hi' => by rw [hp k' i' hk' hi', t.den_le hle M (h.valid k' i' hi')])
      fun j b' hj vs => by rw [ha j b' hj vs, t.den_le hle _ (hf.valid j b' hj)]

theorem Funs.Ok.le {t t' : TermTable} {fs : Funs} (h : fs.Ok t) (hle : t.Le t') : fs.Ok t' where
  index := h.index
  size := h.size
  valid k b hk := hle.lt (h.valid k b hk)
  texts k b hk := by
    obtain ⟨f, hf, lids, hsz, hv, hw⟩ := h.texts k b hk
    refine ⟨f, hf, lids, hsz, fun l i hl => hle.lt (hv l i hl), fun M hc => ?_⟩
    have hw' := hw M fun j b' hj hb vs => by rw [hc j b' hj hb vs, t.den_le hle _ (h.valid j b' hb)]
    refine ⟨fun l i c hl hc' hp => ?_, fun hl => ?_⟩
    · rw [t.den_le hle M (hv l i hl)]
      exact hw'.1 l i c hl hc' fun l' i' hl' hi' => by rw [hp l' i' hl' hi', t.den_le hle M (hv l' i' hi')]
    · rw [t.den_le hle M (h.valid k b hk)]
      exact hw'.2 fun l i hi => by rw [hl l i hi, t.den_le hle M (hv l i hi)]

namespace Printed

def empty (t : TermTable) : Printed t := ⟨{}, {}, Scope.ok_empty _ _ _, Funs.ok_empty _⟩

/-- The text of assertion `i`, its region counted, and the state with the names it gave. -/
def addRoot {t : TermTable} : Printed t → Nat → STerm × Printed t
  | ⟨sc, fs, ok⟩, i =>
    have h := t.emit_ok (t.uses sc.names i {}) false i sc fs ok.1 ok.2
    match e : t.emit (t.uses sc.names i {}) false i sc fs with
    | (g, sc', fs') => (g, ⟨sc', fs', by rw [e] at h; exact ⟨h.scope, h.funs⟩⟩)

theorem addRoot_ok {t : TermTable} (p : Printed t) (i : Nat) :
    EmitOk t false i p.scope p.funs ((p.addRoot i).1, (p.addRoot i).2.scope, (p.addRoot i).2.funs) := by
  obtain ⟨sc, fs, ok⟩ := p
  have h := t.emit_ok (t.uses sc.names i {}) false i sc fs ok.1 ok.2
  simp only [addRoot]
  exact h

/-- The texts of assertions `is` in order, and the state with the names they gave. -/
def addRoots {t : TermTable} : Printed t → List Nat → List STerm × Printed t
  | p, [] => ([], p)
  | p, i :: is =>
    let r := p.addRoot i
    let rs := r.2.addRoots is
    (r.1 :: rs.1, rs.2)

theorem addRoots_ext {t : TermTable} (p : Printed t) :
    (is : List Nat) → p.scope.Ext (p.addRoots is).2.scope ∧ p.funs.Ext (p.addRoots is).2.funs
  | [] => ⟨.refl _, .refl _⟩
  | i :: is => by
    have h := addRoot_ok p i
    have ih := addRoots_ext (p.addRoot i).2 is
    exact ⟨h.sext.trans ih.1, h.fext.trans ih.2⟩

def plan {t : TermTable} (p : Printed t) : Plan := ⟨p.scope.defs, p.funs.texts⟩

/-- Where `M` satisfies the plan, it gives each definition and function the value of its node. -/
theorem agrees {t : TermTable} (p : Printed t) {M : SolverModel} (hs : p.plan.Sat M) :
    Scope.Agree t false p.scope M ∧ p.funs.Agree t M := by
  obtain ⟨sc, fs, hsc, hfs⟩ := p
  have hF : fs.Agree t M := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro b hb vs
      obtain ⟨f, hf, hw⟩ := hfs.texts k b hb
      have hc : ∀ j b' : Nat, j < k → fs.bodies[j]? = some b' → ∀ vs, M.calls j vs = t.den (M.at vs) b' :=
        fun j b' hj hb' => ih j hj b' hb'
      obtain ⟨lids, hsz, hv, hw'⟩ := id hw
      let ls : Nat → Val := fun l => match lids[l]? with
        | some i => t.den (M.at vs) i
        | none => .bool false
      have hw'' := hw' { M.at vs with lets := ls } fun j b' hj hb' vs' => by
        show M.calls j vs' = t.den { M.at vs' with lets := ls } b'
        rw [hc j b' hj hb' vs']; exact (t.den_lets (M.at vs') ls b').symm
      have hl : ∀ (l : Nat) (c : STerm), f.lets[l]? = some c → ls l = c.denote { M.at vs with lets := ls } := by
        intro l c hc'
        have hlt := lt_of_getElem?_some hc'
        have hi : lids[l]? = some lids[l] := Array.getElem?_eq_getElem (by omega)
        rw [hw''.1 l _ c hi hc' fun l' i' _ hi' => by simp only [ls, hi', t.den_lets]]
        simp only [ls, hi, t.den_lets]
      rw [hs.2 k f hf vs ls hl]
      exact hw.text_eq hc vs ls hl
  refine ⟨?_, hF⟩
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i hi
    obtain ⟨s, b, hd, hb⟩ := hsc.defs k i hi
    show M.defs k = t.den M i
    rw [hs.1 k s b hd]
    exact hb M (fun k' i' hk' hi' => ih k' hk' i' hi') hF

/-- Every model extends, in its definitions, functions and `let`s alone, to one that satisfies the plan. -/
theorem conservative {t : TermTable} (p : Printed t) (M : SolverModel) :
    ∃ f g l, p.plan.Sat { M with defs := f, calls := g, lets := l } := by
  obtain ⟨sc, fs, hsc, hfs⟩ := p
  let f : Nat → Val := fun k => match sc.ids[k]? with
    | some i => t.den M i
    | none => M.defs k
  let g : Nat → List Val → Val := fun k vs => match fs.bodies[k]? with
    | some b => t.den (M.at vs) b
    | none => M.calls k vs
  let M' : SolverModel := { M with defs := f, calls := g, lets := M.lets }
  have hF : fs.Agree t M' := fun k b hb vs => by
    show g k vs = t.den { M.at vs with defs := f, calls := g, lets := M.lets } b
    simp only [g, hb, t.den_fields]
  have hS : Scope.Agree t false sc M' := fun k i hk => by
    show f k = t.den { M with defs := f, calls := g, lets := M.lets } i
    simp only [f, hk, t.den_fields]
  refine ⟨f, g, M.lets, fun k s b hk => ?_, fun k ft hk vs ls hl => ?_⟩
  · have hlt := lt_of_getElem?_some hk
    obtain ⟨i, hi⟩ : ∃ i, sc.ids[k]? = some i := ⟨_, Array.getElem?_eq_getElem (by rw [hsc.size]; exact hlt)⟩
    obtain ⟨s', b', hd, hb'⟩ := hsc.defs k _ hi
    have hk' : sc.defs[k]? = some (s, b) := hk
    rw [hk'] at hd; cases hd
    rw [hb' M' (fun k' i' _ hj => hS k' i' hj) hF]
    exact hS k _ hi
  · have hlt := lt_of_getElem?_some hk
    obtain ⟨b, hb⟩ : ∃ b, fs.bodies[k]? = some b := ⟨_, Array.getElem?_eq_getElem (by rw [hfs.size]; exact hlt)⟩
    obtain ⟨ft', hft', hw⟩ := hfs.texts k _ hb
    have hk' : fs.texts[k]? = some ft := hk
    rw [hk'] at hft'; cases hft'
    rw [hw.text_eq (fun j b' _ hb' => hF j b' hb') vs ls hl]
    exact hF k _ hb vs

/-- The texts of assertions `is` read as their nodes wherever the plan holds. -/
theorem addRoots_den {t : TermTable} (p : Printed t) : (is : List Nat) → ∀ M, (p.addRoots is).2.plan.Sat M →
    (p.addRoots is).1.map (·.denote M) = is.map (t.den M)
  | [], _, _ => rfl
  | i :: is, M, hs => by
    have h := addRoot_ok p i
    have hx := addRoots_ext (p.addRoot i).2 is
    have ih := addRoots_den (p.addRoot i).2 is M hs
    have ha := agrees _ hs
    simp only [addRoots, List.map_cons]
    rw [ih, h.den M (Scope.Agree.of_ext hx.1 ha.1) (Funs.Agree.of_ext hx.2 ha.2)]

/-- The state over a table that keeps every node of `t`. -/
def rebase {t t' : TermTable} : Printed t → t.Le t' → Printed t'
  | ⟨sc, fs, hsc, hfs⟩, h => ⟨sc, fs, hsc.le hfs h, hfs.le h⟩

end Printed

end Tazuna.Smt
