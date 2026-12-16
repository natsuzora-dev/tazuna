import Tazuna.Smt.Text

namespace Tazuna.Smt

open Tazuna.Ir.Literal (decimalDigits digitChar)

def decChars (n : Nat) : List Char := (decimalDigits n).map digitChar

def readDigits (acc : Nat) : List Char → Nat × List Char
  | c :: cs => if isDigit c then readDigits (acc * 10 + (c.toNat - 48)) cs else (acc, c :: cs)
  | [] => (acc, [])

def readNat : List Char → Option (Nat × List Char)
  | c :: cs => if isDigit c then some (readDigits (c.toNat - 48) cs) else none
  | [] => none

inductive Name where
  | var (n : Nat)
  | ctor (d k : Nat)
  | sel (d k j : Nat)
  | def_ (i : Nat)
  | fn (f : Nat)
  | param (i : Nat)
  | fun_ (k : Nat)
  | local_ (i : Nat)
deriving DecidableEq, Repr

def Name.chars : Name → List Char
  | .var n => 'v' :: decChars n
  | .ctor d k => 'D' :: decChars d ++ '_' :: decChars k
  | .sel d k j => 'D' :: decChars d ++ '_' :: decChars k ++ '_' :: decChars j
  | .def_ i => 's' :: decChars i
  | .fn f => 'u' :: decChars f
  | .param i => 'p' :: decChars i
  | .fun_ k => 'f' :: decChars k
  | .local_ i => 'l' :: decChars i

def Name.text (n : Name) : String := String.ofList n.chars

def Name.read : List Char → Option Name
  | 'v' :: cs => match readNat cs with
    | some (n, []) => some (.var n)
    | _ => none
  | 's' :: cs => match readNat cs with
    | some (i, []) => some (.def_ i)
    | _ => none
  | 'u' :: cs => match readNat cs with
    | some (f, []) => some (.fn f)
    | _ => none
  | 'p' :: cs => match readNat cs with
    | some (i, []) => some (.param i)
    | _ => none
  | 'f' :: cs => match readNat cs with
    | some (k, []) => some (.fun_ k)
    | _ => none
  | 'l' :: cs => match readNat cs with
    | some (i, []) => some (.local_ i)
    | _ => none
  | 'D' :: cs => match readNat cs with
    | some (d, '_' :: cs) => match readNat cs with
      | some (k, []) => some (.ctor d k)
      | some (k, '_' :: cs) => match readNat cs with
        | some (j, []) => some (.sel d k j)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

inductive Op1 where
  | not | len
deriving DecidableEq, Repr

inductive Op2 where
  | and | or | eq | lt | le | add | sub | mul | div | mod | cat | slt
deriving DecidableEq, Repr

inductive Sym where
  | op1 (o : Op1)
  | op2 (o : Op2)
  | ite
  | lit (b : Bool)
  | under
  | is
  | name (n : Name)
  | unknown
deriving DecidableEq, Repr

def Op1.text : Op1 → String
  | .not => "not" | .len => "str.len"

def Op2.text : Op2 → String
  | .and => "and" | .or => "or" | .eq => "=" | .lt => "<" | .le => "<=" | .add => "+" | .sub => "-" | .mul => "*"
  | .div => "div" | .mod => "mod" | .cat => "str.++" | .slt => "str.<"

def symbols : List (String × Sym) :=
  ([.not, .len] : List Op1).map (fun o => (o.text, .op1 o)) ++
    ([.and, .or, .eq, .lt, .le, .add, .sub, .mul, .div, .mod, .cat, .slt] : List Op2).map (fun o => (o.text, .op2 o)) ++
    [("ite", .ite), ("true", .lit true), ("false", .lit false), ("_", .under), ("is", .is)]

-- A symbol the table does not list is unknown.
set_option linter.tazuna.silentDefault false in
def classify (s : String) : Sym :=
  match Name.read s.toList with
  | some n => .name n
  | none => (symbols.lookup s).getD .unknown

def Op1.mk : Op1 → STerm → STerm
  | .not => .not | .len => .len

def Op2.mk : Op2 → STerm → STerm → STerm
  | .and => .and | .or => .or | .eq => .eq | .lt => .lt | .le => .le | .add => .add | .sub => .sub | .mul => .mul
  | .div => .div | .mod => .mod | .cat => .cat | .slt => .slt

mutual
def STerm.toSExp : STerm → SExp
  | .var n => .sym (Name.var n).text
  | .int n => if 0 ≤ n then .num n.toNat else .list [.sym Op2.sub.text, .num n.natAbs]
  | .str s => .str s.1
  | .bool b => .sym (if b then "true" else "false")
  | .not a => .list [.sym Op1.not.text, a.toSExp]
  | .len a => .list [.sym Op1.len.text, a.toSExp]
  | .and a b => .list [.sym Op2.and.text, a.toSExp, b.toSExp]
  | .or a b => .list [.sym Op2.or.text, a.toSExp, b.toSExp]
  | .eq a b => .list [.sym Op2.eq.text, a.toSExp, b.toSExp]
  | .lt a b => .list [.sym Op2.lt.text, a.toSExp, b.toSExp]
  | .le a b => .list [.sym Op2.le.text, a.toSExp, b.toSExp]
  | .add a b => .list [.sym Op2.add.text, a.toSExp, b.toSExp]
  | .sub a b => .list [.sym Op2.sub.text, a.toSExp, b.toSExp]
  | .mul a b => .list [.sym Op2.mul.text, a.toSExp, b.toSExp]
  | .div a b => .list [.sym Op2.div.text, a.toSExp, b.toSExp]
  | .mod a b => .list [.sym Op2.mod.text, a.toSExp, b.toSExp]
  | .cat a b => .list [.sym Op2.cat.text, a.toSExp, b.toSExp]
  | .slt a b => .list [.sym Op2.slt.text, a.toSExp, b.toSExp]
  | .ite c a b => .list [.sym "ite", c.toSExp, a.toSExp, b.toSExp]
  | .ctor d k [] => .sym (Name.ctor d k).text
  | .ctor d k (a :: as) => .list (.sym (Name.ctor d k).text :: STerm.toSExps (a :: as))
  | .app f [] => .sym (Name.fn f).text
  | .app f (a :: as) => .list (.sym (Name.fn f).text :: STerm.toSExps (a :: as))
  | .is d k a => .list [.list [.sym "_", .sym "is", .sym (Name.ctor d k).text], a.toSExp]
  | .sel d k j a => .list [.sym (Name.sel d k j).text, a.toSExp]
  | .ref i => .sym (Name.def_ i).text
  | .param i => .sym (Name.param i).text
  | .call k [] => .sym (Name.fun_ k).text
  | .call k (a :: as) => .list (.sym (Name.fun_ k).text :: STerm.toSExps (a :: as))
  | .lref i => .sym (Name.local_ i).text
def STerm.toSExps : List STerm → List SExp
  | [] => []
  | t :: ts => t.toSExp :: STerm.toSExps ts
end

mutual
def STerm.ofSExp : SExp → Option STerm
  | .num n => some (.int n)
  | .str s => (Str.of? s).map .str
  | .sym s => match classify s with
    | .lit b => some (.bool b)
    | .name (.var n) => some (.var n)
    | .name (.def_ i) => some (.ref i)
    | .name (.ctor d k) => some (.ctor d k [])
    | .name (.fn f) => some (.app f [])
    | .name (.param i) => some (.param i)
    | .name (.fun_ k) => some (.call k [])
    | .name (.local_ i) => some (.lref i)
    | _ => none
  | .list [.sym f, a] => match classify f with
    | .op1 o => (STerm.ofSExp a).map o.mk
    | .op2 .sub => match a with
      | .num n => some (.int (-(n : Int)))
      | _ => none
    | .name (.sel d k j) => (STerm.ofSExp a).map (.sel d k j)
    | .name (.ctor d k) => (STerm.ofSExp a).map fun t => .ctor d k [t]
    | .name (.fn f) => (STerm.ofSExp a).map fun t => .app f [t]
    | .name (.fun_ k) => (STerm.ofSExp a).map fun t => .call k [t]
    | _ => none
  | .list [.list [.sym u, .sym i, .sym c], a] =>
    match classify u, classify i, classify c with
    | .under, .is, .name (.ctor d k) => (STerm.ofSExp a).map (.is d k)
    | _, _, _ => none
  | .list [.sym f, a, b] => match classify f with
    | .op2 o => do pure (o.mk (← STerm.ofSExp a) (← STerm.ofSExp b))
    | .name (.ctor d k) => do pure (.ctor d k [← STerm.ofSExp a, ← STerm.ofSExp b])
    | .name (.fn f) => do pure (.app f [← STerm.ofSExp a, ← STerm.ofSExp b])
    | .name (.fun_ k) => do pure (.call k [← STerm.ofSExp a, ← STerm.ofSExp b])
    | _ => none
  | .list [.sym f, c, a, b] => match classify f with
    | .ite => do pure (.ite (← STerm.ofSExp c) (← STerm.ofSExp a) (← STerm.ofSExp b))
    | .name (.ctor d k) => do pure (.ctor d k [← STerm.ofSExp c, ← STerm.ofSExp a, ← STerm.ofSExp b])
    | .name (.fn f) => do pure (.app f [← STerm.ofSExp c, ← STerm.ofSExp a, ← STerm.ofSExp b])
    | .name (.fun_ k) => do pure (.call k [← STerm.ofSExp c, ← STerm.ofSExp a, ← STerm.ofSExp b])
    | _ => none
  | .list (.sym f :: args) => match classify f with
    | .name (.ctor d k) => (STerm.ofSExps args).map (.ctor d k)
    | .name (.fn f) => (STerm.ofSExps args).map (.app f)
    | .name (.fun_ k) => (STerm.ofSExps args).map (.call k)
    | _ => none
  | .list _ => none
def STerm.ofSExps : List SExp → Option (List STerm)
  | [] => some []
  | x :: xs => do pure ((← STerm.ofSExp x) :: (← STerm.ofSExps xs))
end

theorem readDigits_dec (acc : Nat) (ds : List Nat) (r : List Char) (h : ∀ d ∈ ds, d < 10)
    (hr : ∀ c ∈ r.head?, isDigit c = false) :
    readDigits acc (ds.map digitChar ++ r) = (ds.foldl (fun a d => a * 10 + d) acc, r) := by
  induction ds generalizing acc with
  | nil =>
    cases r with
    | nil => rfl
    | cons c cs => simp only [List.map_nil, List.nil_append, readDigits, hr c (by simp)]; rfl
  | cons d ds ih =>
    have hd := digitChar_facts ⟨d, h d (by simp)⟩
    simp only [List.map_cons, List.cons_append, readDigits, hd.1, hd.2, ite_true, List.foldl_cons]
    exact ih _ (fun x hx => h x (by simp [hx]))

theorem readNat_dec (n : Nat) (r : List Char) (hr : ∀ c ∈ r.head?, isDigit c = false) :
    readNat (decChars n ++ r) = some (n, r) := by
  have hlt := Tazuna.Ir.Literal.decimalDigits_lt n
  have hfold := Tazuna.Ir.Literal.foldl_decimalDigits n
  unfold decChars
  cases hds : decimalDigits n with
  | nil => rw [Tazuna.Ir.Literal.decimalDigits] at hds; split at hds <;> simp at hds
  | cons d ds =>
    rw [hds] at hlt hfold
    have hd := digitChar_facts ⟨d, hlt d (by simp)⟩
    simp only [List.map_cons, List.cons_append, readNat, hd.1, hd.2, ite_true]
    rw [readDigits_dec d ds r (fun x hx => hlt x (by simp [hx])) hr]
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add] at hfold
    rw [hfold]

theorem underscore_not_digit : isDigit '_' = false := by decide

theorem Name.read_chars (nm : Name) : Name.read nm.chars = some nm := by
  cases nm with
  | var n => simp only [Name.chars, Name.read]; rw [show decChars n = decChars n ++ [] from by simp,
      readNat_dec n [] (by simp)]
  | def_ i => simp only [Name.chars, Name.read]; rw [show decChars i = decChars i ++ [] from by simp,
      readNat_dec i [] (by simp)]
  | fn f => simp only [Name.chars, Name.read]; rw [show decChars f = decChars f ++ [] from by simp,
      readNat_dec f [] (by simp)]
  | param i => simp only [Name.chars, Name.read]; rw [show decChars i = decChars i ++ [] from by simp,
      readNat_dec i [] (by simp)]
  | fun_ k => simp only [Name.chars, Name.read]; rw [show decChars k = decChars k ++ [] from by simp,
      readNat_dec k [] (by simp)]
  | local_ i => simp only [Name.chars, Name.read]; rw [show decChars i = decChars i ++ [] from by simp,
      readNat_dec i [] (by simp)]
  | ctor d k =>
    simp only [Name.chars, List.cons_append, Name.read]
    rw [readNat_dec d _ (by simp [underscore_not_digit])]
    simp only
    rw [show decChars k = decChars k ++ [] from by simp, readNat_dec k [] (by simp)]
  | sel d k j =>
    simp only [Name.chars, List.cons_append, List.append_assoc, Name.read]
    rw [readNat_dec d _ (by simp [underscore_not_digit])]
    simp only
    rw [readNat_dec k _ (by simp [underscore_not_digit])]
    simp only
    rw [show decChars j = decChars j ++ [] from by simp, readNat_dec j [] (by simp)]

theorem classify_name (nm : Name) : classify nm.text = .name nm := by
  simp [classify, Name.text, String.toList_ofList, Name.read_chars]

theorem classify_op1 (o : Op1) : classify o.text = .op1 o := by cases o <;> decide

theorem classify_op2 (o : Op2) : classify o.text = .op2 o := by cases o <;> decide

theorem classify_fixed : classify "ite" = .ite ∧ classify "true" = .lit true ∧ classify "false" = .lit false ∧
    classify "_" = .under ∧ classify "is" = .is := by
  decide

mutual
theorem STerm.ofSExp_toSExp : (t : STerm) → STerm.ofSExp t.toSExp = some t
  | .var n => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .ref i => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .param i => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .lref i => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .call f [] => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .call f [a] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a]
  | .call f [a, b] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b]
  | .call f [a, b, c] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b,
      STerm.ofSExp_toSExp c]
  | .call f (a :: b :: c :: e :: rest) => by
    have := STerm.ofSExps_toSExps (a :: b :: c :: e :: rest)
    simp only [STerm.toSExp, STerm.toSExps] at this ⊢
    simp [STerm.ofSExp, classify_name, this]
  | .int n => by
    by_cases h : 0 ≤ n
    · simp [STerm.toSExp, STerm.ofSExp, h]; omega
    · simp [STerm.toSExp, STerm.ofSExp, h, classify_op2]; omega
  | .str s => by simp [STerm.toSExp, STerm.ofSExp, Str.of?_val]
  | .bool b => by cases b <;> simp [STerm.toSExp, STerm.ofSExp, classify_fixed]
  | .not a => by
    simp [STerm.toSExp, STerm.ofSExp, classify_op1, STerm.ofSExp_toSExp a, Op1.mk]
  | .len a => by
    simp [STerm.toSExp, STerm.ofSExp, classify_op1, STerm.ofSExp_toSExp a, Op1.mk]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b
  | .div a b | .mod a b | .cat a b | .slt a b => by
    simp [STerm.toSExp, STerm.ofSExp, classify_op2, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b, Op2.mk]
  | .ite c a b => by
    simp [STerm.toSExp, STerm.ofSExp, classify_fixed, STerm.ofSExp_toSExp c, STerm.ofSExp_toSExp a,
      STerm.ofSExp_toSExp b]
  | .ctor d k [] => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .ctor d k [a] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a]
  | .ctor d k [a, b] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b]
  | .ctor d k [a, b, c] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b,
      STerm.ofSExp_toSExp c]
  | .ctor d k (a :: b :: c :: e :: rest) => by
    have := STerm.ofSExps_toSExps (a :: b :: c :: e :: rest)
    simp only [STerm.toSExp, STerm.toSExps] at this ⊢
    simp [STerm.ofSExp, classify_name, this]
  | .app f [] => by simp [STerm.toSExp, STerm.ofSExp, classify_name]
  | .app f [a] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a]
  | .app f [a, b] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b]
  | .app f [a, b, c] => by
    simp [STerm.toSExp, STerm.toSExps, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a, STerm.ofSExp_toSExp b,
      STerm.ofSExp_toSExp c]
  | .app f (a :: b :: c :: e :: rest) => by
    have := STerm.ofSExps_toSExps (a :: b :: c :: e :: rest)
    simp only [STerm.toSExp, STerm.toSExps] at this ⊢
    simp [STerm.ofSExp, classify_name, this]
  | .is d k a => by
    simp [STerm.toSExp, STerm.ofSExp, classify_fixed, classify_name, STerm.ofSExp_toSExp a]
  | .sel d k j a => by
    simp [STerm.toSExp, STerm.ofSExp, classify_name, STerm.ofSExp_toSExp a]
theorem STerm.ofSExps_toSExps : (ts : List STerm) → STerm.ofSExps (STerm.toSExps ts) = some ts
  | [] => rfl
  | t :: ts => by
    simp [STerm.toSExps, STerm.ofSExps, STerm.ofSExp_toSExp t, STerm.ofSExps_toSExps ts]
end

def simpleSym (s : String) : Bool :=
  match s.toList with
  | c :: cs => !isDigit c && isSymChar c && cs.all isSymChar
  | [] => false

theorem simpleSym_wf (s : String) (h : simpleSym s = true) : (Token.sym s).wf := by
  unfold simpleSym at h
  split at h
  · rename_i c cs hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    exact ⟨c, cs, hs, h.1.1, h.1.2, h.2⟩
  · simp at h

mutual
def SExp.ok : SExp → Bool
  | .sym s => simpleSym s
  | .num _ => true
  | .str s => inDomain s
  | .list xs => SExp.oks xs
def SExp.oks : List SExp → Bool
  | [] => true
  | x :: xs => x.ok && SExp.oks xs
end

mutual
theorem SExp.ok_wf : (e : SExp) → e.ok = true → ∀ t ∈ e.tokens, t.wf
  | .sym s, h, t, ht => by simp [SExp.tokens] at ht; subst ht; exact simpleSym_wf s h
  | .num _, _, t, ht => by simp [SExp.tokens] at ht; subst ht; trivial
  | .str s, h, t, ht => by
    simp [SExp.tokens] at ht; subst ht
    simpa [SExp.ok, inDomain, Token.wf] using h
  | .list xs, h, t, ht => by
    simp only [SExp.tokens, List.mem_cons, List.mem_append] at ht
    rcases ht with (rfl | ht) | ht
    · trivial
    · exact SExp.oks_wf xs h t ht
    · simp at ht; subst ht; trivial
theorem SExp.oks_wf : (xs : List SExp) → SExp.oks xs = true → ∀ t ∈ SExp.tokensList xs, t.wf
  | [], _, t, ht => by simp [SExp.tokensList] at ht
  | x :: xs, h, t, ht => by
    simp only [SExp.oks, Bool.and_eq_true] at h
    simp only [SExp.tokensList, List.mem_append] at ht
    rcases ht with ht | ht
    · exact SExp.ok_wf x h.1 t ht
    · exact SExp.oks_wf xs h.2 t ht
end

theorem decChars_digits (n : Nat) : ∀ c ∈ decChars n, isDigit c = true ∧ isSymChar c = true := by
  intro c hc
  simp only [decChars, List.mem_map] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  have key : ∀ e : Fin 10, isDigit (digitChar e) = true ∧ isSymChar (digitChar e) = true := by decide
  exact key ⟨d, Tazuna.Ir.Literal.decimalDigits_lt n d hd⟩

theorem simpleSym_name (nm : Name) : simpleSym nm.text = true := by
  have hu : isSymChar '_' = true := by decide
  have hd : ∀ n, ∀ x ∈ decChars n, isSymChar x = true := fun n x hx => (decChars_digits n x hx).2
  cases nm <;>
    simp [simpleSym, Name.text, Name.chars, String.toList_ofList, List.all_eq_true, hu,
      show isDigit 'v' = false from by decide, show isSymChar 'v' = true from by decide,
      show isDigit 'D' = false from by decide, show isSymChar 'D' = true from by decide,
      show isDigit 's' = false from by decide, show isSymChar 's' = true from by decide,
      show isDigit 'u' = false from by decide, show isSymChar 'u' = true from by decide,
      show isDigit 'p' = false from by decide, show isSymChar 'p' = true from by decide,
      show isDigit 'f' = false from by decide, show isSymChar 'f' = true from by decide,
      show isDigit 'l' = false from by decide, show isSymChar 'l' = true from by decide] <;>
    first | exact ⟨hd _, hd _, hd _⟩ | exact ⟨hd _, hd _⟩ | exact hd _

theorem simpleSym_op1 (o : Op1) : simpleSym o.text := by cases o <;> decide

theorem simpleSym_op2 (o : Op2) : simpleSym o.text := by cases o <;> decide

theorem simpleSym_fixed : simpleSym "ite" ∧ simpleSym "true" ∧ simpleSym "false" ∧ simpleSym "_" ∧ simpleSym "is" := by
  decide

mutual
theorem STerm.toSExp_ok : (t : STerm) → t.toSExp.ok = true
  | .var n => by simp [STerm.toSExp, SExp.ok, simpleSym_name]
  | .ref i | .param i | .lref i => by simp [STerm.toSExp, SExp.ok, simpleSym_name]
  | .call f [] => by simp [STerm.toSExp, SExp.ok, simpleSym_name]
  | .call f (a :: as) => by
    have := STerm.toSExps_oks (a :: as)
    simp only [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_name, Bool.true_and]
    exact this
  | .int n => by
    by_cases h : 0 ≤ n <;> simp [STerm.toSExp, SExp.ok, SExp.oks, h, simpleSym_op2]
  | .str s => by simpa [STerm.toSExp, SExp.ok] using s.2
  | .bool b => by cases b <;> simp [STerm.toSExp, SExp.ok, simpleSym_fixed]
  | .not a | .len a => by
    simp [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_op1, STerm.toSExp_ok a]
  | .is d k a => by
    simp [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_fixed, simpleSym_name, STerm.toSExp_ok a]
  | .sel d k j a => by
    simp [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_name, STerm.toSExp_ok a]
  | .and a b | .or a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b | .mul a b
  | .div a b | .mod a b | .cat a b | .slt a b => by
    simp [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_op2, STerm.toSExp_ok a, STerm.toSExp_ok b]
  | .ite c a b => by
    simp [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_fixed, STerm.toSExp_ok c, STerm.toSExp_ok a,
      STerm.toSExp_ok b]
  | .ctor d k [] => by simp [STerm.toSExp, SExp.ok, simpleSym_name]
  | .ctor d k (a :: as) => by
    have := STerm.toSExps_oks (a :: as)
    simp only [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_name, Bool.true_and]
    exact this
  | .app f [] => by simp [STerm.toSExp, SExp.ok, simpleSym_name]
  | .app f (a :: as) => by
    have := STerm.toSExps_oks (a :: as)
    simp only [STerm.toSExp, SExp.ok, SExp.oks, simpleSym_name, Bool.true_and]
    exact this
theorem STerm.toSExps_oks : (ts : List STerm) → SExp.oks (STerm.toSExps ts) = true
  | [] => rfl
  | t :: ts => by
    simp [STerm.toSExps, SExp.oks, STerm.toSExp_ok t, STerm.toSExps_oks ts]
end

def STerm.print (t : STerm) : String := t.toSExp.print

def STerm.parse (text : String) : Option STerm := (SExp.parse text).bind STerm.ofSExp

theorem STerm.parse_print (t : STerm) : STerm.parse t.print = some t := by
  simp [STerm.parse, STerm.print, SExp.parse_print _ (SExp.ok_wf _ (STerm.toSExp_ok t)), STerm.ofSExp_toSExp t]

mutual
def Val.toTerm : Val → STerm
  | .int n => .int n
  | .bool b => .bool b
  | .str s => .str s
  | .ctor d k args => .ctor d k (Val.toTerms args)
def Val.toTerms : List Val → List STerm
  | [] => []
  | v :: vs => v.toTerm :: Val.toTerms vs
end

mutual
def STerm.toVal : STerm → Option Val
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .str s => some (.str s)
  | .ctor d k args => (STerm.toVals args).map (.ctor d k)
  | _ => none
def STerm.toVals : List STerm → Option (List Val)
  | [] => some []
  | t :: ts => do pure ((← t.toVal) :: (← STerm.toVals ts))
end

def Val.ofSExp (e : SExp) : Option Val := (STerm.ofSExp e).bind STerm.toVal

end Tazuna.Smt
