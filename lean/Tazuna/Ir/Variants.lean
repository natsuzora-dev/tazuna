import Tazuna.Ir.Surface

/-! Field access and record update on a value whose variant the code shows, rewritten before inference to locals that
hold its fields. Gleam's typer lets `x.label` read a field that not every variant of `x`'s type has, and `V(..x, f: e)`
update a type of several variants, where it knows `x`'s variant. This pass knows it where Gleam's typer does by the
code in sight: `x` is bound by `as` to a constructor pattern, is the subject of a `case` whose clause matches it with a
constructor pattern, or is bound by `let` to a constructor call or to such a local. The engine's types carry no variant,
so the pass binds each field the code reads to a hidden local where the variant is in sight, in the pattern or by a
`let` of the constructor's argument, and reads that local instead. An update becomes the constructor call that reads
each field it keeps from those locals. A hidden local is named `x.label`, or `x.k` for the `k`-th field without a
label, which no Gleam name is. Where the pass does not see the variant, inference refuses the access as
`Restricted.variantField` and the update as `Restricted.multiVariantUpdate`. Code that reads no such field is left as
it is. -/

namespace Tazuna.Ir.Surface

/-- A local whose variant the code shows: its type and variant, and the hidden local of each field. -/
structure Known where
  type : String
  variant : String
  fields : List String

abbrev Env := List (String × Known)

/-- The hidden locals the rewritten code reads, so a binding nothing reads is not added. -/
abbrev UsedM := StateM (List String)

def hiddenNames (x : String) (labels : List (Option String)) : List String :=
  labels.zipIdx.map fun
    | (some l, _) => s!"{x}.{l}"
    | (none, k) => s!"{x}.{k}"

mutual
/-- Each name a pattern binds. -/
def Pat.binds : Pat → List String
  | .mk _ node => match node with
    | .var n => [n]
    | .tuple ps => Pat.bindsList ps
    | .ctor _ _ args _ => PatArg.bindsList args
    | .as p n => n :: p.binds
    | .discard _ | .int _ | .str _ => []
def Pat.bindsList : List Pat → List String
  | [] => []
  | p :: ps => p.binds ++ Pat.bindsList ps
def PatArg.bindsList : List PatArg → List String
  | [] => []
  | .pattern _ p :: as => p.binds ++ PatArg.bindsList as
  | .shorthand _ l :: as => l :: PatArg.bindsList as
end

/-- The locals still known where `names` are bound anew: a known local of one of the names, or whose fields' hidden
locals one of them shadows, is no longer known. -/
def Env.without (env : Env) (names : List String) : Env :=
  env.filter fun (n, k) => !names.contains n && !k.fields.any names.contains

mutual
/-- Whether the expression reads a local whose name starts with `p`. -/
def Expr.reads (p : String) : Expr → Bool
  | .mk _ node => match node with
    | .var n => n.startsWith p
    | .int _ | .str _ | .ref _ => false
    | .ctor _ _ as => Arg.readsList p as
    | .call f as => f.reads p || Arg.readsList p as
    | .field r _ | .index r _ | .un _ r | .lam _ _ r => r.reads p
    | .update _ _ r fs => r.reads p || Arg.readsList p fs
    | .capture _ f bs as => f.reads p || Arg.readsList p bs || Arg.readsList p as
    | .pipe l r | .bin _ l r => l.reads p || r.reads p
    | .block ss => Stmt.readsList p ss
    | .case es cs => Expr.readsList p es || Clause.readsList p cs
    | .list es | .tuple es => Expr.readsList p es
def Expr.readsList (p : String) : List Expr → Bool
  | [] => false
  | e :: es => e.reads p || Expr.readsList p es
def Arg.readsList (p : String) : List Arg → Bool
  | [] => false
  | .value _ e :: as => e.reads p || Arg.readsList p as
  | .shorthand _ l :: as => l.startsWith p || Arg.readsList p as
def Stmt.readsList (p : String) : List Stmt → Bool
  | [] => false
  | .let_ _ _ _ e :: ss | .use _ _ e :: ss | .expr e :: ss => e.reads p || Stmt.readsList p ss
def Clause.readsList (p : String) : List Clause → Bool
  | [] => false
  | .mk _ none b :: cs => b.reads p || Clause.readsList p cs
  | .mk _ (some g) b :: cs => g.reads p || b.reads p || Clause.readsList p cs
end

section
variable (types : List TypeDef)

/-- The labels of the variant's fields, where its type has several variants. -/
def severalLabels (type variant : String) : Option (List (Option String)) := do
  let d ← types.find? (·.name == type)
  if d.variants.length < 2 then none
  let (_, fs) ← d.variants.find? (·.1 == variant)
  pure (fs.map (·.1))

/-- Whether every variant of the type has the label at one place with one type: inference reads such a field of any
value of the type. -/
def sharedLabel (type label : String) : Bool :=
  match types.find? (·.name == type) with
  | some { variants := (_, fs) :: rest, .. } =>
    match fs.findIdx? (·.1 == some label), fs.find? (·.1 == some label) with
    | some k, some (_, t) => rest.all fun (_, gs) => match gs[k]? with
      | some (some l, u) => l == label && decide (u.toWire = t.toWire)
      | _ => false
    | _, _ => false
  | _ => false

/-- The local named `name` as the constructor pattern or call of `variant` shows it. -/
def known (name type variant : String) : Option Known :=
  (severalLabels types type variant).map fun ls => ⟨type, variant, hiddenNames name ls⟩

mutual
/-- The locals whose variant the pattern shows: each constructor pattern's under `as`, and at the top the `case`'s
subject `subject`. -/
def Pat.knowns (subject : Option String) : Pat → List (String × Known)
  | .mk _ node => match node with
    | .as (.mk _ (.ctor t v args _)) n =>
      (match known types n t v with
        | some k => (n, k) :: (subject.map (·, k)).toList
        | none => []) ++ PatArg.knownsList args
    | .ctor t v args _ => (subject.bind fun s => (known types s t v).map (s, ·)).toList ++ PatArg.knownsList args
    | .as p _ => p.knowns none
    | .tuple ps => Pat.knownsList ps
    | .var _ | .discard _ | .int _ | .str _ => []
def Pat.knownsList : List Pat → List (String × Known)
  | [] => []
  | p :: ps => p.knowns none ++ Pat.knownsList ps
def PatArg.knownsList : List PatArg → List (String × Known)
  | [] => []
  | .pattern _ p :: as => p.knowns none ++ PatArg.knownsList as
  | .shorthand .. :: as => PatArg.knownsList as
end

/-- The constructor pattern of `name` with every field the code reads bound to its hidden local: an argument
pattern under `as`, a labelled field the pattern leaves to `..` by its label, and an unlabelled one by position, after
the positional patterns written (at columns after the last, as the converter reads no position there). -/
def bindCtor (used : List String) (pos : At) (name t v : String) (args : List PatArg) (spread : Bool) : PatNode :=
  match severalLabels types t v with
  | some ls =>
    let hidden := hiddenNames name ls
    if !hidden.any used.contains then .ctor t v args spread else
    let bound (h : String) (p : Pat) : Pat := if used.contains h then .mk p.pos (.as p h) else p
    let positional := args.filterMap fun | .pattern none p => some p | _ => none
    let at_ (k : Nat) : Option String := hidden[k]?
    let written := positional.zipIdx.map fun (p, k) => match at_ k with
      | some h => PatArg.pattern none (bound h p)
      | none => .pattern none p
    let last := match positional.getLast? with
      | some p => p.pos
      | none => pos
    let unlabelled := (ls.zip hidden).zipIdx.filter fun ((l, _), k) => l.isNone && positional.length ≤ k
    let upTo := (unlabelled.filter fun ((_, h), _) => used.contains h).map (·.2) |>.max?
    let added := match upTo with
      | some m => (List.range' positional.length (m + 1 - positional.length)).map fun k =>
        let at' : At := ⟨last.line, last.col + (k + 1 - positional.length)⟩
        PatArg.pattern none <| match at_ k with
          | some h => if used.contains h then .mk at' (.var h) else .mk at' (.discard "_")
          | none => .mk at' (.discard "_")
      | none => []
    let labelled := args.filterMap fun
      | .pattern (some l) p => some (match (ls.zip hidden).find? (·.1 == some l) with
        | some (_, h) => PatArg.pattern (some l) (bound h p)
        | none => .pattern (some l) p)
      | .shorthand spos l => some (match (ls.zip hidden).find? (·.1 == some l) with
        | some (_, h) => if used.contains h then .pattern (some l) (.mk spos (.as (.mk spos (.var l)) h))
          else .shorthand spos l
        | none => .shorthand spos l)
      | .pattern none _ => none
    let given := args.filterMap (·.label)
    let missing := (ls.zip hidden).filterMap fun
      | (some l, h) => if used.contains h && !given.contains l then some (PatArg.pattern (some l) (.mk pos (.var h)))
        else none
      | (none, _) => none
    .ctor t v (written ++ added ++ labelled ++ missing) spread
  | none => .ctor t v args spread

mutual
/-- The pattern with each hidden local of `Pat.knowns` that the code reads bound. -/
def Pat.bindUsed (used : List String) (subject : Option String) : Pat → Pat
  | .mk pos node => .mk pos <| match node with
    | .as (.mk cpos (.ctor t v args sp)) n =>
      .as (.mk cpos (bindCtor types used cpos n t v (PatArg.bindUsedList used args) sp)) n
    | .ctor t v args sp =>
      let args := PatArg.bindUsedList used args
      match subject with
      | some s => bindCtor types used pos s t v args sp
      | none => .ctor t v args sp
    | .as p n => .as (p.bindUsed used none) n
    | .tuple ps => .tuple (Pat.bindUsedList used ps)
    | n => n
def Pat.bindUsedList (used : List String) : List Pat → List Pat
  | [] => []
  | p :: ps => p.bindUsed used none :: Pat.bindUsedList used ps
def PatArg.bindUsedList (used : List String) : List PatArg → List PatArg
  | [] => []
  | .pattern l p :: as => .pattern l (p.bindUsed used none) :: PatArg.bindUsedList used as
  | a@(.shorthand ..) :: as => a :: PatArg.bindUsedList used as
end

/-- The argument of the `k`-th field among a constructor call's arguments. -/
def argAt (labels : List (Option String)) (args : List Arg) (k : Nat) : Option Expr :=
  match (args.filterMap fun | .value none e => some e | _ => none)[k]? with
  | some e => some e
  | none => labels[k]?.bind fun l => l.bind fun l => args.findSome? fun
    | .value (some l') e => if l' == l then some e else none
    | .shorthand pos l' => if l' == l then some (.mk pos (.var l)) else none
    | _ => none

/-- A constructor call's arguments with each value read from the hidden local of its field, at the same place. -/
def readHidden (labels : List (Option String)) (hidden : List String) (args : List Arg) : List Arg :=
  let fieldOf (l : String) := ((labels.zip hidden).find? (·.1 == some l)).map (·.2)
  let step : List Arg × Nat → Arg → List Arg × Nat := fun (acc, k) a => match a with
    | .value none e => (acc ++ [match hidden[k]? with
      | some h => .value none (.mk e.pos (.var h))
      | none => a], k + 1)
    | .value (some l) e => (acc ++ [match fieldOf l with
      | some h => .value (some l) (.mk e.pos (.var h))
      | none => a], k)
    | .shorthand pos l => (acc ++ [match fieldOf l with
      | some h => .value (some l) (.mk pos (.var h))
      | none => a], k)
  (args.foldl step ([], 0)).1

/-- The value an update sets the label to. -/
def setAt (fields : List Arg) (label : String) : Option Expr :=
  fields.findSome? fun
    | .value (some l) e => if l == label then some e else none
    | .shorthand pos l => if l == label then some (.mk pos (.var l)) else none
    | _ => none

/-- The first of `x`, `x'`, `x''`, ... whose hidden locals no argument reads, so binding them one after another
captures nothing an argument reads. -/
def freshPrefix (x : String) (args : List Expr) : Option String :=
  (List.range (args.length + 1)).findSome? fun k =>
    let p := x ++ String.ofList (List.replicate k '\'')
    if Expr.readsList (p ++ ".") args then none else some p

/-- The subjects that are locals, each named once: a local a second subject names again refines only once. -/
def subjectNames (subjects : List Expr) : List (Option String) :=
  subjects.zipIdx.map fun (e, k) => match e with
    | .mk _ (.var s) => if (subjects.take k).any (fun | .mk _ (.var s') => s' == s | _ => false) then none else some s
    | _ => none

mutual
def Expr.variants (env : Env) : Expr → UsedM Expr
  | .mk pos node => match node with
    | .field (.mk rpos (.var x)) l => do
      match env.lookup x with
      | some k =>
        if sharedLabel types k.type l then pure (.mk pos (.field (.mk rpos (.var x)) l)) else
        match (severalLabels types k.type k.variant).bind (·.findIdx? (· == some l)), k.fields with
        | some i, fs => match fs[i]? with
          | some h => do modify (h :: ·); pure (.mk pos (.var h))
          | none => pure (.mk pos (.field (.mk rpos (.var x)) l))
        | none, _ => pure (.mk pos (.field (.mk rpos (.var x)) l))
      | none => pure (.mk pos (.field (.mk rpos (.var x)) l))
    | .field r l => return .mk pos (.field (← r.variants env) l)
    | .update t v r fs => do
      let fs ← Arg.variantsList env fs
      match r, (match r with | .mk _ (.var x) => env.lookup x | _ => none), severalLabels types t v with
      | .mk _ (.var _), some k, some ls =>
        if k.type == t && k.variant == v then do
          let fields := (ls.zip k.fields).zipIdx
          let unlabelled ← fields.filterMapM fun ((l, h), i) => match l with
            | none => do modify (h :: ·); pure (some (Arg.value none (.mk ⟨pos.line, pos.col + i⟩ (.var h))))
            | some _ => pure none
          let labelled ← fields.filterMapM fun ((l, h), _) => match l with
            | some l => match setAt fs l with
              | some e => pure (some (Arg.value (some l) e))
              | none => do modify (h :: ·); pure (some (Arg.value (some l) (.mk pos (.var h))))
            | none => pure none
          pure (.mk pos (.ctor t v (unlabelled ++ labelled)))
        else pure (.mk pos (.update t v r fs))
      | _, _, _ => return .mk pos (.update t v (← r.variants env) fs)
    | .lam ps ret b => return .mk pos (.lam ps ret (← b.variants (env.without (ps.map fun | .mk n _ => n))))
    | .ctor t v as => return .mk pos (.ctor t v (← Arg.variantsList env as))
    | .index e k => return .mk pos (.index (← e.variants env) k)
    | .call f as => return .mk pos (.call (← f.variants env) (← Arg.variantsList env as))
    | .capture l f bs as =>
      return .mk pos (.capture l (← f.variants env) (← Arg.variantsList env bs) (← Arg.variantsList env as))
    | .pipe l r => return .mk pos (.pipe (← l.variants env) (← r.variants env))
    | .block ss => return .mk pos (.block (← Stmt.variantsList env ss))
    | .case ss cs => do
      let ss ← Expr.variantsList env ss
      return .mk pos (.case ss (← Clause.variantsList env (subjectNames ss) cs))
    | .list es => return .mk pos (.list (← Expr.variantsList env es))
    | .tuple es => return .mk pos (.tuple (← Expr.variantsList env es))
    | .bin op l r => return .mk pos (.bin op (← l.variants env) (← r.variants env))
    | .un op e => return .mk pos (.un op (← e.variants env))
    | n@(.int _) | n@(.str _) | n@(.var _) | n@(.ref _) => pure (.mk pos n)
def Expr.variantsList (env : Env) : List Expr → UsedM (List Expr)
  | [] => pure []
  | e :: es => return (← e.variants env) :: (← Expr.variantsList env es)
def Arg.variantsList (env : Env) : List Arg → UsedM (List Arg)
  | [] => pure []
  | .value l v :: as => return .value l (← v.variants env) :: (← Arg.variantsList env as)
  | a@(.shorthand ..) :: as => return a :: (← Arg.variantsList env as)
def Stmt.variantsList (env : Env) : List Stmt → UsedM (List Stmt)
  | [] => pure []
  | .let_ pos p ann v :: ss => do
    let v ← v.variants env
    let plain : UsedM (List Stmt) := return .let_ pos p ann v :: (← Stmt.variantsList (env.without p.binds) ss)
    match p, v with
    | .mk ppos (.var x), .mk vpos (.ctor t vr as) =>
      match severalLabels types t vr with
      | some ls =>
        let args := ls.zipIdx.filterMap fun (_, k) => argAt ls as k
        match args.length == ls.length, freshPrefix x args with
        | true, some px =>
          let hidden := hiddenNames px ls
          let ss ← Stmt.variantsList ((x, ⟨t, vr, hidden⟩) :: env.without (x :: hidden)) ss
          if hidden.any (← getThe (List String)).contains then
            let lets := (hidden.zip args).map fun (h, a) => Stmt.let_ a.pos (.mk a.pos (.var h)) none a
            return lets ++ .let_ pos (.mk ppos (.var x)) ann
              (.mk vpos (.ctor t vr (readHidden ls hidden as))) :: ss
          else return .let_ pos p ann v :: ss
        | _, _ => plain
      | none => plain
    | .mk _ (.var x), .mk _ (.var y) =>
      match env.lookup y with
      | some k => return .let_ pos p ann v :: (← Stmt.variantsList ((x, k) :: env.without [x]) ss)
      | none => plain
    | _, _ => plain
  | .use pos ps c :: ss => do
    let c ← c.variants env
    return .use pos ps c :: (← Stmt.variantsList (env.without (ps.flatMap (·.1.binds))) ss)
  | .expr e :: ss => return .expr (← e.variants env) :: (← Stmt.variantsList env ss)
def Clause.variantsList (env : Env) (subjects : List (Option String)) : List Clause → UsedM (List Clause)
  | [] => pure []
  | .mk alts g b :: cs => do
    let clause ← match alts with
      | [pats] => do
        let bound := Pat.bindsList pats
        let refined := subjects.map fun s => s.filter (!bound.contains ·)
        let ks := (pats.zip refined).flatMap fun (p, s) => p.knowns types s
        let env' := ks ++ env.without (bound ++ ks.flatMap (·.2.fields))
        let g ← match g with
          | some g => some <$> g.variants env'
          | none => pure none
        let b ← b.variants env'
        let used ← getThe (List String)
        pure (Clause.mk [(pats.zip refined).map fun (p, s) => p.bindUsed types used s] g b)
      | _ => do
        let env' := env.without (alts.flatMap Pat.bindsList)
        let g ← match g with
          | some g => some <$> g.variants env'
          | none => pure none
        pure (Clause.mk alts g (← b.variants env'))
    return clause :: (← Clause.variantsList env subjects cs)
end

end

/-- The program with each field access and update on a value whose variant the code shows rewritten as this module
says. -/
def Program.variants (p : Program) : Program :=
  let types := p.modules.flatMap (·.types)
  let run (e : Expr) : Expr := (e.variants types []).run' []
  { modules := p.modules.map fun m => { m with
      functions := m.functions.map fun f => { f with body := run f.body }
      constants := m.constants.map fun c => { c with value := run c.value } } }

end Tazuna.Ir.Surface
