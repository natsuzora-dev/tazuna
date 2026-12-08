import Tazuna.Ir.Canonical
import Tazuna.Sha256

namespace Tazuna.Ir.Content

inductive Head where
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | ctor (name : String)
  | field (label : String) (k : Nat)
  | index (k : Nat)
  | update
  | call
  | lam
  | let_
  | case_
  | list
  | tuple
  | bin (op : String)
  | not
  | neg
  | prim (p : Prim) (args : List Ty)
  | keep
  | set
  | clause (pat : String)
  | guarded (pat : String)

/-- A global's content refers to an older global by an `R`; inlined content has `R := Empty`, as it refers to none. -/
inductive ContentTerm (R : Type) where
  | var (i : Nat)
  | node (head : Head) (kids : List (ContentTerm R))
  | bind (n : Nat) (body : ContentTerm R)
  | close (site : SiteName) (caps : String) (env : List (ContentTerm R)) (body : ContentTerm R)
  | gref (r : R)
deriving Inhabited

mutual
def _root_.Tazuna.Ir.Ty.unindexed : Ty → Ty
  | .adt _ args vs => .adt 0 (Ty.unindexeds args) (Ty.unindexedss vs)
  | .list t => .list t.unindexed
  | .bag t => .bag t.unindexed
  | .table k v => .table k.unindexed v.unindexed
  | .tuple ts => .tuple (Ty.unindexeds ts)
  | .fn ps r => .fn (Ty.unindexeds ps) r.unindexed
  | .dsl k args => .dsl k (Ty.unindexeds args)
  | .int => .int
  | .str => .str
  | .bool => .bool
  | .param k => .param k
  | .point u => .point u
  | .span => .span
  | .id => .id
def _root_.Tazuna.Ir.Ty.unindexeds : List Ty → List Ty
  | [] => []
  | t :: ts => t.unindexed :: Ty.unindexeds ts
def _root_.Tazuna.Ir.Ty.unindexedss : List (Alt Ty) → List (Alt Ty)
  | [] => []
  | ⟨n, fs⟩ :: vs => ⟨n, Ty.unindexedFields fs⟩ :: Ty.unindexedss vs
def _root_.Tazuna.Ir.Ty.unindexedFields : List (Field Ty) → List (Field Ty)
  | [] => []
  | ⟨l, t⟩ :: fs => ⟨l, t.unindexed⟩ :: Ty.unindexedFields fs
end

def tyText (t : Ty) : String := Canonical.ty t.unindexed ""

def declText (d : TypeDecl) : String :=
  Canonical.typeDecl { d with
    name := shortName d.name
    variants := d.variants.map fun var => { var with fields := var.fields.map fun f => { f with ty := f.ty.unindexed } } } ""

def Head.tag : Head → String
  | .int n => s!"int {n}"
  | .str s => s!"str {s.length}:{s}"
  | .bool b => s!"bool {b}"
  | .ctor name => s!"ctor {name}"
  | .field label k => s!"field {label} {k}"
  | .index k => s!"index {k}"
  | .update => "update"
  | .call => "call"
  | .lam => "lam"
  | .let_ => "let"
  | .case_ => "case"
  | .list => "list"
  | .tuple => "tuple"
  | .bin op => s!"bin {op}"
  | .not => "not"
  | .neg => "neg"
  | .prim p args => s!"prim {reprStr p}{String.join (args.map (" " ++ tyText ·))}"
  | .keep => "keep"
  | .set => "set"
  | .clause pat => s!"clause {pat}"
  | .guarded pat => s!"guarded {pat}"

def awaitsAnswer : Prim → Bool
  | .sendCommand | .sendQuery | .requestCommand | .requestQuery => true
  | _ => false

section
variable {G : List Ty} {L : Type} (key : L → SiteName)

mutual
def ofExpr {Γ : List Ty} {t : Ty} : ExprAt L G Γ t → ContentTerm (AnyVar G)
  | .int n => .node (.int n) []
  | .str s => .node (.str s.1) []
  | .bool b => .node (.bool b) []
  | .var v => .var v.idx
  | .global v => .gref ⟨_, v⟩
  | @ExprAt.ctor _ _ _ _ _ vs v es => .node (.ctor (vs.get v).name) (ofExprs es)
  | .field label k _ e => .node (.field label k) [ofExpr e]
  | .index e k => .node (.index k.val) [ofExpr e]
  | .update e p => .node .update (ofExpr e :: ofPatch p)
  | .call f args => .node .call (ofExpr f :: ofExprs args)
  | @ExprAt.lam _ _ _ ps _ body => .node .lam [.bind ps.length (ofExpr body)]
  | .let_ e body => .node .let_ [ofExpr e, .bind 1 (ofExpr body)]
  | .case e cs _ => .node .case_ (ofExpr e :: ofClauses cs)
  | .list items => .node .list (ofItems items)
  | .tuple es => .node .tuple (ofExprs es)
  | .bin op l r => .node (.bin (Canonical.binOp op "")) [ofExpr l, ofExpr r]
  | .not e => .node .not [ofExpr e]
  | .neg e => .node .neg [ofExpr e]
  | .prim p args _ => .node (.prim p args) []
  | @ExprAt.close _ _ _ Γ' _ site env _ _ _ body =>
    .close (key site) s!"close{String.join (Γ'.map (" " ++ tyText ·))}" (ofExprs env) (ofExpr body)
  | @ExprAt.closeEffect _ _ _ Γ' _ _ site env _ _ _ _ body =>
    .close (key site) s!"closeEffect{String.join (Γ'.map (" " ++ tyText ·))}" (ofExprs env) (ofExpr body)
def ofExprs {Γ ts : List Ty} : ExprsAt L G Γ ts → List (ContentTerm (AnyVar G))
  | .nil => []
  | .cons e es => ofExpr e :: ofExprs es
def ofItems {Γ : List Ty} {t : Ty} : ItemsAt L G Γ t → List (ContentTerm (AnyVar G))
  | .nil => []
  | .cons e es => ofExpr e :: ofItems es
def ofPatch {Γ ts : List Ty} : PatchAt L G Γ ts → List (ContentTerm (AnyVar G))
  | .nil => []
  | .keep rest => .node .keep [] :: ofPatch rest
  | .set e rest => .node .set [ofExpr e] :: ofPatch rest
def ofClauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt L G Γ t r sh ne → List (ContentTerm (AnyVar G))
  | .nil => []
  | @ClausesAt.cons _ _ _ _ _ _ _ Δ p body rest =>
    .node (.clause (Canonical.pat p "")) [.bind Δ.length (ofExpr body)] :: ofClauses rest
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δ p g body rest =>
    .node (.guarded (Canonical.pat p "")) [.bind Δ.length (ofExpr g), .bind Δ.length (ofExpr body)] ::
      ofClauses rest
end

end

def shift (d c : Nat) : ContentTerm Empty → ContentTerm Empty
  | .var i => .var (if i < c then i else i + d)
  | .node h kids => .node h (kids.map (shift d c))
  | .bind n body => .bind n (shift d (c + n) body)
  | .close s caps env body => .close s caps (env.map (shift d c)) body

def inst (args : Array (ContentTerm Empty)) (c : Nat) : ContentTerm Empty → ContentTerm Empty
  | .var i =>
    if i < c then .var i
    else if h : i - c < args.size then shift c 0 args[i - c]
    else .var (i - args.size)
  | .node h kids => .node h (kids.map (inst args c))
  | .bind n body => .bind n (inst args (c + n) body)
  | .close s caps env body => .close s caps (env.map (inst args c)) body

/-- How deeply the reductions of one body may nest, `reduce`'s fuel. -/
def depth : Nat := 10000

/-- The term with every call of a lambda on all its arguments reduced, so a site's digest and label read what the site
computes, not how helpers split it; none where they nest deeper than `fuel`. A spec has no recursion, so
every term reduces, but higher-order helpers can make the reductions nest without bound in the spec's size. A term
reduced only part of the way would give the site another digest, which orders sites and tells apart answer kinds, and
another payload label, so the loader refuses with `Internal.engine` instead. -/
def reduce (fuel : Nat) : ContentTerm Empty → Option (ContentTerm Empty)
  | .node .call (f :: args) => do
    let args ← args.attach.mapM fun ⟨a, ha⟩ =>
      have : sizeOf a < sizeOf (ContentTerm.node .call (f :: args)) := by
        have := List.sizeOf_lt_of_mem ha; simp; omega
      reduce fuel a
    match ← reduce fuel f with
    | .node .lam [.bind n body] =>
      if n == args.length then
        if h : fuel > 0 then
          have : fuel - 1 < fuel := by omega
          reduce (fuel - 1) (inst args.toArray 0 body)
        else none
      else pure (.node .call (.node .lam [.bind n body] :: args))
    | f => pure (.node .call (f :: args))
  | .node h kids => return .node h (← kids.attach.mapM fun ⟨k, _⟩ => reduce fuel k)
  | .bind n body => return .bind n (← reduce fuel body)
  | .close s caps env body => return .close s caps (← env.attach.mapM fun ⟨e, _⟩ => reduce fuel e) (← reduce fuel body)
  | t => pure t
termination_by t => (fuel, t)

def inline {R : Type} (defs : R → ContentTerm Empty) : ContentTerm R → ContentTerm Empty
  | .gref r => defs r
  | .node h kids => .node h (kids.map (inline defs))
  | .bind n body => .bind n (inline defs body)
  | .close s caps env body => .close s caps (env.map (inline defs)) (inline defs body)
  | .var i => .var i

def renumber (c : Nat) : ContentTerm Empty → StateM (List Nat) (ContentTerm Empty)
  | .var i => do
    if i < c then return .var i
    let seen ← get
    match seen.idxOf? (i - c) with
    | some k => return .var (c + k)
    | none => set (seen ++ [i - c]); return .var (c + seen.length)
  | .node h kids => return .node h (← kids.mapM (renumber c))
  | .bind n body => return .bind n (← renumber (c + n) body)
  | .close s caps env body => return .close s caps (← env.mapM (renumber c)) body

def text : ContentTerm Empty → String → String
  | .var i, out => out ++ s!"v{i} "
  | .node h kids, out => kids.foldl (fun o k => text k o) (out ++ s!"n{h.tag.length}:{h.tag} {kids.length} ")
  | .bind n body, out => text body (out ++ s!"b{n} ")
  | .close _ caps env body, out =>
    text body (env.foldl (fun o k => text k o) (out ++ s!"c{caps.length}:{caps} {env.length} "))

def literals : ContentTerm Empty → List String
  | .node (.ctor name) [] => [name]
  | .node (.ctor _) kids | .node .tuple kids => kids.flatMap literals
  | .node (.int n) _ => [toString n]
  | .node (.bool b) _ => [if b then "True" else "False"]
  | .node (.str s) _ => [s!"\"{s}\""]
  | _ => []

structure Info where
  label : String
  digest : String

def collect {R : Type} : ContentTerm R → List (SiteName × String × ContentTerm R × Option (ContentTerm R × List (ContentTerm R)))
  | .node .call (.node (.prim p _) [] :: kids) =>
    let here := if awaitsAnswer p then
      match kids with
      | [_, payload, .close s caps env body] => [(s, caps, body, some (payload, env))]
      | _ => []
      else []
    let below := kids.flatMap collect
    here ++ below.filter fun (s, _) => !here.any (·.1 == s)
  | .node _ kids => kids.flatMap collect
  | .bind _ body => collect body
  | .close s caps env body => (s, caps, body, none) :: (env.flatMap collect ++ collect body)
  | _ => []

def info {R : Type} (fuel : Nat) (full : R → ContentTerm Empty) :
    SiteName × String × ContentTerm R × Option (ContentTerm R × List (ContentTerm R)) → Option (SiteName × Info)
  | (s, caps, body, send) => do
    let body ← reduce fuel (inline full body)
    match send with
    | none => return (s, { label := "", digest := Sha256.hex (text body s!"site {caps} ").toUTF8 })
    | some (payload, env) =>
      let payload ← reduce fuel (inline full payload)
      let env ← env.mapM fun e => reduce fuel (inline full e)
      let (parts, _) := ((payload :: env).mapM (renumber 0)).run []
      let label := match literals payload with
        | [] => "(_)"
        | ls => s!"({", ".intercalate ls})"
      return (s, { label, digest := Sha256.hex (text body (parts.foldl (fun o k => text k o) s!"send {caps} ")).toUTF8 })

end Tazuna.Ir.Content
