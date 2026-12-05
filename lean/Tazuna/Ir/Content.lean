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

inductive ContentTerm where
  | var (i : Nat)
  | node (head : Head) (kids : List ContentTerm)
  | bind (n : Nat) (body : ContentTerm)
  | close (site : SiteName) (caps : String) (env : List ContentTerm) (body : ContentTerm)
  | gref (k : Nat)
deriving Inhabited

partial def _root_.Tazuna.Ir.Ty.unindexed : Ty → Ty
  | .adt _ args vs => .adt 0 (args.map Ty.unindexed) (vs.map (·.map Ty.unindexed))
  | .list t => .list t.unindexed
  | .bag t => .bag t.unindexed
  | .table k v => .table k.unindexed v.unindexed
  | .tuple ts => .tuple (ts.map Ty.unindexed)
  | .fn ps r => .fn (ps.map Ty.unindexed) r.unindexed
  | .dsl k args => .dsl k (args.map Ty.unindexed)
  | t => t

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
variable (T : List TypeDecl) {G : List Ty} {L : Type} (key : L → SiteName)

-- A variant the table does not declare shows by its index, as only a loaded program's types reach here.
set_option linter.tazuna.silentDefault false in
mutual
def ofExpr {Γ : List Ty} {t : Ty} : ExprAt L G Γ t → ContentTerm
  | .int n => .node (.int n) []
  | .str s => .node (.str s.1) []
  | .bool b => .node (.bool b) []
  | .var v => .var v.idx
  | .global v => .gref (G.length - 1 - v.idx)
  | @ExprAt.ctor _ _ _ i _ vs v es =>
    let name := ((T[i]?.bind (·.variants[v.val]?)).map (·.name)).getD (toString v.val)
    .node (.ctor name) (ofExprs es)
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
def ofExprs {Γ ts : List Ty} : ExprsAt L G Γ ts → List ContentTerm
  | .nil => []
  | .cons e es => ofExpr e :: ofExprs es
def ofItems {Γ : List Ty} {t : Ty} : ItemsAt L G Γ t → List ContentTerm
  | .nil => []
  | .cons e es => ofExpr e :: ofItems es
def ofPatch {Γ ts : List Ty} : PatchAt L G Γ ts → List ContentTerm
  | .nil => []
  | .keep rest => .node .keep [] :: ofPatch rest
  | .set e rest => .node .set [ofExpr e] :: ofPatch rest
def ofClauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt L G Γ t r sh ne → List ContentTerm
  | .nil => []
  | @ClausesAt.cons _ _ _ _ _ _ _ Δ p body rest =>
    .node (.clause (Canonical.pat p "")) [.bind Δ.length (ofExpr body)] :: ofClauses rest
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δ p g body rest =>
    .node (.guarded (Canonical.pat p "")) [.bind Δ.length (ofExpr g), .bind Δ.length (ofExpr body)] ::
      ofClauses rest
end

end

def ofDefs (T : List TypeDecl) : {G : List Ty} → Defs G → Array ContentTerm
  | [], .nil => #[]
  | _ :: _, .snoc ds _ body => (ofDefs T ds).push (ofExpr T SiteId.toSiteName body)

partial def shift (d c : Nat) : ContentTerm → ContentTerm
  | .var i => .var (if i < c then i else i + d)
  | .node h kids => .node h (kids.map (shift d c))
  | .bind n body => .bind n (shift d (c + n) body)
  | .close s caps env body => .close s caps (env.map (shift d c)) body
  | .gref k => .gref k

partial def inst (args : Array ContentTerm) (c : Nat) : ContentTerm → ContentTerm
  | .var i =>
    if i < c then .var i
    else if h : i - c < args.size then shift c 0 args[i - c]
    else .var (i - args.size)
  | .node h kids => .node h (kids.map (inst args c))
  | .bind n body => .bind n (inst args (c + n) body)
  | .close s caps env body => .close s caps (env.map (inst args c)) body
  | .gref k => .gref k

partial def reduce (fuel : Nat) : ContentTerm → ContentTerm
  | .node .call (f :: args) =>
    let args := args.map (reduce fuel)
    match reduce fuel f with
    | .node .lam [.bind n body] =>
      if n == args.length && fuel > 0 then reduce (fuel - 1) (inst args.toArray 0 body)
      else .node .call (.node .lam [.bind n body] :: args)
    | f => .node .call (f :: args)
  | .node h kids => .node h (kids.map (reduce fuel))
  | .bind n body => .bind n (reduce fuel body)
  | .close s caps env body => .close s caps (env.map (reduce fuel)) (reduce fuel body)
  | t => t

-- A definition reads only older ones, which `inlined` has already put in `defs`.
set_option linter.tazuna.silentDefault false in
partial def inline (defs : Array ContentTerm) : ContentTerm → ContentTerm
  | .gref k => defs[k]?.getD (.gref k)
  | .node h kids => .node h (kids.map (inline defs))
  | .bind n body => .bind n (inline defs body)
  | .close s caps env body => .close s caps (env.map (inline defs)) (inline defs body)
  | .var i => .var i

def inlined (raw : Array ContentTerm) : Array ContentTerm :=
  raw.foldl (fun done t => done.push (reduce 10000 (inline done t))) #[]

partial def renumber (c : Nat) : ContentTerm → StateM (List Nat) ContentTerm
  | .var i => do
    if i < c then return .var i
    let seen ← get
    match seen.idxOf? (i - c) with
    | some k => return .var (c + k)
    | none => set (seen ++ [i - c]); return .var (c + seen.length)
  | .node h kids => return .node h (← kids.mapM (renumber c))
  | .bind n body => return .bind n (← renumber (c + n) body)
  | .close s caps env body => return .close s caps (← env.mapM (renumber c)) body
  | .gref k => return .gref k

partial def text : ContentTerm → String → String
  | .var i, out => out ++ s!"v{i} "
  | .node h kids, out => kids.foldl (fun o k => text k o) (out ++ s!"n{h.tag.length}:{h.tag} {kids.length} ")
  | .bind n body, out => text body (out ++ s!"b{n} ")
  | .close _ caps env body, out =>
    text body (env.foldl (fun o k => text k o) (out ++ s!"c{caps.length}:{caps} {env.length} "))
  | .gref k, out => out ++ s!"g{k} "

partial def literals : ContentTerm → List String
  | .node (.ctor name) [] => [name]
  | .node (.ctor _) kids | .node .tuple kids => kids.flatMap literals
  | .node (.int n) _ => [toString n]
  | .node (.bool b) _ => [if b then "True" else "False"]
  | .node (.str s) _ => [s!"\"{s}\""]
  | _ => []

structure Info where
  label : String
  digest : String

partial def collect : ContentTerm → List (SiteName × String × ContentTerm × Option (ContentTerm × List ContentTerm))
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

def info (full : Array ContentTerm) : SiteName × String × ContentTerm × Option (ContentTerm × List ContentTerm) → SiteName × Info
  | (s, caps, body, send) =>
    let body := reduce 10000 (inline full body)
    match send with
    | none => (s, { label := "", digest := Sha256.hex (text body s!"site {caps} ").toUTF8 })
    | some (payload, env) =>
      let payload := reduce 10000 (inline full payload)
      let env := env.map fun e => reduce 10000 (inline full e)
      let (parts, _) := ((payload :: env).mapM (renumber 0)).run []
      let label := match literals payload with
        | [] => "(_)"
        | ls => s!"({", ".intercalate ls})"
      (s, { label, digest := Sha256.hex (text body (parts.foldl (fun o k => text k o) s!"send {caps} ")).toUTF8 })

def sites (T : List TypeDecl) {G : List Ty} (d : Defs G) : List (SiteName × Info) :=
  let raw := ofDefs T d
  (raw.toList.flatMap collect).map (info (inlined raw))

end Tazuna.Ir.Content
