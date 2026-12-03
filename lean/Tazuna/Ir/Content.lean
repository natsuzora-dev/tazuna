import Tazuna.Ir.Canonical
import Tazuna.Sha256

/-! What a kept function is, apart from where it is written: its content, as Unison and git name a definition by a
digest of what it says. A site's content is its body over the values it captures, with every global it calls inlined
and each call of a function written in place reduced, so extracting a helper or inlining one changes no content; a
send's content adds the payload and the captured values as written at the send, with the variables they read numbered
by first use. Elaboration has already removed names and positions. Content names things and orders them: it never
decides a verdict, so the reduction needs no proof, only to be deterministic. -/

namespace Tazuna.Ir.Content

/-- What a node of a content term is, by the expression form it comes from. A pattern and an operator are held as
their canonical text, which is all content reads of them. -/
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

/-- A term without types: `var` reads a local by de Bruijn index, `bind n` binds `n` locals in its body, `close`
holds a kept function's captured values (over the outer locals) and its body (over the captures alone), and `gref`
reads the definition at that index, the oldest first. -/
inductive ContentTerm where
  | var (i : Nat)
  | node (head : Head) (kids : List ContentTerm)
  | bind (n : Nat) (body : ContentTerm)
  | close (site : SiteName) (caps : String) (env : List ContentTerm) (body : ContentTerm)
  | gref (k : Nat)
deriving Inhabited

/-- The type with every declared type's index set to 0, so it is its arguments and its variants' field types alone. -/
partial def _root_.Tazuna.Ir.Ty.unindexed : Ty → Ty
  | .adt _ args vs => .adt 0 (args.map Ty.unindexed) (vs.map (·.map Ty.unindexed))
  | .list t => .list t.unindexed
  | .bag t => .bag t.unindexed
  | .table k v => .table k.unindexed v.unindexed
  | .tuple ts => .tuple (ts.map Ty.unindexed)
  | .fn ps r => .fn (ps.map Ty.unindexed) r.unindexed
  | .dsl k args => .dsl k (args.map Ty.unindexed)
  | t => t

/-- A type as content (`Canonical.ty`), with no name and no index: a declared type is its arguments and its variants'
field types, as Unison names a type by its structure. The index is the type's place among the program's types sorted
by their module-qualified names, so with it, moving a type to another module or declaring another type anywhere in the
spec would change a content. -/
def tyText (t : Ty) : String := Canonical.ty t.unindexed ""

/-- A declared type as content: its name without its module, its parameters' count, and each variant's name and its
fields' labels and types (`tyText`). -/
def declText (d : TypeDecl) : String :=
  Canonical.typeDecl { d with
    name := shortName d.name
    variants := d.variants.map fun var => { var with fields := var.fields.map fun f => { f with ty := f.ty.unindexed } } } ""

/-- The head as a digest reads it. -/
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

/-- The built-ins whose third argument is the `on_answer` of the payload they send or request. -/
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

/-- Every definition's term, the oldest first. -/
def ofDefs (T : List TypeDecl) : {G : List Ty} → Defs G → Array ContentTerm
  | [], .nil => #[]
  | _ :: _, .snoc ds _ body => (ofDefs T ds).push (ofExpr T SiteId.toSiteName body)

/-- The term with `d` added to each local at or past `c`. -/
partial def shift (d c : Nat) : ContentTerm → ContentTerm
  | .var i => .var (if i < c then i else i + d)
  | .node h kids => .node h (kids.map (shift d c))
  | .bind n body => .bind n (shift d (c + n) body)
  | .close s caps env body => .close s caps (env.map (shift d c)) body
  | .gref k => .gref k

/-- The term over `n` more locals with the `n` innermost of them, past `c`, replaced by `args` (the first argument
for the innermost). -/
partial def inst (args : Array ContentTerm) (c : Nat) : ContentTerm → ContentTerm
  | .var i =>
    if i < c then .var i
    else if h : i - c < args.size then shift c 0 args[i - c]
    else .var (i - args.size)
  | .node h kids => .node h (kids.map (inst args c))
  | .bind n body => .bind n (inst args (c + n) body)
  | .close s caps env body => .close s caps (env.map (inst args c)) body
  | .gref k => .gref k

/-- The term with each call of a function written in place reduced, as long as `fuel` lasts. -/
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
/-- The term with each definition it reads put in place, `defs` holding each definition's own. -/
partial def inline (defs : Array ContentTerm) : ContentTerm → ContentTerm
  | .gref k => defs[k]?.getD (.gref k)
  | .node h kids => .node h (kids.map (inline defs))
  | .bind n body => .bind n (inline defs body)
  | .close s caps env body => .close s caps (env.map (inline defs)) (inline defs body)
  | .var i => .var i

/-- Each definition with what it reads in place and reduced; a definition reads only older ones. -/
def inlined (raw : Array ContentTerm) : Array ContentTerm :=
  raw.foldl (fun done t => done.push (reduce 10000 (inline done t))) #[]

/-- The terms with the locals they read from outside (at or past `c`) numbered by first use. -/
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

/-- The text a digest reads: each tag length-prefixed, so no tag reads as a delimiter; sites leave no trace. -/
partial def text : ContentTerm → String → String
  | .var i, out => out ++ s!"v{i} "
  | .node h kids, out => kids.foldl (fun o k => text k o) (out ++ s!"n{h.tag.length}:{h.tag} {kids.length} ")
  | .bind n body, out => text body (out ++ s!"b{n} ")
  | .close _ caps env body, out =>
    text body (env.foldl (fun o k => text k o) (out ++ s!"c{caps.length}:{caps} {env.length} "))
  | .gref k, out => out ++ s!"g{k} "

/-- The literal parts of a payload, as its label shows them: the payload where it is a literal, else the literal
parts of a constructor's or a tuple's fields; nothing else is read. -/
partial def literals : ContentTerm → List String
  | .node (.ctor name) [] => [name]
  | .node (.ctor _) kids | .node .tuple kids => kids.flatMap literals
  | .node (.int n) _ => [toString n]
  | .node (.bool b) _ => [if b then "True" else "False"]
  | .node (.str s) _ => [s!"\"{s}\""]
  | _ => []

/-- What a site's content gives the names of the own kinds it answers: the payload's label and the digest. -/
structure Info where
  label : String
  digest : String

/-- The kept functions and sends of a term: each site with its content, and each send's or external request's payload
and captured values beside its `on_answer` site. -/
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

/-- A site `collect` found, with its content (`Info`), `full` holding each definition's term with what it reads in
place (`inlined`). -/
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

/-- Each site of the definitions with its content (`Info`). Two sites have one digest exactly when, past a SHA-256
collision, their content is the same. -/
def sites (T : List TypeDecl) {G : List Ty} (d : Defs G) : List (SiteName × Info) :=
  let raw := ofDefs T d
  (raw.toList.flatMap collect).map (info (inlined raw))

end Tazuna.Ir.Content
