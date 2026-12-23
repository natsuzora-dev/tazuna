import Tazuna.Ir.Canonical
import Tazuna.Sha256

namespace Tazuna.Ir

namespace Content

variable {T : TypeTable}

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
  | prim (p : Prim) (args : List String) (name : Option String)
  | keep
  | set
  | clause (pat : String)
  | guarded (pat : String)

/-- What a definition computes, without the names it is written with. It refers to another definition by an `R`; a term with
those inlined has `R := Empty`. -/
inductive ContentTerm (R : Type) where
  | var (i : Nat)
  | node (head : Head) (kids : List (ContentTerm R))
  | bind (n : Nat) (body : ContentTerm R)
  | close (caps : String) (env : List (ContentTerm R)) (body : ContentTerm R)
  | ref (r : R)
deriving Inhabited

/-- A type's text as a content head writes it (`TypeText`). -/
def tyText (T : TypeTable) (t : Ty) : String := Canonical.ty T t ""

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
  | .prim p args name => s!"prim {reprStr p}{String.join (args.map (" " ++ ·))}{match name with | some n => " " ++ reprStr n | none => ""}"
  | .keep => "keep"
  | .set => "set"
  | .clause pat => s!"clause {pat}"
  | .guarded pat => s!"guarded {pat}"

def awaitsResponse : Prim → Bool
  | .requestCommand | .requestQuery | .requestExternalCommand | .requestExternalQuery => true
  | _ => false

def capsText (T : TypeTable) (Γ : List Ty) (t : Ty) : String :=
  s!"{if t.isStructureFree T then "close" else "closeEffect"}{String.join (Γ.map (" " ++ tyText T ·))}"

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {N R : Type} (gl : {t : Ty} → Gl t → R) (site : {Γ : List Ty} → {t : Ty} → S Γ t → R)

mutual
def ofExpr {Γ : List Ty} {t : Ty} : ExprAt T Gl S N Γ t → ContentTerm R
  | .int n => .node (.int n) []
  | .str s => .node (.str s.1) []
  | .bool b => .node (.bool b) []
  | .var v => .var v.idx
  | .global g => .ref (gl g)
  | @ExprAt.ctor _ _ _ _ _ i args v es _ => .node (.ctor ((TypeDecl.altsAt T i args).get v).name) (ofExprs es)
  | .field label k _ e _ => .node (.field label k) [ofExpr e]
  | .index e k _ => .node (.index k.val) [ofExpr e]
  | .update _ e p _ => .node .update (ofExpr e :: ofPatch p)
  | .call f args => .node .call (ofExpr f :: ofExprs args)
  | @ExprAt.lam _ _ _ _ _ ps _ body => .node .lam [.bind ps.length (ofExpr body)]
  | .let_ e body => .node .let_ [ofExpr e, .bind 1 (ofExpr body)]
  | .case e cs _ _ => .node .case_ (ofExpr e :: ofClauses cs)
  | .list items _ => .node .list (ofItems items)
  | .tuple es _ => .node .tuple (ofExprs es)
  | .bin op l r _ => .node (.bin (Canonical.binOp op "")) [ofExpr l, ofExpr r]
  | .not e => .node .not [ofExpr e]
  | .neg e => .node .neg [ofExpr e]
  | .prim p args _ pl => .node (.prim p (args.map (tyText T)) (p.litText? pl.lit)) []
  | @ExprAt.close _ _ _ _ _ Γ' t s env _ => .close (capsText T Γ' t) (ofExprs env) (.ref (site s))
  | @ExprAt.closeRequest _ _ _ _ _ Γ' ps r s env _ _ => .close (capsText T Γ' (.fn ps r)) (ofExprs env) (.ref (site s))
def ofExprs {Γ ts : List Ty} : ExprsAt T Gl S N Γ ts → List (ContentTerm R)
  | .nil => []
  | .cons e es => ofExpr e :: ofExprs es
def ofItems {Γ : List Ty} {t : Ty} : ItemsAt T Gl S N Γ t → List (ContentTerm R)
  | .nil => []
  | .cons e es => ofExpr e :: ofItems es
def ofPatch {Γ ts : List Ty} : PatchAt T Gl S N Γ ts → List (ContentTerm R)
  | .nil => []
  | .keep rest => .node .keep [] :: ofPatch rest
  | .set e rest => .node .set [ofExpr e] :: ofPatch rest
def ofClauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S N Γ t r sh ne → List (ContentTerm R)
  | .nil => []
  | @ClausesAt.cons _ _ _ _ _ _ _ _ _ Δ p body rest =>
    .node (.clause (Canonical.pat p "")) [.bind Δ.length (ofExpr body)] :: ofClauses rest
  | @ClausesAt.guarded _ _ _ _ _ _ _ _ _ Δ p g body rest =>
    .node (.guarded (Canonical.pat p "")) [.bind Δ.length (ofExpr g), .bind Δ.length (ofExpr body)] ::
      ofClauses rest
end

end

def shift (d c : Nat) : ContentTerm Empty → ContentTerm Empty
  | .var i => .var (if i < c then i else i + d)
  | .node h kids => .node h (kids.map (shift d c))
  | .bind n body => .bind n (shift d (c + n) body)
  | .close caps env body => .close caps (env.map (shift d c)) body

def inst (args : Array (ContentTerm Empty)) (c : Nat) : ContentTerm Empty → ContentTerm Empty
  | .var i =>
    if i < c then .var i
    else if h : i - c < args.size then shift c 0 args[i - c]
    else .var (i - args.size)
  | .node h kids => .node h (kids.map (inst args c))
  | .bind n body => .bind n (inst args (c + n) body)
  | .close caps env body => .close caps (env.map (inst args c)) body

def depth : Nat := 10000

/-- The term with every call of a lambda on all its arguments reduced, so a site's digest and label read what the site
computes, not how helpers split it; none where they nest deeper than `fuel`. A spec has no recursion, so
every term reduces, but higher-order helpers can make the reductions nest without bound in the spec's size. A term
reduced only part of the way would give the site another digest, which orders sites and tells apart response kinds, and
another payload label, so the loader refuses with `Internal.error` instead. -/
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
  | .close caps env body => return .close caps (← env.attach.mapM fun ⟨e, _⟩ => reduce fuel e) (← reduce fuel body)
  | t => pure t
termination_by t => (fuel, t)

def inline {R : Type} (defs : R → ContentTerm Empty) : ContentTerm R → ContentTerm Empty
  | .ref r => defs r
  | .node h kids => .node h (kids.map (inline defs))
  | .bind n body => .bind n (inline defs body)
  | .close caps env body => .close caps (env.map (inline defs)) (inline defs body)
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
  | .close caps env body => return .close caps (← env.mapM (renumber c)) body

def text : ContentTerm Empty → String → String
  | .var i, out => out ++ s!"v{i} "
  | .node h kids, out => kids.foldl (fun o k => text k o) (out ++ s!"n{h.tag.length}:{h.tag} {kids.length} ")
  | .bind n body, out => text body (out ++ s!"b{n} ")
  | .close caps env body, out =>
    text body (env.foldl (fun o k => text k o) (out ++ s!"c{caps.length}:{caps} {env.length} "))

def literals : ContentTerm Empty → List String
  | .node (.ctor name) [] => [name]
  | .node (.ctor _) kids | .node .tuple kids => kids.flatMap literals
  | .node (.int n) _ => [toString n]
  | .node (.bool b) _ => [if b then "True" else "False"]
  | .node (.str s) _ => [s!"\"{s}\""]
  | _ => []

/-- A payload and the values its response's site captures, where an expression sends a request that awaits a response, with that
site. -/
structure Send (S R : Type) where
  site : S
  payload : ContentTerm R
  env : List (ContentTerm R)

def sendsOf {R : Type} : ContentTerm R → List (Send R R)
  | .node .call (.node (.prim p _ _) [] :: kids) =>
    let here := match kids with
      | [_, payload, .close _ env (.ref r)] => if awaitsResponse p then [⟨r, payload, env⟩] else []
      | _ => []
    here ++ kids.flatMap sendsOf
  | .node _ kids => kids.flatMap sendsOf
  | .bind _ body => sendsOf body
  | .close _ env body => env.flatMap sendsOf ++ sendsOf body
  | .var _ | .ref _ => []

structure Entry where
  content : ContentTerm Empty
  sends : List (Send Nat Empty)

/-- How a site is told apart from others by content: `digest` is of what it computes and, where it handles a response, of what
is sent; `label` shows the literals of that payload, and is empty on other sites. -/
structure _root_.Tazuna.Ir.SiteInfo where
  label : String
  digest : String

def Entry.of? {k : Nat} (raw : ContentTerm (Fin k)) (before : Fin k → ContentTerm Empty) : Option Entry := do
  let full (t : ContentTerm (Fin k)) := reduce depth (inline before t)
  return ⟨← full raw, ← (sendsOf raw).mapM fun s => return ⟨s.site, ← full s.payload, ← s.env.mapM full⟩⟩

end Content

variable {T : Signatures}

open Content

/-- The error is the first definition whose content nests deeper than `depth`. -/
def Code.entries (D : Code T) : (n : Nat) → n ≤ T.size → Except (Fin T.size) (Vector Entry n)
  | 0, _ => .ok #v[]
  | n + 1, h => do
    let before ← D.entries n (Nat.le_of_succ_le h)
    let raw := ofExpr (fun g => (⟨g.2.place, g.2.place_lt⟩ : Fin n)) (fun s => ⟨s.2.place, s.2.place_lt⟩) (D.body n h)
    match Entry.of? raw (before[·].content) with
    | none => .error ⟨n, h⟩
    | some e => return before.push e

def siteInfo (caps : String) (body : ContentTerm Empty) : Option (Send Nat Empty) → SiteInfo
  | none => { label := "", digest := Sha256.hex (text body s!"site {caps} ").toUTF8 }
  | some s =>
    let (parts, _) := ((s.payload :: s.env).mapM (renumber 0)).run []
    { label := match literals s.payload with
        | [] => "(_)"
        | ls => s!"({", ".intercalate ls})"
      digest := Sha256.hex (text body (parts.foldl (fun o k => text k o) s!"send {caps} ")).toUTF8 }

def Code.infos (D : Code T) : Except (Fin T.size) (Vector (Option SiteInfo) T.size) := do
  let entries ← D.entries T.size (Nat.le_refl _)
  let sent : Std.HashMap Nat (Send Nat Empty) := entries.toList.foldl (init := {}) fun m e =>
    e.sends.foldl (init := m) fun m s => m.insertIfNew s.site s
  return Vector.ofFn fun k => match T.signatures[k] with
    | .global .. => none
    | .site _ Γ t => some (siteInfo (capsText T Γ t) entries[k].content sent[k.val]?)

theorem Code.infos_isSome {D : Code T} {xs : Vector (Option SiteInfo) T.size} (h : D.infos = .ok xs) {n : Nat}
    {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : (xs[s.2.place]'s.2.lt_size.place_lt).isSome = true := by
  simp only [infos, bind, Except.bind] at h
  split at h
  · cases h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := Array.getElem?_eq_some_iff.1 s.2.getElem?_place
    simp [this.2]

structure Code.SiteInfos (D : Code T) where
  infos : Vector (Option SiteInfo) T.size
  infos_eq : D.infos = .ok infos

def Code.SiteInfos.of {D : Code T} (I : D.SiteInfos) {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : SiteInfo :=
  (I.infos[s.2.place]'s.2.lt_size.place_lt).get (Code.infos_isSome I.infos_eq s)

end Tazuna.Ir
