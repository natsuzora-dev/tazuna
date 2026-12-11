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
  | prim (p : Prim) (args : List Ty) (name : Option String)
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
  | .prim p args name => s!"prim {reprStr p}{String.join (args.map (" " ++ tyText ·))}{match name with | some n => " " ++ reprStr n | none => ""}"
  | .keep => "keep"
  | .set => "set"
  | .clause pat => s!"clause {pat}"
  | .guarded pat => s!"guarded {pat}"

def awaitsResponse : Prim → Bool
  | .requestCommand | .requestQuery | .requestExternalCommand | .requestExternalQuery => true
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
  | @ExprAt.ctor _ _ _ _ _ vs v es _ => .node (.ctor (vs.get v).name) (ofExprs es)
  | .field label k _ e _ => .node (.field label k) [ofExpr e]
  | .index e k _ => .node (.index k.val) [ofExpr e]
  | .update e p _ => .node .update (ofExpr e :: ofPatch p)
  | .call f args => .node .call (ofExpr f :: ofExprs args)
  | @ExprAt.lam _ _ _ ps _ body => .node .lam [.bind ps.length (ofExpr body)]
  | .let_ e body => .node .let_ [ofExpr e, .bind 1 (ofExpr body)]
  | .case e cs _ _ => .node .case_ (ofExpr e :: ofClauses cs)
  | .list items _ => .node .list (ofItems items)
  | .tuple es _ => .node .tuple (ofExprs es)
  | .bin op l r _ => .node (.bin (Canonical.binOp op "")) [ofExpr l, ofExpr r]
  | .not e => .node .not [ofExpr e]
  | .neg e => .node .neg [ofExpr e]
  | .prim p args _ pl => .node (.prim p args (p.litText? pl.lit)) []
  | @ExprAt.close _ _ _ Γ' _ site env _ _ _ body =>
    .close (key site) s!"close{String.join (Γ'.map (" " ++ tyText ·))}" (ofExprs env) (ofExpr body)
  | @ExprAt.closeRequest _ _ _ Γ' _ _ site env _ _ _ _ body =>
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
  | .node .call (.node (.prim p _ _) [] :: kids) =>
    let here := if awaitsResponse p then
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

/-- The sites of the term's closures. -/
def ContentTerm.closeSites {R : Type} : ContentTerm R → List SiteName
  | .node _ kids => kids.flatMap ContentTerm.closeSites
  | .bind _ body => ContentTerm.closeSites body
  | .close s _ env body => s :: (env.flatMap ContentTerm.closeSites ++ ContentTerm.closeSites body)
  | .var _ | .gref _ => []

/-- `collect` lists every closure's site. -/
theorem collect_closeSites {R : Type} : (t : ContentTerm R) → ∀ s ∈ t.closeSites, ∃ x ∈ collect t, x.1 = s
  | .var _, s, h | .gref _, s, h => by simp [ContentTerm.closeSites] at h
  | .bind _ body, s, h => by
    simp only [ContentTerm.closeSites] at h
    obtain ⟨x, hx, e⟩ := collect_closeSites body s h
    exact ⟨x, by simpa [collect] using hx, e⟩
  | .close s' caps env body, s, h => by
    simp only [ContentTerm.closeSites, List.mem_cons, List.mem_append, List.mem_flatMap] at h
    rcases h with rfl | ⟨k, hk, hs⟩ | hs
    · exact ⟨(s, caps, body, none), by simp [collect], rfl⟩
    · have := List.sizeOf_lt_of_mem hk
      obtain ⟨x, hx, e⟩ := collect_closeSites k s hs
      exact ⟨x, by simp only [collect, List.mem_cons, List.mem_append, List.mem_flatMap]; exact Or.inr (Or.inl ⟨k, hk, hx⟩), e⟩
    · obtain ⟨x, hx, e⟩ := collect_closeSites body s hs
      exact ⟨x, by simp only [collect, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr hx), e⟩
  | .node h kids, s, hs => by
    simp only [ContentTerm.closeSites, List.mem_flatMap] at hs
    obtain ⟨k, hk, hs⟩ := hs
    have := List.sizeOf_lt_of_mem hk
    obtain ⟨x, hx, e⟩ := collect_closeSites k s hs
    have below : x ∈ kids.flatMap collect := List.mem_flatMap.2 ⟨k, hk, hx⟩
    by_cases hcp : ∃ p args n kids', h = .call ∧ kids = .node (.prim p args n) [] :: kids'
    · obtain ⟨p, args, n, kids', rfl, rfl⟩ := hcp
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp [ContentTerm.closeSites] at hs
      · have below' : x ∈ kids'.flatMap collect := List.mem_flatMap.2 ⟨k, hk, hx⟩
        rw [collect.eq_def]
        dsimp only
        generalize (if awaitsResponse p then _ else []) = here
        cases hb : here.any (·.1 == x.1) with
        | true =>
          obtain ⟨y, hy, ey⟩ := List.any_eq_true.1 hb
          exact ⟨y, List.mem_append_left _ hy, by simpa [e] using ey⟩
        | false =>
          refine ⟨x, List.mem_append_right _ (List.mem_filter.2 ⟨below', ?_⟩), e⟩
          show (!here.any (·.1 == x.1)) = true
          rw [hb]; rfl
    · have hc : collect (.node h kids) = kids.flatMap collect := by
        rw [collect.eq_def]
        split
        · rename_i p _ _ kids' heq
          simp only [ContentTerm.node.injEq] at heq
          exact absurd ⟨p, _, _, kids', heq.1, heq.2⟩ hcp
        · rename_i heq
          simp only [ContentTerm.node.injEq] at heq
          rw [heq.2]
        all_goals first | (rename_i heq; cases heq) | simp_all
      rw [hc]
      exact ⟨x, below, e⟩
termination_by t => sizeOf t

section
variable {G : List Ty} {L : Type} (key : L → SiteName)

mutual
theorem closeSites_ofExpr {Γ : List Ty} {t : Ty} :
    (e : ExprAt L G Γ t) → ∀ s ∈ e.siteList, key s ∈ (ofExpr key e).closeSites
  | .int _, _, h | .str _, _, h | .bool _, _, h | .var _, _, h | .global _, _, h | .prim .., _, h => by
    simp [ExprAt.siteList] at h
  | .ctor _ es _, s, h | .tuple es _, s, h => by
    simp only [ExprAt.siteList] at h
    simpa [ofExpr, ContentTerm.closeSites] using closeSites_ofExprs es s h
  | .list items _, s, h => by
    simp only [ExprAt.siteList] at h
    simpa [ofExpr, ContentTerm.closeSites] using closeSites_ofItems items s h
  | .field _ _ _ e _, s, h | .index e _ _, s, h | .not e, s, h | .neg e, s, h => by
    simp only [ExprAt.siteList] at h
    simpa [ofExpr, ContentTerm.closeSites] using closeSites_ofExpr e s h
  | .lam e, s, h => by
    simp only [ExprAt.siteList] at h
    simpa [ofExpr, ContentTerm.closeSites] using closeSites_ofExpr e s h
  | .update e p _, s, h => by
    simp only [ExprAt.siteList, List.mem_append] at h
    rcases h with h | h
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr e s h]
    · have := closeSites_ofPatch p s h
      simp only [List.mem_flatMap] at this
      obtain ⟨a, ha, hs⟩ := this
      simp only [ofExpr, ContentTerm.closeSites, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨a, ha, hs⟩
  | .call g args, s, h => by
    simp only [ExprAt.siteList, List.mem_append] at h
    rcases h with h | h
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr g s h]
    · have := closeSites_ofExprs args s h
      simp only [List.mem_flatMap] at this
      obtain ⟨a, ha, hs⟩ := this
      simp only [ofExpr, ContentTerm.closeSites, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨a, ha, hs⟩
  | .let_ e b, s, h => by
    simp only [ExprAt.siteList, List.mem_append] at h
    rcases h with h | h
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr e s h]
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr b s h]
  | .bin _ l r _, s, h => by
    simp only [ExprAt.siteList, List.mem_append] at h
    rcases h with h | h
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr l s h]
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr r s h]
  | .case e cs _ _, s, h => by
    simp only [ExprAt.siteList, List.mem_append] at h
    rcases h with h | h
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr e s h]
    · have := closeSites_ofClauses cs s h
      simp only [List.mem_flatMap] at this
      obtain ⟨a, ha, hs⟩ := this
      simp only [ofExpr, ContentTerm.closeSites, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨a, ha, hs⟩
  | .close _ env _ _ _ b, s, h | .closeRequest _ env _ _ _ _ b, s, h => by
    simp only [ExprAt.siteList, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [ofExpr, ContentTerm.closeSites]
    · have := closeSites_ofExprs env s h
      simp only [List.mem_flatMap] at this
      obtain ⟨a, ha, hs⟩ := this
      simp only [ofExpr, ContentTerm.closeSites, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inl ⟨a, ha, hs⟩)
    · simp [ofExpr, ContentTerm.closeSites, closeSites_ofExpr b s h]
theorem closeSites_ofExprs {Γ ts : List Ty} :
    (es : ExprsAt L G Γ ts) → ∀ s ∈ es.siteList, key s ∈ (ofExprs key es).flatMap ContentTerm.closeSites
  | .nil, _, h => by simp [ExprsAt.siteList] at h
  | .cons e es, s, h => by
    simp only [ExprsAt.siteList, List.mem_append] at h
    simp only [ofExprs, List.flatMap_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl (closeSites_ofExpr e s h)
    · exact Or.inr (closeSites_ofExprs es s h)
theorem closeSites_ofItems {Γ : List Ty} {t : Ty} :
    (es : ItemsAt L G Γ t) → ∀ s ∈ es.siteList, key s ∈ (ofItems key es).flatMap ContentTerm.closeSites
  | .nil, _, h => by simp [ItemsAt.siteList] at h
  | .cons e es, s, h => by
    simp only [ItemsAt.siteList, List.mem_append] at h
    simp only [ofItems, List.flatMap_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl (closeSites_ofExpr e s h)
    · exact Or.inr (closeSites_ofItems es s h)
theorem closeSites_ofPatch {Γ ts : List Ty} :
    (p : PatchAt L G Γ ts) → ∀ s ∈ p.siteList, key s ∈ (ofPatch key p).flatMap ContentTerm.closeSites
  | .nil, _, h => by simp [PatchAt.siteList] at h
  | .keep rest, s, h => by
    simp only [PatchAt.siteList] at h
    simpa [ofPatch, ContentTerm.closeSites] using closeSites_ofPatch rest s h
  | .set e rest, s, h => by
    simp only [PatchAt.siteList, List.mem_append] at h
    simp only [ofPatch, List.flatMap_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl (by simp [ContentTerm.closeSites, closeSites_ofExpr e s h])
    · exact Or.inr (closeSites_ofPatch rest s h)
theorem closeSites_ofClauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt L G Γ t r sh ne) → ∀ s ∈ cs.siteList, key s ∈ (ofClauses key cs).flatMap ContentTerm.closeSites
  | .nil, _, h => by simp [ClausesAt.siteList] at h
  | .cons _ body rest, s, h => by
    simp only [ClausesAt.siteList, List.mem_append] at h
    simp only [ofClauses, List.flatMap_cons, List.mem_append]
    rcases h with h | h
    · exact Or.inl (by simp [ContentTerm.closeSites, closeSites_ofExpr body s h])
    · exact Or.inr (closeSites_ofClauses rest s h)
  | .guarded _ g body rest, s, h => by
    simp only [ClausesAt.siteList, List.mem_append] at h
    simp only [ofClauses, List.flatMap_cons, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (by simp [ContentTerm.closeSites, closeSites_ofExpr g s h])
    · exact Or.inl (by simp [ContentTerm.closeSites, closeSites_ofExpr body s h])
    · exact Or.inr (closeSites_ofClauses rest s h)
end

end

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

theorem info_fst {R : Type} {fuel : Nat} {full : R → ContentTerm Empty}
    {x : SiteName × String × ContentTerm R × Option (ContentTerm R × List (ContentTerm R))} {y : SiteName × Info}
    (h : info fuel full x = some y) : y.1 = x.1 := by
  obtain ⟨s, caps, body, send⟩ := x
  unfold info at h
  cases hb : reduce fuel (inline full body) with
  | none => simp [hb] at h
  | some b =>
    cases send with
    | none => simp [hb] at h; subst h; rfl
    | some pe =>
      obtain ⟨payload, env⟩ := pe
      cases hp : reduce fuel (inline full payload) with
      | none => simp [hb, hp] at h
      | some p =>
        cases he : env.mapM fun e => reduce fuel (inline full e) with
        | none => simp [hb, hp, he] at h
        | some es =>
          simp only [hb, hp, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
          split at h
          simp only [Option.some.injEq] at h
          subst h; rfl

theorem mapM_option_mem {α β : Type} {f : α → Option β} :
    (xs : List α) → {ys : List β} → xs.mapM f = some ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: as, ys, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases has : as.mapM f with
      | none => simp [ha, has] at h
      | some bs =>
        simp [ha, has] at h
        subst h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨b, List.mem_cons_self, ha⟩
        · obtain ⟨y, hy, e⟩ := mapM_option_mem as has x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem lookup_isSome_of_mem {β : Type} {s : SiteName} {v : β} : {xs : List (SiteName × β)} → (s, v) ∈ xs →
    (xs.lookup s).isSome = true
  | (k, w) :: xs, h => by
    by_cases hk : s = k
    · subst hk; simp [List.lookup]
    · simp only [List.lookup, show (s == k) = false from by simpa using hk]
      rcases List.mem_cons.1 h with h | h
      · simp at h; exact absurd h.1 hk
      · exact lookup_isSome_of_mem h

/-- Every closure's site has an info in what `collect` and `info` give. -/
theorem infos_cover {R : Type} {fuel : Nat} {full : R → ContentTerm Empty} {raw : ContentTerm R}
    {infos : List (SiteName × Info)} (h : (collect raw).mapM (info fuel full) = some infos) :
    ∀ s ∈ raw.closeSites, (infos.lookup s).isSome = true := fun s hs => by
  obtain ⟨x, hx, rfl⟩ := collect_closeSites raw s hs
  obtain ⟨y, hy, e⟩ := mapM_option_mem _ h x hx
  have := info_fst e
  obtain ⟨s', i⟩ := y
  simp only at this
  subst this
  exact lookup_isSome_of_mem hy

end Tazuna.Ir.Content
