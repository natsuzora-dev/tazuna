import Tazuna.Ir.Elab
import Tazuna.Ir.Content
import Tazuna.Ir.Infer
import Tazuna.Ir.Aliases

namespace Tazuna.Ir.Load

open Surface (SurfaceTy At)
open Elab

/-- A global as the IR writes it. -/
inductive Source where
  | fn (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) (body : Surface.Expr)
  | const (annotation : Option SurfaceTy) (value : Surface.Expr)

structure Written where
  name : String
  pos : At
  source : Source

/-- A global once inferred: its signature, and its body with every type Lean's, naming only built-ins and the `k`
globals inferred before it. -/
inductive Body (k : Nat) where
  | fn (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) (body : Typed.Expr (Ref k) SurfaceTy)
  | const (ty : SurfaceTy) (value : Typed.Expr (Ref k) SurfaceTy)

structure Global (k : Nat) where
  name : String
  pos : At
  sig : Sig
  body : Body k

/-- The globals in the order inference took them, each after every global it names: the `k`-th names only the `k`
before it, so following names always ends. -/
inductive Globals : Nat → Type
  | nil : Globals 0
  | snoc {k : Nat} (gs : Globals k) (g : Global k) : Globals (k + 1)

def Globals.get : {n : Nat} → Globals n → (i : Nat) → i < n → Global i
  | _, .snoc (k := k) gs g, i, h => if he : i = k then he ▸ g else gs.get i (by omega)
  | _, .nil, _, h => absurd h (Nat.not_lt_zero _)

/-- The position of the global named `name`. -/
def Globals.find : {n : Nat} → Globals n → String → Option (Fin n)
  | _, .nil, _ => none
  | _, .snoc (k := k) gs g, name =>
    if g.name == name then some ⟨k, by omega⟩ else (gs.find name).map fun (i : Fin k) => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def moduleOf (name : String) : String := ".".intercalate (name.splitOn ".").dropLast

abbrev Ref := String × At

mutual
def refs : Surface.Expr → List Ref
  | .mk pos node => refsNode pos node
def refsNode (pos : At) : Surface.Node → List Ref
  | .int _ | .str _ | .var _ => []
  | .ref n => [(n, pos)]
  | .ctor _ _ as => refsArgs as
  | .field e _ | .index e _ | .un _ e => refs e
  | .update _ _ e fs => refs e ++ refsArgs fs
  | .call f as => refs f ++ refsArgs as
  | .capture _ f bs as => refs f ++ refsArgs bs ++ refsArgs as
  | .pipe l r | .bin _ l r => refs l ++ refs r
  | .lam _ _ b => refs b
  | .block stmts => refsStmts stmts
  | .case ss cs => refsList ss ++ refsClauses cs
  | .list es | .tuple es => refsList es
def refsList : List Surface.Expr → List Ref
  | [] => []
  | e :: es => refs e ++ refsList es
def refsArgs : List Surface.Arg → List Ref
  | [] => []
  | .value _ v :: as => refs v ++ refsArgs as
  | .shorthand .. :: as => refsArgs as
def refsStmts : List Surface.Stmt → List Ref
  | [] => []
  | .let_ _ _ _ v :: ss | .expr v :: ss => refs v ++ refsStmts ss
  | .use _ _ c :: ss => refs c ++ refsStmts ss
def refsClauses : List Surface.Clause → List Ref
  | [] => []
  | .mk _ none b :: cs => refs b ++ refsClauses cs
  | .mk _ (some g) b :: cs => refs g ++ refs b ++ refsClauses cs
end

def Written.refs (g : Written) : List Ref :=
  (match g.source with
    | .fn _ _ b => Load.refs b
    | .const _ v => Load.refs v).filter fun (n, _) => (Prim.byName? n).isNone

/-- The globals a global's body names, at the types inference gave their type variables. -/
def Global.refs {k : Nat} (g : Global k) : List (Fin k × At × List SurfaceTy) :=
  (match g.body with
    | .fn _ _ b => b.globals
    | .const _ v => v.globals).filterMap fun
      | (Ref.global i, pos, targs) => some (i, pos, targs)
      | (Ref.prim _, _, _) => none

structure LoadState (T : List TypeDecl) {G0 : List Ty} (base : Defs G0) where
  G : List Ty
  defs : Defs G
  pre : Defs.Prefix base defs
  /-- Each global elaborated so far, by its position and type arguments, with its level in `G` and its type. -/
  done : List ((Nat × List Ty) × Nat × Ty)
  content : GlobalTable (Content.ContentTerm Empty) G
  names : GlobalTable String G

def LoadState.glob {T : List TypeDecl} {G0 : List Ty} {base : Defs G0} (st : LoadState T base) (n : Nat) (args : List Ty) : Option ((t : Ty) × Var st.G t) :=
  match st.done.find? fun ((m, a), _) => m == n && (Ty.sames a args).isSome with
  | some (_, k, t) => (Var.at? st.G (st.G.length - 1 - k) t).map fun v => ⟨t, v⟩
  | none => none

structure LoadContext where
  sources : List (String × String)
  n : Nat
  globals : Globals n

def LoadContext.file (c : LoadContext) (global : String) : Option String := c.sources.lookup (moduleOf global)

def inGlobal {α} (c : LoadContext) (g : String) (e : E α) : Except LoadError α :=
  match e with
  | .ok a => pure a
  | .error f => throw ⟨c.file g, f.pos, s!"{g}: {f.message}", f.cause⟩

/-- The body with each site named by its owner and its 1-based rank in source order. -/
def nameSites {G : List Ty} {t : Ty} (owner : String) (body : ExprAt At G [] t) : ExprAt SiteName G [] t :=
  let key (p : At) : Nat := p.line * 2 ^ 32 + p.col
  let keys := (Id.run ((body.mapSitesM (m := StateM (Array Nat)) fun p => do
    modify (·.push (key p)); pure p) |>.run #[])).2
  let ranked := (keys.toList.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.2)
  Id.run ((body.mapSitesM (m := StateM Nat) fun _ => do
    let i ← modifyGet fun i => (i, i + 1)
    pure ⟨owner, ranked.idxOf i + 1⟩) |>.run' 0)

/-- A global's sites' digests and labels, one for each of its closures' sites, and its own content, each reduced with
`fuel`, or `Internal.engine`'s limit where the reductions nest deeper. -/
def reduced {R : Type} (fuel : Nat) (owner : String) (older : R → Content.ContentTerm Empty) (raw : Content.ContentTerm R) :
    Except LoadError ({infos : List (SiteName × Content.Info) // ∀ s ∈ raw.closeSites, (infos.lookup s).isSome} ×
      Content.ContentTerm Empty) := do
  let deep : LoadError := ⟨none, none, s!"{owner}: reducing its body for its sites' digests nests deeper than {fuel} \
    steps", .engineLimit⟩
  match h : (Content.collect raw).mapM (Content.info fuel older) with
  | none => throw deep
  | some infos =>
    let some content := Content.reduce fuel (Content.inline older raw) | throw deep
    return (⟨infos, Content.infos_cover h⟩, content)

/-- Elaborates the `i`-th global at `args` after every global it names, unless it already is: the state after, and the
global there. A global names only globals before it, so this ends. -/
def demand {T : List TypeDecl} {G0 : List Ty} {base : Defs G0} (c : LoadContext) (i : Nat) (hi : i < c.n)
    (args : List Ty) (st : LoadState T base) : Except LoadError ((st' : LoadState T base) × (t : Ty) × Var st'.G t) := do
  if let some ⟨t, v⟩ := st.glob i args then return ⟨st, t, v⟩
  let g := c.globals.get i hi
  let σ := g.sig.tvars.zip args
  let st ← g.refs.foldlM (init := st) fun st (j, pos, targs) => do
    let args' ← inGlobal c g.name <| targs.mapM fun t => match toTy T σ t with
      | .ok t => pure t
      | .error e => fail pos e
    let ⟨st', _⟩ ← demand c j (Nat.lt_trans j.isLt hi) args' st
    pure st'
  let name := g.name
  let owner ← if args.isEmpty then pure name
    else inGlobal c name do pure s!"{name}({", ".intercalate (← args.mapM (showTy T))})"
  let ⟨t, body⟩ ← inGlobal c name do
    let cx : ElabContext T st.G i :=
      { σ, glob := fun j a => st.glob j a, name := fun j => (c.globals.get j (by omega)).name }
    let ty (s : SurfaceTy) : E Ty := match toTy T σ s with | .ok t => pure t | .error e => fail g.pos e
    match g.body with
    | .fn params ret b =>
      let ⟨tys, hl⟩ ← mapMLen (fun (_, _, s) => ty s) params
      let rt ← ty ret
      let pl : Scope := (params.map (·.2.1)).zip tys
      let ⟨bt, be⟩ ← elabExpr cx pl b
      let be ← coerce cx b.pos rt bt be
      have hc : ctx pl = tys ++ [] := by rw [ctx_zip (by simpa using hl), List.append_nil]
      pure (⟨.fn tys rt, .lam (hc ▸ be)⟩ : (t : Ty) × ExprAt At st.G [] t)
    | .const s v =>
      let want ← ty s
      let ⟨vt, ve⟩ ← elabExpr cx [] v
      pure ⟨want, ← coerce cx v.pos want vt ve⟩
  let body := nameSites owner body
  let raw := Content.ofExpr id body
  let older (r : AnyVar st.G) : Content.ContentTerm Empty := r.2.entry st.content
  let (⟨infos, hinfos⟩, content) ← reduced Content.depth owner older raw
  let body := body.mapSitesIn fun s hs =>
    let i := (infos.lookup s).get (hinfos s (Content.closeSites_ofExpr id body s hs))
    { s with digest := i.digest, label := i.label }
  let next : LoadState T base :=
    { G := t :: st.G, defs := .snoc st.defs t body, pre := Defs.Prefix.snoc st.pre t body,
      done := ((i, args), st.G.length, t) :: st.done, content := (content, st.content),
      names := (owner, st.names) }
  return ⟨next, t, .here⟩
termination_by i
decreasing_by exact j.isLt

/-- How many of `names` a path has not passed through: a path that only grows by a name of `names` it lacks ends. -/
def offPath (names path : List String) : Nat := (names.filter fun n => !path.contains n).length

theorem filter_length_mono {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true
    · simp [hp, h x hp, ih]
    · cases hq : q x <;> simp [hp, hq] <;> omega

theorem offPath_lt {names path : List String} {n : String} (hn : n ∈ names) (hp : n ∉ path) :
    offPath names (n :: path) < offPath names path := by
  unfold offPath
  induction names with
  | nil => cases hn
  | cons m ms ih =>
    by_cases hm : m = n
    · subst hm
      rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_pos (by simpa using hp), List.length_cons]
      exact Nat.lt_succ_of_le (filter_length_mono fun x hx => by
        simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at hx; exact hx.2)
    · have hn' : n ∈ ms := by simpa [Ne.symm hm] using hn
      have := ih hn'
      by_cases hmp : path.contains m <;> simp_all

theorem named_of_find {α : Type} {name : α → String} {xs : List α} {n : String} {t : α} {k : Nat}
    (h : xs.zipIdx.find? (fun p => name p.1 == n) = some (t, k)) : n ∈ xs.map name := by
  have hm := List.mem_of_find?_eq_some h
  have he := List.find?_some h
  simp only [beq_iff_eq] at he
  exact List.mem_map.2 ⟨t, List.fst_mem_of_mem_zipIdx hm, he⟩

/-- The globals, each after every global it names, or the first cycle. The path never holds a global twice, so it
ends (`offPath`). -/
def order (fileOf : String → Option String) (written : List Written) : Except LoadError (List Written) := do
  let finished ← written.attach.foldlM (fun finished ⟨g, hw⟩ => visit [] finished g (by simp) hw) []
  return finished.reverse
where
  visit (path : List String) (finished : List Written) (g : Written) (hg : g.name ∉ path) (hw : g ∈ written) :
      Except LoadError (List Written) := do
    if finished.any (·.name == g.name) then return finished
    let finished ← g.refs.foldlM (init := finished) fun finished (n, pos) =>
      if hc : n == g.name || path.contains n then
        let cycle := (path.reverse.dropWhile (· != n)) ++ [g.name, n]
        throw ⟨fileOf g.name, some pos, s!"{g.name}: {n} depends on itself: {" -> ".intercalate cycle}", .converterBug⟩
      else
        match hh : written.find? (·.name == n) with
        | none => throw ⟨fileOf g.name, some pos, s!"{g.name}: unknown global {n}", .converterBug⟩
        | some h => visit (g.name :: path) finished h (by
            have he := List.find?_some hh
            simp only [beq_iff_eq] at he
            simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, not_or] at hc
            simp only [List.mem_cons, not_or, he]
            exact ⟨hc.1, hc.2⟩) (List.mem_of_find?_eq_some hh)
    return g :: finished
  termination_by offPath (written.map (·.name)) path
  decreasing_by exact offPath_lt (List.mem_map_of_mem hw) hg

def namedTypes : SurfaceTy → List String
  | .con n args => n :: args.flatMap namedTypes
  | .fn ps r => ps.flatMap namedTypes ++ namedTypes r
  | .tuple ts => ts.flatMap namedTypes
  | .var _ | .hole _ => []

/-- The declarations `types` writes, after the prelude in the table: each field type names declared types of the
table and only its own declaration's parameters. -/
def userTypes (fileOf : String → Option String) (types : List Surface.TypeDef) (aliases : List Surface.AliasDef) :
    Except LoadError {user : List TypeDecl // TableOk (prelude ++ user)} := do
  let names := prelude.map (·.name) ++ types.map (·.name) ++ aliases.map (·.name)
  if let some n := nodup names then throw ⟨none, none, s!"type {n} is declared twice or is built in", .converterBug⟩
  let err (t : Surface.TypeDef) (msg : String) : LoadError := ⟨fileOf t.name, some t.pos, s!"{t.name}: {msg}", .converterBug⟩
  let deps (t : Surface.TypeDef) : List String :=
    (t.variants.flatMap fun (_, fs) => fs.flatMap fun (_, s) => namedTypes s).filter fun n => types.any (·.name == n)
  -- Each type with its index after the prelude: the names are distinct, so it is where `typeIndex` finds the name.
  let rec visit (path : List String) (order : List (Surface.TypeDef × Nat)) (n : String) :
      Except LoadError (List (Surface.TypeDef × Nat)) := do
    match _hf : types.zipIdx.find? (·.1.name == n) with
    | none => return order
    | some (t, k) =>
      if order.any (·.1.name == n) then return order
      if _hp : path.contains n then
        throw (err t s!"refers to itself: {" -> ".intercalate ((path.reverse.dropWhile (· != n)) ++ [n])}")
      else
        let order ← (deps t).foldlM (fun o m => visit (n :: path) o m) order
        return order ++ [(t, k)]
  termination_by offPath (types.map (·.name)) path
  decreasing_by exact offPath_lt (named_of_find _hf) (by simpa using _hp)
  let order ← types.foldlM (fun o t => visit [] o t.name) []
  let shells : List TypeDecl := types.map fun t => { name := t.name, params := t.params, variants := [] }
  have hshells : TableOk (prelude ++ shells) := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · intro v hv f hf
      exact ⟨Ty.within_mono (by simp) _ ((prelude_table d hd v hv f hf).1), (prelude_table d hd v hv f hf).2⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hd
      intro v hv; cases hv
  order.foldlM (init := ⟨shells, hshells⟩) fun ⟨user, hT⟩ (t, k) => do
    let T := prelude ++ user
    if builtinName t.name || ownedByTazuna t.name then throw (err t "this type belongs to Lean")
    if let some p := nodup t.params then throw (err t s!"type parameter {p} is declared twice")
    if let some v := nodup (t.variants.map (·.1)) then throw (err t s!"variant {v} is declared twice")
    -- Gleam's naming rules give each variant its own atom; the canonical order (`Ty.ordered`) rests on it.
    if let some a := nodup (t.variants.map (atomName ·.1)) then
      throw (err t s!"two variants have the Erlang atom {a}")
    let σ := t.params.zipIdx.map fun (p, k) => (p, Ty.param k)
    have hσ : ∀ q : String × Ty, q ∈ σ → q.2.Written T.length t.params.length := fun q hq => by
      obtain ⟨⟨p, k⟩, hk, rfl⟩ := List.mem_map.1 hq
      exact ⟨rfl, by simpa [Ty.paramsBelow] using (List.mem_zipIdx hk).2.1⟩
    let variants : List {a : Alt Ty // ∀ f ∈ a.fields, f.ty.Written T.length t.params.length} ←
        t.variants.mapM fun (v, fields) => do
      if let some l := nodup (fields.filterMap (·.1)) then throw (err t s!"{v} has the label {l} twice")
      let fields ← fields.mapM fun (l, s) => match h : toTy T σ s with
        | .ok ty => pure (⟨{ label := l, ty }, toTy_written hT hσ s h⟩ :
            {f : Field Ty // f.ty.Written T.length t.params.length})
        | .error e => throw (err t e)
      pure (⟨{ name := v, fields := fields.map (·.1) }, fun f hf => by
          obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
          exact f'.2⟩ :
        {a : Alt Ty // ∀ f ∈ a.fields, f.ty.Written T.length t.params.length})
    let d : TypeDecl := { name := t.name, params := t.params, variants := variants.map (·.1) }
    pure ⟨user.set k d, fun d' hd' => by
      have hlen : (prelude ++ user.set k d).length = T.length := by simp [T]
      rw [hlen]
      have hset : prelude ++ user.set k d = (prelude ++ user).set (prelude.length + k) d := by
        rw [List.set_append_right _ _ (by omega)]; simp
      rw [hset] at hd'
      rcases List.mem_or_eq_of_mem_set hd' with hd' | rfl
      · exact hT d' hd'
      · intro v hv f hf
        obtain ⟨v', -, rfl⟩ := List.mem_map.1 hv
        exact v'.2 f hf⟩

def checkAliases (fileOf : String → Option String) (T : List TypeDecl) (aliases : List Surface.AliasDef) :
    Except LoadError Unit :=
  aliases.forM fun a => do
    let err (msg : String) : LoadError := ⟨fileOf a.name, some a.pos, s!"{a.name}: {msg}", .converterBug⟩
    if builtinName a.name || ownedByTazuna a.name then throw (err "this type belongs to Lean")
    if let some p := nodup a.params then throw (err s!"type parameter {p} is declared twice")
    if let some v := (tvarsOf [] a.ty).find? (!a.params.contains ·) then throw (err s!"unbound type variable {v}")
    let body ← match Surface.expandAliases aliases [a.name] a.ty with
      | .ok t => pure t
      | .error e => throw (err e)
    match toTy T (a.params.zipIdx.map fun (p, k) => (p, Ty.param k)) body with
    | .ok _ => pure ()
    | .error e => throw (err e)

def writtenOf (fileOf : String → Option String) (p : Surface.Program) : Except LoadError (List Written) := do
  let fns ← p.functions.mapM fun f => do
    if let some l := nodup (f.params.filterMap (·.1)) then throw ⟨fileOf f.name, some f.pos, s!"{f.name}: label {l} is declared twice", .converterBug⟩
    pure { name := f.name, pos := f.pos, source := .fn f.params f.ret f.body : Written }
  let consts ← p.constants.mapM fun c => do
    if let some t := c.annotation then
      unless (tvarsOf [] t).isEmpty do throw ⟨fileOf c.name, some c.pos, s!"{c.name}: a constant's type has type variables", .converterBug⟩
    pure { name := c.name, pos := c.pos, source := .const c.annotation c.value : Written }
  let all := fns ++ consts
  if let some n := nodup (all.map (·.name)) then throw ⟨none, none, s!"global {n} is defined twice", .converterBug⟩
  return all

def fnSig (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) : Sig :=
  let ty := SurfaceTy.fn (params.map (·.2.2)) ret
  { tvars := tvarsOf [] ty, labels := some (params.map (·.1)), ty }

/-- The signatures of the globals before this one, latest first, by name: the head is at the position the list's tail
counts. A constant whose value failed has none. -/
def priorSig : (prior : List (String × Option Sig)) → String → Option (Fin prior.length × Sig)
  | [], _ => none
  | (m, s) :: rest, n =>
    if m == n then s.map fun sig => (⟨rest.length, by simp⟩, sig)
    else (priorSig rest n).map fun (i, sig) => (⟨i, by simp; omega⟩, sig)

/-- The globals inferred so far: the signatures of all of them, latest first, and either every global or the failures
met. -/
structure Inferred where
  prior : List (String × Option Sig)
  result : Globals prior.length ⊕ List LoadError

/-- Every global inferred, each after the globals it names, so that a constant written without a type has the type
its value has by the time another global names it. -/
def inferGlobals (fileOf : String → Option String) (T : List TypeDecl) (hT : TableOk T)
    (hp : prelude.length ≤ T.length) (ordered : List Written) : Except (List LoadError) ((n : Nat) × Globals n) := do
  let fail (g : Written) (f : Failure) : LoadError := ⟨fileOf g.name, f.pos, s!"{g.name}: {f.message}", f.cause⟩
  let step (acc : Inferred) (g : Written) (sig : Option Sig) (r : Except LoadError (Global acc.prior.length)) :
      Inferred :=
    { prior := (g.name, sig) :: acc.prior
      result := match acc.result, r with
        | .inl gs, .ok x => .inl (gs.snoc x)
        | .inl _, .error e => .inr [e]
        | .inr es, .ok _ => .inr es
        | .inr es, .error e => .inr (es ++ [e]) }
  let final := ordered.foldl (init := ({ prior := [], result := .inl .nil } : Inferred)) fun acc g =>
    -- A constant that failed has no type, so a global naming it is not inferred: its failure would follow from that one.
    let untyped := acc.prior.filterMap fun (n, s) => if s.isNone then some n else none
    if g.refs.any (untyped.contains ·.1) then
      { prior := (g.name, none) :: acc.prior, result := .inr (match acc.result with | .inl _ => [] | .inr es => es) }
    else
      let cx (rigid : List String) : Infer.Cx acc.prior.length :=
        { T, table := hT, prelude := hp, sigs := priorSig acc.prior, rigid }
      match g.source with
      | .fn params ret body =>
        let sig := fnSig params ret
        step acc g (some sig) <| match Infer.function (cx sig.tvars) (params.map (·.2)) ret body with
          | .ok b => .ok { name := g.name, pos := g.pos, sig, body := .fn params ret b }
          | .error f => .error (fail g f)
      | .const annotation value =>
        match Infer.constant (cx []) g.pos annotation value with
        | .ok (v, ty) =>
          let sig : Sig := { tvars := [], labels := none, ty }
          step acc g (some sig) (.ok { name := g.name, pos := g.pos, sig, body := .const ty v })
        | .error f => step acc g none (.error (fail g f))
  match final.result with
  | .inl gs => return ⟨_, gs⟩
  | .inr errors => throw (errors.mergeSort LoadError.before)

/-- The program the IR holds, its declarations by name: Gleam gives top-level declarations no order, so nothing the
engine prints or asks depends on the order the source writes them in. -/
def read (j : Trace.Wire) : Except LoadError Surface.Program :=
  match Surface.readProgram j >>= Surface.Program.expand with
  | .ok p => pure { p with
      types := p.types.mergeSort (·.name ≤ ·.name), aliases := p.aliases.mergeSort (·.name ≤ ·.name),
      functions := p.functions.mergeSort (·.name ≤ ·.name), constants := p.constants.mergeSort (·.name ≤ ·.name) }
  | .error e => throw ⟨none, e.pos, match e.global with | some g => s!"{g}: {e.message}" | none => e.message, .converterBug⟩

def models (j : Trace.Wire) : Except LoadError (List String) := do
  let p ← read j
  let module := moduleOf p.root
  return p.functions.filterMap fun f =>
    match f.params, f.ret with
    | [], .con "tazuna.Model" [] => if moduleOf f.name == module then (f.name.splitOn ".").getLast? else none
    | _, _ => none

structure Prepared where
  T : List TypeDecl
  c : LoadContext

def one {α : Type} (e : Except LoadError α) : Except (List LoadError) α := e.mapError ([·])

def LoadState.empty {T : List TypeDecl} : LoadState T Defs.nil := { G := [], defs := .nil, pre := .refl, done := [], content := (), names := () }

/-- Elaborates every global at its own type variables and keeps only the errors, so a global no root reaches is
checked too; the root's elaboration (`elabRoot`) starts again from the empty state. -/
def checkGlobals (T : List TypeDecl) (c : LoadContext) : Except (List LoadError) Unit := do
  let (_, errors) := (List.finRange c.n).foldl (init := ((LoadState.empty : LoadState T Defs.nil), ([] : List LoadError)))
    fun (st, errors) i =>
      let g := c.globals.get i i.isLt
      match demand c i i.isLt (g.sig.tvars.zipIdx.map fun (_, k) => Ty.param k) st with
      | .ok ⟨st', _⟩ => (st', errors)
      | .error e => (st, if errors.any e.same then errors else errors ++ [e])
  unless errors.isEmpty do throw (errors.mergeSort LoadError.before)

def prepare (p : Surface.Program) (root : String) : Except (List LoadError) Prepared := do
  let fileOf (g : String) := p.sources.lookup (moduleOf g)
  let ⟨user, hT⟩ ← one <| userTypes fileOf p.types p.aliases
  let T := prelude ++ user
  one <| checkAliases fileOf T p.aliases
  let written ← one <| writtenOf fileOf p
  let ordered ← one <| order fileOf written
  let ⟨n, globals⟩ ← inferGlobals fileOf T hT (by simp [T]) ordered
  let c : LoadContext := { sources := p.sources, n, globals }
  unless (globals.find root).isSome do throw [⟨none, none, s!"root {root} is not defined", .converterBug⟩]
  checkGlobals T c
  return ⟨T, c⟩

def elabRoot (pr : Prepared) {G0 : List Ty} {base : Defs G0} (st : LoadState pr.T base) (name : String) (rootTy : Ty) :
    Except LoadError ((st' : LoadState pr.T base) × Var st'.G rootTy) := do
  let some i := pr.c.globals.find name | throw ⟨none, none, s!"root {name} is not defined", .converterBug⟩
  let root := pr.c.globals.get i i.isLt
  unless root.sig.tvars.isEmpty && root.sig.labels.isSome do
    throw ⟨pr.c.file root.name, some root.pos, s!"root {root.name} must be a function without type variables", .converterBug⟩
  let ⟨st, t, v⟩ ← demand pr.c i i.isLt [] st
  match Ty.same t rootTy with
  | some ⟨h⟩ => pure ⟨st, h ▸ v⟩
  | none =>
    let shown := do pure (← showTy pr.T t, ← showTy pr.T rootTy)
    let (got, want) ← shown.mapError fun f => ⟨pr.c.file root.name, f.pos, f.message, f.cause⟩
    throw ⟨pr.c.file root.name, some root.pos, s!"root {root.name} has type {got}; it must be {want}", .converterBug⟩

def loadRoot (rootTy : Ty) (p : Surface.Program) : Except (List LoadError) (Program rootTy) := do
  let pr ← prepare p p.root
  let ⟨st, v⟩ ← one <| elabRoot pr LoadState.empty p.root rootTy
  return { types := pr.T, globals := st.G, defs := st.defs, names := st.names, root := v }

structure SpecLoad where
  pr : Prepared
  st : LoadState pr.T Defs.nil
  root : Var st.G (.fn [] Ty.spec)
  module : String

def SpecLoad.program (s : SpecLoad) : Program (.fn [] Ty.spec) :=
  { types := s.pr.T, globals := s.st.G, defs := s.st.defs, names := s.st.names, root := s.root }

def loadSpec (j : Trace.Wire) : Except (List LoadError) SpecLoad := do
  let p ← one <| read j
  let module := moduleOf p.root
  let pr ← prepare p (module ++ ".spec")
  let ⟨st, v⟩ ← one <| elabRoot pr LoadState.empty (module ++ ".spec") _
  return ⟨pr, st, v, module⟩

def load (j : Trace.Wire) : Except (List LoadError) (Program (.fn [] Ty.spec)) := (loadSpec j).map (·.program)

abbrev modelRoot : Ty := .fn [] (.tuple [Ty.spec, .dsl .model []])

def pairBody {G : List Ty} (s : Var G (.fn [] Ty.spec)) (m : Var G (.fn [] (.dsl .model []))) : Expr G [] modelRoot :=
  .lam (.tuple (.cons (.call (.global s) .nil) (.cons (.call (.global m) .nil) .nil)))

def withModel (p : Program (.fn [] Ty.spec)) {G : List Ty} {d : Defs G} (pre : Defs.Prefix p.defs d)
    (names : GlobalTable String G) (m : Var G (.fn [] (.dsl .model []))) : Program modelRoot :=
  { types := p.types, globals := modelRoot :: G, defs := .snoc d modelRoot (pairBody (p.root.liftPre pre) m),
    names := ("the spec and its model", names),
    root := .here }

def loadModel (j : Trace.Wire) (name : String) :
    Except (List LoadError) (Program (.fn [] Ty.spec) × Program modelRoot) := do
  let s ← loadSpec j
  let st0 : LoadState s.pr.T s.st.defs := { G := s.st.G, defs := s.st.defs, pre := .refl, done := s.st.done, content := s.st.content, names := s.st.names }
  let ⟨st, m⟩ ← one <| elabRoot s.pr st0
    (s.module ++ "." ++ name) (.fn [] (.dsl .model []))
  return (s.program, withModel s.program st.pre st.names m)

end Tazuna.Ir.Load
