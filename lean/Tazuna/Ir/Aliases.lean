import Tazuna.Ir.Surface

/-! Type aliases replaced by the types they name, in every type a program writes, so that inference meets no alias.
The reader keeps types as written; this runs after it. -/

namespace Tazuna.Ir.Surface

-- A type variable the substitution does not bind stays itself.
set_option linter.tazuna.silentDefault false in
def substVars (by_ : List (String × SurfaceTy)) : SurfaceTy → SurfaceTy
  | .var n => (by_.lookup n).getD (.var n)
  | .con n args => .con n (args.attach.map fun ⟨a, _⟩ => substVars by_ a)
  | .fn ps r => .fn (ps.attach.map fun ⟨p, _⟩ => substVars by_ p) (substVars by_ r)
  | .tuple ts => .tuple (ts.attach.map fun ⟨t, _⟩ => substVars by_ t)
  | .hole h => .hole h

/-- The aliases no name in `visiting` names: expanding one adds its name, so the count bounds the expansions. -/
def unvisited (aliases : List AliasDef) (visiting : List String) : Nat :=
  (aliases.filter fun a => !visiting.contains a.name).length

theorem unvisited_lt {aliases : List AliasDef} {visiting : List String} {a : AliasDef} (ha : a ∈ aliases)
    (hv : visiting.contains a.name = false) : unvisited aliases (a.name :: visiting) < unvisited aliases visiting := by
  unfold unvisited
  apply List.length_filter_lt_length_filter_of_le
  · intro x _ hx; simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at hx ⊢; exact hx.2
  · exact ⟨a, ha, by simpa using hv, by simp⟩
where
  List.length_filter_lt_length_filter_of_le {α : Type} {l : List α} {p q : α → Bool}
      (hle : ∀ x ∈ l, q x = true → p x = true) (hex : ∃ x ∈ l, p x = true ∧ q x = false) :
      (l.filter q).length < (l.filter p).length := by
    induction l with
    | nil => obtain ⟨x, hx, -⟩ := hex; simp at hx
    | cons y l ih =>
      have hle' : ∀ x ∈ l, q x = true → p x = true := fun x hx => hle x (List.mem_cons_of_mem _ hx)
      have hmono : (l.filter q).length ≤ (l.filter p).length := by
        clear ih hex hle; induction l with
        | nil => simp
        | cons z l ih' =>
          have := hle' z (by simp)
          simp only [List.filter_cons]
          by_cases hz : q z = true
          · simp [hz, this]; exact ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx)
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
            · simp; have := ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx); omega
            · exact ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx)
      obtain ⟨x, hx, hpx, hqx⟩ := hex
      simp only [List.filter_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [hpx, hqx]; omega
      · have := ih hle' ⟨x, hx, hpx, hqx⟩
        by_cases hy : q y = true
        · simp [hy, hle y (by simp) hy]; omega
        · simp only [hy, Bool.false_eq_true, ↓reduceIte]; split <;> simp <;> omega

def expandAliases (aliases : List AliasDef) (visiting : List String) : SurfaceTy → Except String SurfaceTy
  | .con n args => do
    let args ← args.attach.mapM fun ⟨a, _⟩ => expandAliases aliases visiting a
    match h : aliases.find? (·.name == n) with
    | none => pure (.con n args)
    | some a =>
      if hv : visiting.contains n then throw s!"type alias {n} refers to itself"
      else do
        unless a.params.length == args.length do
          throw s!"type alias {n} takes {a.params.length} arguments, given {args.length}"
        have : unvisited aliases (n :: visiting) < unvisited aliases visiting := by
          have ha := List.mem_of_find?_eq_some h
          have hn : a.name = n := by simpa using List.find?_some h
          subst hn; exact unvisited_lt ha (by simpa using hv)
        expandAliases aliases (n :: visiting) (substVars (a.params.zip args) a.ty)
  | .fn ps r => do
    let ps ← ps.attach.mapM fun ⟨p, _⟩ => expandAliases aliases visiting p
    return .fn ps (← expandAliases aliases visiting r)
  | .tuple ts => return .tuple (← ts.attach.mapM fun ⟨t, _⟩ => expandAliases aliases visiting t)
  | t => pure t
termination_by t => (unvisited aliases visiting, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp_all; first | omega | (have := List.sizeOf_lt_of_mem ‹_›; omega))

section
variable (aliases : List AliasDef)

def expandTy (t : SurfaceTy) : ReadM SurfaceTy := (expandAliases aliases [] t).mapError ((none, ·))

def expandOpt : Option SurfaceTy → ReadM (Option SurfaceTy)
  | some t => some <$> expandTy aliases t
  | none => pure none

mutual
def expandExpr : Expr → ReadM Expr
  | .mk pos node => withPos pos do
    let node ← match node with
      | .lam ps ret b => pure (.lam (← expandParams ps) (← expandOpt aliases ret) (← expandExpr b))
      | .ctor t v as => pure (.ctor t v (← expandArgs as))
      | .field r l => pure (.field (← expandExpr r) l)
      | .index e k => pure (.index (← expandExpr e) k)
      | .update t v r fs => pure (.update t v (← expandExpr r) (← expandArgs fs))
      | .call f as => pure (.call (← expandExpr f) (← expandArgs as))
      | .capture l f bs as => pure (.capture l (← expandExpr f) (← expandArgs bs) (← expandArgs as))
      | .pipe l r => pure (.pipe (← expandExpr l) (← expandExpr r))
      | .block ss => pure (.block (← expandStmts ss))
      | .case ss cs => pure (.case (← expandExprs ss) (← expandClauses cs))
      | .list es => pure (.list (← expandExprs es))
      | .tuple es => pure (.tuple (← expandExprs es))
      | .bin op l r => pure (.bin op (← expandExpr l) (← expandExpr r))
      | .un op e => pure (.un op (← expandExpr e))
      | n@(.int _) | n@(.str _) | n@(.var _) | n@(.ref _) => pure n
    pure (.mk pos node)
def expandExprs : List Expr → ReadM (List Expr)
  | [] => pure []
  | e :: es => return (← expandExpr e) :: (← expandExprs es)
def expandArgs : List Arg → ReadM (List Arg)
  | [] => pure []
  | .value l v :: as => return .value l (← expandExpr v) :: (← expandArgs as)
  | a@(.shorthand ..) :: as => return a :: (← expandArgs as)
def expandParams : List Param → ReadM (List Param)
  | [] => pure []
  | .mk n ann :: ps => return .mk n (← expandOpt aliases ann) :: (← expandParams ps)
def expandStmts : List Stmt → ReadM (List Stmt)
  | [] => pure []
  | .let_ pos p ann v :: ss => return (← withPos pos do
      pure (.let_ pos p (← expandOpt aliases ann) (← expandExpr v))) :: (← expandStmts ss)
  | .use pos ps c :: ss => return (← withPos pos do
      pure (.use pos (← ps.mapM fun (p, ann) => return (p, ← expandOpt aliases ann)) (← expandExpr c)))
      :: (← expandStmts ss)
  | .expr v :: ss => return .expr (← expandExpr v) :: (← expandStmts ss)
def expandClauses : List Clause → ReadM (List Clause)
  | [] => pure []
  | .mk alts none b :: cs => return .mk alts none (← expandExpr b) :: (← expandClauses cs)
  | .mk alts (some g) b :: cs => return .mk alts (some (← expandExpr g)) (← expandExpr b) :: (← expandClauses cs)
end

end

/-- The program with every alias it or `owned` declares replaced by the type the alias names. -/
def Program.expand (p : Program) : Except ReadError Program := do
  let visible := p.modules.flatMap (·.aliases)
  let modules ← p.modules.mapM fun m => do
    let types ← m.types.mapM fun t => inGlobal t.name <| withPos t.pos do
      return { t with variants := ← t.variants.mapM fun (n, fs) => do
        return (n, ← fs.mapM fun (l, ty) => return (l, ← expandTy visible ty)) }
    let functions ← m.functions.mapM fun f => inGlobal f.name <| withPos f.pos do
      return { f with
        params := ← f.params.mapM fun (l, n, ty) => return (l, n, ← expandTy visible ty)
        ret := ← expandTy visible f.ret
        body := ← expandExpr visible f.body }
    let constants ← m.constants.mapM fun c => inGlobal c.name <| withPos c.pos do
      return { c with annotation := ← expandOpt visible c.annotation, value := ← expandExpr visible c.value }
    return { m with types, functions, constants }
  return { modules }

end Tazuna.Ir.Surface
