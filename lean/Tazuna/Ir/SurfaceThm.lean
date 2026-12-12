import Tazuna.Ir.Surface
import Tazuna.Wire.Thm

/-! Reading is the inverse of printing: a program's printed value reads back as the program
(`readProgram_toWire`), and a value that reads as a program is that program's printed value (`readProgram_unique`),
so no other IR value reads as the same program. -/

namespace Tazuna.Ir.Surface

open Trace (Wire KeysAscend canonicalAll_iff)

attribute [local simp] field? List.lookup get opt str optStr nat arr items readAt getStr? getNat? withPos optKv
  SurfaceTy.optKv At.toWire Below.get Below.opt Below.arr strs topLevel inGlobal readGlobal Except.mapError
  bind Except.bind pure Except.pure fail Except.map Functor.map

mutual
theorem readTy_toWire : (t : SurfaceTy) → readTy t.toWire = .ok t
  | .con n args => by
    rw [readTy]; simp [SurfaceTy.toWire, readTys_toWires args]
  | .fn ps r => by
    rw [readTy]; simp [SurfaceTy.toWire, readTys_toWires ps, readTy_toWire r]
  | .tuple ts => by
    rw [readTy]; simp [SurfaceTy.toWire, readTys_toWires ts]
  | .var n => by rw [readTy]; simp [SurfaceTy.toWire]
  | .hole h => by rw [readTy]; simp [SurfaceTy.toWire]
theorem readTys_toWires : (ts : List SurfaceTy) → (SurfaceTy.toWires ts).mapM readTy = .ok ts
  | [] => rfl
  | t :: ts => by simp [SurfaceTy.toWires, List.mapM_cons, readTy_toWire t, readTys_toWires ts]
end

mutual
theorem readPat_toWire : (p : Pat) → readPat p.toWire = .ok p
  | .mk pos node => by
    rw [readPat]
    cases node with
    | tuple items => simp [Pat.toWire, readPats_toWires items]
    | ctor type variant args spread => simp [Pat.toWire, readPatArgs_toWires args]
    | as p n => simp [Pat.toWire, readPat_toWire p]
    | _ => simp [Pat.toWire]
theorem readPats_toWires : (ps : List Pat) → (Pat.toWires ps).mapM readPat = .ok ps
  | [] => rfl
  | p :: ps => by simp [Pat.toWires, List.mapM_cons, readPat_toWire p, readPats_toWires ps]
theorem readPatArgs_toWires : (as : List PatArg) → (PatArg.toWires as).mapM readPatArg = .ok as
  | [] => rfl
  | .pattern l p :: as => by
    rw [PatArg.toWires, List.mapM_cons, readPatArg]
    cases l <;> simp [readPat_toWire p, readPatArgs_toWires as]
  | .shorthand pos l :: as => by
    rw [PatArg.toWires, List.mapM_cons, readPatArg]
    simp [readPatArgs_toWires as]
end

theorem readUsePats_toWire : (ps : List (Pat × Option SurfaceTy)) → ps.mapM (readUsePat ∘ usePatToWire) = .ok ps
  | [] => rfl
  | (p, ann) :: ps => by
    cases ann <;> simp [List.mapM_cons, usePatToWire, readUsePat, optTy, readPat_toWire p, readTy_toWire,
      readUsePats_toWire ps]

theorem readAlternatives_toWire : (alts : List (List Pat)) → alts.mapM (readAlternative ∘ altToWire) = .ok alts
  | [] => rfl
  | ps :: alts => by
    simp [List.mapM_cons, altToWire, readAlternative, readPats_toWires ps, readAlternatives_toWire alts]

mutual
theorem readExpr_toWire : (e : Expr) → readExpr e.toWire = .ok e
  | .mk pos node => by
    rw [readExpr]
    cases node with
    | ctor type variant args => simp [Expr.toWire, readArgs_toWires args]
    | field r l => simp [Expr.toWire, readExpr_toWire r]
    | index t k => simp [Expr.toWire, readExpr_toWire t]
    | update type variant r fs => simp [Expr.toWire, readExpr_toWire r, readArgs_toWires fs]
    | call f args => simp [Expr.toWire, readExpr_toWire f, readArgs_toWires args]
    | capture l f before after =>
      cases l <;> simp [Expr.toWire, readExpr_toWire f, readArgs_toWires before, readArgs_toWires after]
    | pipe l r => simp [Expr.toWire, readExpr_toWire l, readExpr_toWire r]
    | lam ps ret body =>
      cases ret <;> simp [Expr.toWire, optTy, readTy_toWire, readParams_toWires ps, readExpr_toWire body]
    | block stmts => simp [Expr.toWire, readStmts_toWires stmts]
    | case ss cs => simp [Expr.toWire, readExprs_toWires ss, readClauses_toWires cs]
    | list items => simp [Expr.toWire, readExprs_toWires items]
    | tuple items => simp [Expr.toWire, readExprs_toWires items]
    | bin op l r => simp [Expr.toWire, readExpr_toWire l, readExpr_toWire r, op2, Op2.ofText_text]
    | un op a => simp [Expr.toWire, readExpr_toWire a, op1, Op1.ofText_text]
    | _ => simp [Expr.toWire]
theorem readExprs_toWires : (es : List Expr) → (Expr.toWires es).mapM readExpr = .ok es
  | [] => rfl
  | e :: es => by simp [Expr.toWires, List.mapM_cons, readExpr_toWire e, readExprs_toWires es]
theorem readArgs_toWires : (as : List Arg) → (Arg.toWires as).mapM readArg = .ok as
  | [] => rfl
  | .value l v :: as => by
    rw [Arg.toWires, List.mapM_cons, readArg]
    cases l <;> simp [readExpr_toWire v, readArgs_toWires as]
  | .shorthand pos l :: as => by
    rw [Arg.toWires, List.mapM_cons, readArg]
    simp [readArgs_toWires as]
theorem readParams_toWires : (ps : List Param) → (Param.toWires ps).mapM readParam = .ok ps
  | [] => rfl
  | .mk n ann :: ps => by
    cases ann <;> simp [Param.toWires, List.mapM_cons, readParam, optTy, readTy_toWire, readParams_toWires ps]
theorem readStmts_toWires : (ss : List Stmt) → (Stmt.toWires ss).mapM readStmt = .ok ss
  | [] => rfl
  | .let_ pos p ann v :: ss => by
    rw [Stmt.toWires, List.mapM_cons, readStmt]
    cases ann <;> simp [optTy, readTy_toWire, readPat_toWire p, readExpr_toWire v, readStmts_toWires ss]
  | .use pos ps c :: ss => by
    rw [Stmt.toWires, List.mapM_cons, readStmt]
    simp [readUsePats_toWire ps, readExpr_toWire c, readStmts_toWires ss]
  | .expr v :: ss => by
    rw [Stmt.toWires, List.mapM_cons, readStmt]
    simp [readExpr_toWire v, readStmts_toWires ss]
theorem readClauses_toWires : (cs : List Clause) → (Clause.toWires cs).mapM readClause = .ok cs
  | [] => rfl
  | .mk alts g b :: cs => by
    cases g <;> simp only [Clause.toWires, List.mapM_cons] <;> rw [readClause] <;>
      simp [readAlternatives_toWire alts, readExpr_toWire, readClauses_toWires cs]
end

theorem readStrs (what : String) : (xs : List String) → xs.mapM (strItem what ∘ Wire.str) = .ok xs
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, strItem, readStrs what xs]

theorem readFields_toWire : (fs : List (Option String × SurfaceTy)) → fs.mapM (readField ∘ fieldToWire) = .ok fs
  | [] => rfl
  | (l, ty) :: fs => by
    cases l <;> simp [List.mapM_cons, fieldToWire, readField, readTy_toWire, readFields_toWire fs]

theorem readVariants_toWire : (vs : List (String × List (Option String × SurfaceTy))) →
    vs.mapM (readVariant ∘ variantToWire) = .ok vs
  | [] => rfl
  | (n, fs) :: vs => by
    simp [List.mapM_cons, variantToWire, readVariant, readFields_toWire fs, readVariants_toWire vs]

theorem readFunParams_toWire : (ps : List (Option String × String × SurfaceTy)) →
    ps.mapM (readFunParam ∘ funParamToWire) = .ok ps
  | [] => rfl
  | (l, n, ty) :: ps => by
    cases l <;> simp [List.mapM_cons, funParamToWire, readFunParam, readTy_toWire, readFunParams_toWire ps]

theorem readAlias_toWire (a : AliasDef) : readAlias a.toWire = .ok a := by
  simp [readAlias, AliasDef.toWire, readStrs, readTy_toWire]

theorem readTypeDef_toWire (t : TypeDef) : readTypeDef t.toWire = .ok t := by
  simp [readTypeDef, TypeDef.toWire, readStrs, readVariants_toWire]

theorem readFunDef_toWire (f : FunDef) : readFunDef f.toWire = .ok f := by
  simp [readFunDef, FunDef.toWire, readFunParams_toWire, readTy_toWire, readExpr_toWire]

theorem readConstDef_toWire (c : ConstDef) : readConstDef c.toWire = .ok c := by
  obtain ⟨name, ann, v, pos⟩ := c
  cases ann <;> simp [readConstDef, ConstDef.toWire, optTy, readTy_toWire, readExpr_toWire]

theorem readAll {α : Type} (read : Wire → Except ReadError α) (print : α → Wire) (h : ∀ a, read (print a) = .ok a) :
    (xs : List α) → xs.mapM (read ∘ print) = .ok xs
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, h x, readAll read print h xs]

theorem readModule_toWire (m : Module) : readModule m.toWire = .ok m := by
  simp [readModule, Module.toWire, readAll readAlias AliasDef.toWire readAlias_toWire,
    readAll readTypeDef TypeDef.toWire readTypeDef_toWire, readAll readFunDef FunDef.toWire readFunDef_toWire,
    readAll readConstDef ConstDef.toWire readConstDef_toWire]

theorem parse_toWire (p : Program) : parse p.toWire = .ok p := by
  simp [parse, Program.toWire, readAll readModule Module.toWire readModule_toWire]

theorem readProgram_toWire (p : Program) : readProgram p.toWire = .ok p := by
  simp [readProgram, parse_toWire]

theorem toWire_of_readProgram {w : Wire} {p : Program} (h : readProgram w = .ok p) : p.toWire = w := by
  simp only [readProgram, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p' _
    by_cases e : p'.toWire = w
    · simp [e, pure, Except.pure] at h; subst h; exact e
    · simp [e, throw, throwThe, MonadExceptOf.throw] at h

/-- A value that reads as a program is that program's printed value: no other value reads as the same program. -/
theorem readProgram_unique {w : Wire} {p : Program} (h : readProgram w = .ok p) : p.toWire = w :=
  toWire_of_readProgram h

section
attribute [local simp] Wire.Canonical Wire.CanonicalKvs Wire.CanonicalAll KeysAscend At.toWire optKv SurfaceTy.optKv

theorem canonicalAll_map {α : Type} (f : α → Wire) (xs : List α) (h : ∀ x ∈ xs, (f x).Canonical) :
    Wire.CanonicalAll (xs.map f) :=
  (canonicalAll_iff _).2 fun w hw => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw; exact h x hx

mutual
theorem SurfaceTy.toWire_canonical : (t : SurfaceTy) → t.toWire.Canonical
  | .con n args => by simp [SurfaceTy.toWire, SurfaceTy.toWires_canonical args]
  | .fn ps r => by simp [SurfaceTy.toWire, SurfaceTy.toWires_canonical ps, SurfaceTy.toWire_canonical r]
  | .tuple ts => by simp [SurfaceTy.toWire, SurfaceTy.toWires_canonical ts]
  | .var n => by simp [SurfaceTy.toWire]
  | .hole h => by simp [SurfaceTy.toWire]
theorem SurfaceTy.toWires_canonical : (ts : List SurfaceTy) → Wire.CanonicalAll (SurfaceTy.toWires ts)
  | [] => trivial
  | t :: ts => ⟨SurfaceTy.toWire_canonical t, SurfaceTy.toWires_canonical ts⟩
end

mutual
theorem Pat.toWire_canonical : (p : Pat) → p.toWire.Canonical
  | .mk pos node => by
    cases node with
    | tuple items => simp [Pat.toWire, Pat.toWires_canonical items]
    | ctor type variant args spread => simp [Pat.toWire, PatArg.toWires_canonical args]
    | as p n => simp [Pat.toWire, Pat.toWire_canonical p]
    | _ => simp [Pat.toWire]
theorem Pat.toWires_canonical : (ps : List Pat) → Wire.CanonicalAll (Pat.toWires ps)
  | [] => trivial
  | p :: ps => ⟨Pat.toWire_canonical p, Pat.toWires_canonical ps⟩
theorem PatArg.toWires_canonical : (as : List PatArg) → Wire.CanonicalAll (PatArg.toWires as)
  | [] => trivial
  | .pattern l p :: as => by
    cases l <;> simp [PatArg.toWires, Pat.toWire_canonical p, PatArg.toWires_canonical as]
  | .shorthand pos l :: as => by simp [PatArg.toWires, PatArg.toWires_canonical as]
end

mutual
theorem Expr.toWire_canonical : (e : Expr) → e.toWire.Canonical
  | .mk pos node => by
    cases node with
    | ctor type variant args => simp [Expr.toWire, Arg.toWires_canonical args]
    | field r l => simp [Expr.toWire, Expr.toWire_canonical r]
    | index t k => simp [Expr.toWire, Expr.toWire_canonical t]
    | update type variant r fs => simp [Expr.toWire, Expr.toWire_canonical r, Arg.toWires_canonical fs]
    | call f args => simp [Expr.toWire, Expr.toWire_canonical f, Arg.toWires_canonical args]
    | capture l f before after =>
      cases l <;> simp [Expr.toWire, Expr.toWire_canonical f, Arg.toWires_canonical before,
        Arg.toWires_canonical after]
    | pipe l r => simp [Expr.toWire, Expr.toWire_canonical l, Expr.toWire_canonical r]
    | lam ps ret body =>
      cases ret <;> simp [Expr.toWire, SurfaceTy.toWire_canonical, Param.toWires_canonical ps,
        Expr.toWire_canonical body]
    | block stmts => simp [Expr.toWire, Stmt.toWires_canonical stmts]
    | case ss cs => simp [Expr.toWire, Expr.toWires_canonical ss, Clause.toWires_canonical cs]
    | list items => simp [Expr.toWire, Expr.toWires_canonical items]
    | tuple items => simp [Expr.toWire, Expr.toWires_canonical items]
    | bin op l r => simp [Expr.toWire, Expr.toWire_canonical l, Expr.toWire_canonical r]
    | un op a => simp [Expr.toWire, Expr.toWire_canonical a]
    | _ => simp [Expr.toWire]
theorem Expr.toWires_canonical : (es : List Expr) → Wire.CanonicalAll (Expr.toWires es)
  | [] => trivial
  | e :: es => ⟨Expr.toWire_canonical e, Expr.toWires_canonical es⟩
theorem Arg.toWires_canonical : (as : List Arg) → Wire.CanonicalAll (Arg.toWires as)
  | [] => trivial
  | .value l v :: as => by
    cases l <;> simp [Arg.toWires, Expr.toWire_canonical v, Arg.toWires_canonical as]
  | .shorthand pos l :: as => by simp [Arg.toWires, Arg.toWires_canonical as]
theorem Param.toWires_canonical : (ps : List Param) → Wire.CanonicalAll (Param.toWires ps)
  | [] => trivial
  | .mk n ann :: ps => by
    cases ann <;> simp [Param.toWires, SurfaceTy.toWire_canonical, Param.toWires_canonical ps]
theorem Stmt.toWires_canonical : (ss : List Stmt) → Wire.CanonicalAll (Stmt.toWires ss)
  | [] => trivial
  | .let_ pos p ann v :: ss => by
    cases ann <;> simp [Stmt.toWires, SurfaceTy.toWire_canonical, Pat.toWire_canonical p,
      Expr.toWire_canonical v, Stmt.toWires_canonical ss]
  | .use pos ps c :: ss => by
    have hp : Wire.CanonicalAll (ps.map usePatToWire) := canonicalAll_map _ _ fun ⟨p, ann⟩ _ => by
      cases ann <;> simp [usePatToWire, SurfaceTy.toWire_canonical, Pat.toWire_canonical p]
    simp [Stmt.toWires, hp, Expr.toWire_canonical c, Stmt.toWires_canonical ss]
  | .expr v :: ss => by simp [Stmt.toWires, Expr.toWire_canonical v, Stmt.toWires_canonical ss]
theorem Clause.toWires_canonical : (cs : List Clause) → Wire.CanonicalAll (Clause.toWires cs)
  | [] => trivial
  | .mk alts g b :: cs => by
    have hb := Expr.toWire_canonical b
    have ha : Wire.CanonicalAll (alts.map altToWire) :=
      canonicalAll_map _ _ fun ps _ => by simp [altToWire, Pat.toWires_canonical ps]
    cases g <;> simp [Clause.toWires, hb, ha, Expr.toWire_canonical, Clause.toWires_canonical cs]
end

theorem strs_canonical (xs : List String) : Wire.CanonicalAll (xs.map Wire.str) :=
  canonicalAll_map _ _ fun _ _ => trivial

theorem Module.toWire_canonical (p : Module) : p.toWire.Canonical := by
  have ha : Wire.CanonicalAll (p.aliases.map AliasDef.toWire) := canonicalAll_map _ _ fun a _ => by
    simp [AliasDef.toWire, SurfaceTy.toWire_canonical, strs_canonical]
  have hfields (fs : List (Option String × SurfaceTy)) : Wire.CanonicalAll (fs.map fieldToWire) :=
    canonicalAll_map _ _ fun ⟨l, ty⟩ _ => by cases l <;> simp [fieldToWire, SurfaceTy.toWire_canonical]
  have ht : Wire.CanonicalAll (p.types.map TypeDef.toWire) := canonicalAll_map _ _ fun t _ => by
    have hv : Wire.CanonicalAll (t.variants.map variantToWire) := canonicalAll_map _ _ fun ⟨n, fs⟩ _ => by
      simp [variantToWire, hfields fs]
    simp [TypeDef.toWire, hv, strs_canonical]
  have hf : Wire.CanonicalAll (p.functions.map FunDef.toWire) := canonicalAll_map _ _ fun f _ => by
    have hp : Wire.CanonicalAll (f.params.map funParamToWire) := canonicalAll_map _ _ fun ⟨l, n, ty⟩ _ => by
      cases l <;> simp [funParamToWire, SurfaceTy.toWire_canonical]
    simp [FunDef.toWire, hp, Expr.toWire_canonical, SurfaceTy.toWire_canonical]
  have hc : Wire.CanonicalAll (p.constants.map ConstDef.toWire) := canonicalAll_map _ _ fun c _ => by
    obtain ⟨name, ann, v, pos⟩ := c
    cases ann <;> simp [ConstDef.toWire, SurfaceTy.toWire_canonical, Expr.toWire_canonical]
  simp [Module.toWire, ha, ht, hf, hc]

theorem Program.toWire_canonical (p : Program) : p.toWire.Canonical := by
  have hm : Wire.CanonicalAll (p.modules.map Module.toWire) := canonicalAll_map _ _ fun m _ => m.toWire_canonical
  simp [Program.toWire, hm]

end

/-- A program reads back from the text of its printed value, as the engine reads an IR file. -/
theorem readProgram_print (p : Program) :
    Wire.parse p.toWire.print = .ok p.toWire ∧ readProgram p.toWire = .ok p :=
  ⟨Wire.parse_print _ p.toWire_canonical, readProgram_toWire p⟩

/-- Two IR values that read as programs print the same text only if they are the same program, so the answer cache's
key, which hashes that text, never keys two programs. -/
theorem readProgram_print_inj {j j' : Wire} {p p' : Program} (h : readProgram j = .ok p)
    (h' : readProgram j' = .ok p') (e : j.print = j'.print) : p = p' := by
  rw [← toWire_of_readProgram h, ← toWire_of_readProgram h'] at e
  have hw : p.toWire = p'.toWire := by
    have := Wire.parse_print _ p.toWire_canonical
    rw [e, Wire.parse_print _ p'.toWire_canonical] at this
    exact (Except.ok.inj this).symm
  have := readProgram_toWire p
  rw [hw, readProgram_toWire] at this
  exact (Except.ok.inj this).symm

end Tazuna.Ir.Surface
