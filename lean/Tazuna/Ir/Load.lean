import Tazuna.Ir.Link

/-! Loading: the IR of the modules to a program, with the spec and the models its root module defines, or what refuses it. -/

namespace Tazuna.Ir.Load

variable {W : NodeRef → Prop} {T : TypeTable}

open Surface (SurfaceTy)
open Elab

abbrev Ref (W : NodeRef → Prop) := String × RefIn W

mutual
def refs : Surface.Expr (RefIn W) → List (Ref W)
  | .mk pos node => refsNode pos node
def refsNode (pos : RefIn W) : Surface.Node (RefIn W) → List (Ref W)
  | .int _ | .str _ | .var _ => []
  | .ref n => [(n, pos)]
  | .ctor _ _ as => refsArgs as
  | .field e _ | .index e _ | .un _ e => refs e
  | .update _ _ e fs => refs e ++ refsFieldUpdates fs
  | .call f as => refs f ++ refsArgs as
  | .capture _ f bs as => refs f ++ refsArgs bs ++ refsArgs as
  | .pipe l r | .bin _ l r => refs l ++ refs r
  | .lam _ _ b => refs b
  | .block stmts => refsStmts stmts
  | .case ss cs => refsList ss ++ refsClauses cs
  | .list es | .tuple es => refsList es
def refsList : List (Surface.Expr (RefIn W)) → List (Ref W)
  | [] => []
  | e :: es => refs e ++ refsList es
def refsArgs : List (Surface.Arg (RefIn W)) → List (Ref W)
  | [] => []
  | .value _ v :: as => refs v ++ refsArgs as
  | .shorthand .. :: as => refsArgs as
def refsFieldUpdates : List (Surface.FieldUpdate (RefIn W)) → List (Ref W)
  | [] => []
  | .mk _ (some v) :: fs => refs v ++ refsFieldUpdates fs
  | .mk _ none :: fs => refsFieldUpdates fs
def refsStmts : List (Surface.Stmt (RefIn W)) → List (Ref W)
  | [] => []
  | .let_ _ _ _ v :: ss | .expr v :: ss => refs v ++ refsStmts ss
  | .use _ _ c :: ss => refs c ++ refsStmts ss
def refsClauses : List (Surface.Clause (RefIn W)) → List (Ref W)
  | [] => []
  | .mk _ none b :: cs => refs b ++ refsClauses cs
  | .mk _ (some g) b :: cs => refs g ++ refs b ++ refsClauses cs
end

def Written.refs (g : Written W) : List (Ref W) :=
  (match g.source with
    | .fn _ _ b => Load.refs b
    | .const _ v => Load.refs v).filter fun (n, _) => (Prim.byName? n).isNone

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

def order (written : List (Written W)) : Except (LoadError W) (List (Written W)) := do
  let finished ← written.attach.foldlM (fun finished ⟨g, hw⟩ => visit [] finished g (by simp) hw) []
  return finished.reverse
where
  visit (path : List String) (finished : List (Written W)) (g : Written W) (hg : g.name ∉ path) (hw : g ∈ written) :
      Except (LoadError W) (List (Written W)) := do
    if finished.any (·.name == g.name) then return finished
    let finished ← g.refs.foldlM (init := finished) fun finished (n, pos) =>
      if hc : n == g.name || path.contains n then
        let cycle := (path.reverse.dropWhile (· != n)) ++ [g.name, n]
        throw (.bugAt pos s!"{g.name}: {n} depends on itself: {" -> ".intercalate cycle}")
      else
        match hh : written.find? (·.name == n) with
        | none => throw (.bugAt pos s!"{g.name}: unknown global {n}")
        | some h => visit (g.name :: path) finished h (by
            have he := List.find?_some hh
            simp only [beq_iff_eq] at he
            simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, not_or] at hc
            simp only [List.mem_cons, not_or, he]
            exact ⟨hc.1, hc.2⟩) (List.mem_of_find?_eq_some hh)
    return g :: finished
  termination_by offPath (written.map (·.name)) path
  decreasing_by exact offPath_lt (List.mem_map_of_mem hw) hg

theorem foldlM_inv {α β ε : Type} {f : β → α → Except ε β} (I : β → Prop) : (l : List α) →
    (∀ b a, a ∈ l → I b → ∀ b', f b a = .ok b' → I b') → ∀ b b', l.foldlM f b = .ok b' → I b → I b'
  | [], _, b, b', h, hb => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h; subst h; exact hb
  | a :: l, hf, b, b', h, hb => by
    rw [List.foldlM_cons] at h
    cases hfa : f b a with
    | error e => simp [hfa, bind, Except.bind] at h
    | ok c =>
      simp only [hfa, bind, Except.bind] at h
      exact foldlM_inv I l (fun b a ha => hf b a (List.mem_cons_of_mem _ ha)) c b' h
        (hf b a List.mem_cons_self hb c hfa)

theorem order_visit (written : List (Written W)) (path : List String)
    (fin : List (Written W)) (g : Written W) (hg : g.name ∉ path) (hw : g ∈ written) :
    ∀ fin', order.visit written path fin g hg hw = .ok fin' → (fin.map (·.name)).Nodup →
      (fin'.map (·.name)).Nodup ∧ ∀ x ∈ fin', x ∈ fin ∨ x.name ∉ path := by
  induction path, fin, g, hg, hw using order.visit.induct written with
  | case1 path fin g hg hw hany =>
    intro fin' h hn
    rw [order.visit.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hany)] at h
    cases h
    exact ⟨hn, fun x hx => .inl hx⟩
  | case2 path fin g hg hw hany ih =>
    intro fin' h hn
    rw [order.visit.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hany)] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i fin'' hfold
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      let I : List (Written W) → Prop := fun c =>
        (c.map (·.name)).Nodup ∧ ∀ x ∈ c, x ∈ fin ∨ x.name ∉ g.name :: path
      have hI := foldlM_inv I g.refs (fun c a _ hc c' hstep => by
          obtain ⟨n, pos⟩ := a
          simp only at hstep
          split at hstep
          · cases hstep
          · rename_i hcn
            split at hstep
            · cases hstep
            · rename_i hh' w hfind
              obtain ⟨hn', hx'⟩ := ih c n hcn w hfind c' hstep hc.1
              exact ⟨hn', fun x hx => (hx' x hx).elim (fun hxc => hc.2 x hxc) fun h => .inr h⟩)
        fin fin'' hfold ⟨hn, fun x hx => .inl hx⟩
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hI.1⟩
        obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
        rcases hI.2 x hx with hx' | hx'
        · exact hany (List.any_eq_true.2 ⟨x, hx', by simp [he]⟩)
        · exact hx' (by simp [he])
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr hg
        · rcases hI.2 x hx with hx' | hx'
          · exact .inl hx'
          · exact .inr fun hp => hx' (List.mem_cons_of_mem _ hp)

theorem order_spec {written ordered : List (Written W)}
    (h : order written = .ok ordered) : (ordered.map (·.name)).Nodup := by
  unfold order at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i fin hfold
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := foldlM_inv (fun c : List (Written W) => (c.map (·.name)).Nodup) written.attach
      (fun c a _ hc c' hstep => by
        obtain ⟨g, hg⟩ := a
        exact (order_visit written [] c g (by simp) hg c' hstep hc).1) [] fin hfold List.nodup_nil
    rw [List.map_reverse]; exact List.pairwise_reverse.2 (this.imp fun h => Ne.symm h)

def namedTypes : SurfaceTy → List String
  | .con n args => n :: args.flatMap namedTypes
  | .fn ps r => ps.flatMap namedTypes ++ namedTypes r
  | .tuple ts => ts.flatMap namedTypes
  | .var _ | .hole _ => []

theorem nodup_none {α : Type} [BEq α] [LawfulBEq α] : {xs : List α} → Elab.nodup xs = none → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    unfold Elab.nodup at h
    split at h
    · cases h
    · rename_i hx
      exact List.nodup_cons.2 ⟨by simpa using hx, nodup_none h⟩

section Build
variable (T : TypeTable) (σ : List (String × Ty)) (m : Nat)
  (hσ : ∀ q ∈ σ, q.2.paramsBelow m = true ∧ q.2.requestsOk = true ∧ q.2.declOk T.decl = true ∧
    q.2.surfOk = true ∧ q.2.keptFree = true)
  (err : String → LoadError W)

abbrev FieldOk (f : Field Ty) : Prop :=
  f.ty.paramsBelow m = true ∧ f.ty.requestsOk = true ∧ f.ty.declOk T.decl = true ∧
    f.ty.surfOk = true ∧ f.ty.keptFree = true

def buildFields : (fs : List (Option String × Surface.SurfaceTy)) →
    Except (LoadError W) {ys : List (Field Ty) // ys.map (·.label) = fs.map (·.1) ∧ ∀ f ∈ ys, FieldOk T m f}
  | [] => pure ⟨[], rfl, fun _ h => by cases h⟩
  | (l, s) :: fs => do
    let ⟨ty, hty⟩ ← match h : toTy T σ s with
      | .ok ty => pure (⟨ty, toTy_closed (below_closed T m) (fun q hq => (hσ q hq).1) s h,
          toTy_closed (requestsOk_closed T) (fun q hq => (hσ q hq).2.1) s h,
          toTy_closed (decl_closed T) (fun q hq => (hσ q hq).2.2.1) s h,
          toTy_closed (surfOk_closed T) (fun q hq => (hσ q hq).2.2.2.1) s h,
          toTy_closed (keptFree_closed T) (fun q hq => (hσ q hq).2.2.2.2) s h⟩ : {ty : Ty // FieldOk T m ⟨l, ty⟩})
      | .error e => throw (err e)
    let ⟨ys, hl, hys⟩ ← buildFields fs
    pure ⟨⟨l, ty⟩ :: ys, by simp [hl], fun f hf => by
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hty
      · exact hys f hf⟩

def buildVariants : (vs : List (String × List (Option String × Surface.SurfaceTy))) →
    Except (LoadError W) {ys : List (Alt Ty) // ys.map (fun a => (a.name, a.labels)) = vs.map (fun x => (x.1, x.2.map (·.1))) ∧
      ∀ a ∈ ys, (∀ f ∈ a.fields, FieldOk T m f) ∧ (labelKeys a.labels).Nodup}
  | [] => pure ⟨[], rfl, fun _ h => by cases h⟩
  | (v, fields) :: vs => do
    if let some l := nodup (fields.filterMap (·.1)) then throw (err s!"{v} has the label {l} twice")
    let ⟨hk⟩ ← match h : nodup (labelKeys (fields.map (·.1))) with
      | some key => throw (err s!"{v} has two fields keyed {key} on the wire")
      | none => pure (PLift.up (nodup_none h))
    let ⟨fs, hl, hfs⟩ ← buildFields T σ m hσ err fields
    let ⟨ys, hys, hok⟩ ← buildVariants vs
    pure ⟨⟨v, fs⟩ :: ys, by simp [hys, Alt.labels, hl], fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨hfs, by simpa [Alt.labels, hl] using hk⟩
      · exact hok a ha⟩

end Build

/-- The definitions the IR writes, numbered. -/
structure Definitions (W : NodeRef → Prop) where
  types : List (Surface.TypeDef (RefIn W))
  functions : List (Surface.FunDef (RefIn W))
  constants : List (Surface.ConstDef (RefIn W))
  typeNames : (types.map (·.name)).Nodup
  valueNames : (functions.map (·.name) ++ constants.map (·.name)).Nodup

abbrev Member (types : List (Surface.TypeDef (RefIn W))) := {t : Surface.TypeDef (RefIn W) // t ∈ types}

abbrev Member.name {types : List (Surface.TypeDef (RefIn W))} (x : Member types) : String := x.1.name

def typeOrder (err : Surface.TypeDef (RefIn W) → String → LoadError W) (types : List (Surface.TypeDef (RefIn W))) :
    Except (LoadError W) {o : List (Member types) // (o.map Member.name).Nodup} :=
  types.foldlM (init := (⟨[], List.nodup_nil⟩ : {o : List (Member types) // (o.map Member.name).Nodup})) fun ⟨o, ho⟩ t => do
    let ⟨o', ho', _⟩ ← visit [] o ho t.name
    pure ⟨o', ho'⟩
where
  deps (t : Surface.TypeDef (RefIn W)) : List String :=
    (t.variants.flatMap fun (_, fs) => fs.flatMap fun (_, s) => namedTypes s).filter fun n => types.any (·.name == n)
  visit (path : List String) (order : List (Member types)) (hord : (order.map Member.name).Nodup) (n : String) :
      Except (LoadError W) {o : List (Member types) // (o.map Member.name).Nodup ∧ ∀ x ∈ o, x ∈ order ∨ x.1.name ∉ path} := do
    match hf : types.find? (·.name == n) with
    | none => return ⟨order, hord, fun x hx => .inl hx⟩
    | some t =>
      if hany : order.any (·.1.name == n) then return ⟨order, hord, fun x hx => .inl hx⟩
      else if hp : path.contains n then
        throw (err t s!"refers to itself: {" -> ".intercalate ((path.reverse.dropWhile (· != n)) ++ [n])}")
      else do
        let ⟨o, ho, hsub⟩ ← (deps t).foldlM
          (init := (⟨order, hord, fun x hx => .inl hx⟩ :
            {o : List (Member types) // (o.map Member.name).Nodup ∧ ∀ x ∈ o, x ∈ order ∨ x.1.name ∉ n :: path}))
          fun ⟨o, ho, hs⟩ m => do
            let ⟨o', ho', hs'⟩ ← visit (n :: path) o ho m
            pure ⟨o', ho', fun x hx => (hs' x hx).elim (hs x) .inr⟩
        have hn : t.name = n := by simpa using List.find?_some hf
        have hnot : ∀ x ∈ o, x.1.name ≠ n := fun x hx he => by
          rcases hsub x hx with hx | hx
          · exact hany (List.any_eq_true.2 ⟨x, hx, by simp [he]⟩)
          · exact hx (by simp [he])
        pure ⟨o ++ [⟨t, List.mem_of_find?_eq_some hf⟩], by
            rw [List.map_append]
            refine List.nodup_append.2 ⟨ho, by simp, fun a ha b hb hab => ?_⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
            subst hb
            exact hnot x hx (hab.trans hn),
          fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · exact (hsub x hx).elim .inl fun h => .inr fun hp' => h (List.mem_cons_of_mem _ hp')
            · simp only [List.mem_singleton] at hx
              subst hx
              exact .inr fun hp' => hp (by simpa [hn] using hp')⟩
  termination_by offPath (types.map (·.name)) path
  decreasing_by
    exact offPath_lt (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩)
      (by simpa using hp)

/-- A type the spec declares, under its name. -/
structure NamedType (W : NodeRef → Prop) where
  type : Surface.TypeDef (RefIn W)
  name : SpecTypeName

/-- The declarations `rest` writes pushed onto the table `T` in order, each read against the table before it, so each
field type names only declarations already in the table, each at its arity (`Ty.declOk`). A definition naming one not
yet pushed fails as naming an unknown type. `declared` holds the table's declarations with their places. -/
def appendTypes (err : Surface.TypeDef (RefIn W) → String → LoadError W) :
    (T : TypeTable) → (declared : List (Declaration × RefIn W)) → declared.map (·.1) = T.declarations → TableOk T → (rest : List (NamedType W)) →
    (∀ t ∈ rest, T.has (.spec t.name) = false) → (rest.map (·.name)).Nodup →
    Except (LoadError W) {r : TypeTable × List (Declaration × RefIn W) // TableOk r.1 ∧ r.2.map (·.1) = r.1.declarations}
  | T, declared, he, hT, [], _, _ => pure ⟨(T, declared), hT, he⟩
  | T, declared, he, hT, ⟨t, name⟩ :: rest, hfresh, hnd => do
    if let some p := nodup t.params then throw (err t s!"type parameter {p} is declared twice")
    let ⟨hn⟩ ← match h : nodup (t.variants.map (·.1)) with
      | some v => throw (err t s!"variant {v} is declared twice")
      | none => pure (PLift.up (nodup_none h))
    let ⟨ha⟩ ← match h : nodup (t.variants.map (atomName ·.1)) with
      | some a => throw (err t s!"two variants have the Erlang atom {a}")
      | none => pure (PLift.up (nodup_none h))
    let σ := t.params.zipIdx.map fun (p, k) => (p, Ty.param k)
    have hσ : ∀ q : String × Ty, q ∈ σ → q.2.paramsBelow t.params.length = true ∧ q.2.requestsOk = true ∧
        q.2.declOk T.decl = true ∧ q.2.surfOk = true ∧ q.2.keptFree = true :=
      fun q hq => by
        obtain ⟨⟨p, k⟩, hk, rfl⟩ := List.mem_map.1 hq
        exact ⟨by simpa [Ty.paramsBelow] using (List.mem_zipIdx hk).2.1, rfl, rfl, rfl, rfl⟩
    let ⟨vs, hshape, hvs⟩ ← buildVariants T σ t.params.length hσ (err t) t.variants
    have hnames : vs.map (·.name) = t.variants.map (·.1) := by
      have := congrArg (List.map Prod.fst) hshape; simpa [List.map_map, Function.comp_def] using this
    let d : CheckedDecl T.has :=
      { name := .spec name
        decl := { params := t.params, variants := vs }
        fresh := hfresh _ List.mem_cons_self
        distinct := by
          refine ⟨by simpa [hnames] using hn, ?_, fun v hv => (hvs v hv).2⟩
          have := congrArg (List.map (atomName ·)) hnames
          simp only [List.map_map, Function.comp_def] at this
          simpa [this] using ha
        params := TypeDecl.paramsBelow_iff.2 fun v hv f hf => ((hvs v hv).1 f hf).1
        within := TypeDecl.within_iff.2 fun v hv f hf => Ty.within_of_declOk _ ((hvs v hv).1 f hf).2.2.1 }
    have hT' : TableOk (T.push d) := ⟨fun d' hd' v hv f hf => by
      have mono := Ty.declOk_mono fun n e => TypeTable.decl_push (d := d) (n := n) (e := e)
      rcases List.mem_append.1 hd' with hd' | hd'
      · obtain ⟨h3, h5, h6, h7⟩ := hT.declared d' hd' v hv f hf
        exact ⟨h3, mono _ h5, h6, h7⟩
      · obtain rfl := List.mem_singleton.1 hd'
        obtain ⟨-, h3, h5, h6, h7⟩ := (hvs v hv).1 f hf
        exact ⟨h3, mono _ h5, h6, h7⟩, by rw [TypeTable.has_push]; simp [Declaration.adding, hT.noPending, d]⟩
    have hnd' := List.nodup_cons.1 hnd
    appendTypes err (T.push d) (declared ++ [(d.toDeclaration, t.pos)]) (by rw [List.map_append, he]; rfl) hT' rest (fun t' ht' => by
      rw [TypeTable.has_push]
      simp only [Declaration.adding, hfresh t' (List.mem_cons_of_mem _ ht'), Bool.false_or, beq_eq_false_iff_ne]
      intro he
      exact hnd'.1 (List.mem_map.2 ⟨t', ht', (DeclaredName.spec.inj he).symm⟩)) hnd'.2

def userTypes (types : List (Surface.TypeDef (RefIn W))) : Except (LoadError W)
    {r : TypeTable × List (Declaration × RefIn W) // TableOk r.1 ∧ r.2.map (·.1) = r.1.declarations} := do
  let err (t : Surface.TypeDef (RefIn W)) (msg : String) : LoadError W := .bugAt t.pos s!"{t.name}: {msg}"
  let ⟨hnew⟩ ← match h : types.find? (isPreludeName ·.name) with
    | some t => throw (err t "this type is built in")
    | none => pure (PLift.up (List.find?_eq_none.1 h))
  let ⟨order, hord⟩ ← typeOrder err types
  let ⟨hlean⟩ ← match h : types.find? (fun t => builtinName t.name || ownedByTazuna t.name) with
    | some t => throw (err t "this type belongs to Lean")
    | none => pure (PLift.up (List.find?_eq_none.1 h))
  let ⟨hqual⟩ ← match h : types.find? (!qualifiedName ·.name) with
    | some t => throw (err t "the name is not a qualified Gleam name")
    | none => pure (PLift.up (List.find?_eq_none.1 h))
  let named (t : Member types) : NamedType W :=
    { type := t.1
      name :=
        { text := t.1.name
          qualified := by simpa using hqual t.1 t.2
          notOwned := by have := hlean t.1 t.2; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at this; exact this.2
          notPrelude := by simpa using hnew t.1 t.2 } }
  appendTypes err TypeTable.empty [] rfl emptyTable_ok (order.map named) (fun _ _ => rfl)
    (List.Pairwise.of_map (S := (· ≠ ·)) SpecTypeName.text (fun _ _ h e => h (congrArg _ e)) (by rw [List.map_map, List.map_map]; exact hord))

def writtenOf (p : Definitions W) : Except (LoadError W) {all : List (Written W) // (all.map (·.name)).Nodup} := do
  for f in p.functions do
    if let some l := nodup (f.params.filterMap (·.1)) then throw (.bugAt f.pos s!"{f.name}: label {l} is declared twice")
  for c in p.constants do
    unless (tvarsOf [] c.annotation).isEmpty do throw (.bugAt c.pos s!"{c.name}: a constant's type has type variables")
  let all : List (Written W) := p.functions.map (fun f => { name := f.name, pos := f.pos, source := .fn f.params f.ret f.body }) ++
    p.constants.map fun c => { name := c.name, pos := c.pos, source := .const c.annotation c.value }
  for g in all do
    unless qualifiedName g.name do throw (.bugAt g.pos s!"{g.name}: the name is not a qualified Gleam name")
  return ⟨all, by simpa [all, Function.comp_def] using p.valueNames⟩

def fnSig (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) : Sig :=
  let ty := SurfaceTy.fn (params.map (·.2.2)) ret
  ⟨tvarsOf [] ty, some (params.map (·.1)), ty, fun ls h => by
    cases h; exact ⟨_, _, rfl, by simp⟩⟩

/-- The signatures of the globals before this one, latest first, by name: the head is at the position the list's tail
counts. A constant whose value failed has none. -/
def priorSig : (prior : List (String × Option Sig)) → String → Option (Fin prior.length × Sig)
  | [], _ => none
  | (m, s) :: rest, n =>
    if m == n then s.map fun sig => (⟨rest.length, by simp⟩, sig)
    else (priorSig rest n).map fun (i, sig) => (⟨i, by simp; omega⟩, sig)

def sigOf (prior : List (String × Option Sig)) (j : Fin prior.length) : Option Sig :=
  (prior.reverse[j.val]?).bind (·.2)

theorem priorSig_at : (prior : List (String × Option Sig)) → ∀ n i sig, priorSig prior n = some (i, sig) →
    sigOf prior i = some sig
  | [], _, _, _, h => by simp [priorSig] at h
  | (m, s) :: rest, n, i, sig, h => by
    unfold priorSig at h
    split at h
    · obtain ⟨sig', hs, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      simp [sigOf, hs]
    · obtain ⟨⟨i', sig'⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have := priorSig_at rest n i' sig hs
      simp only [sigOf] at this ⊢
      rw [List.reverse_cons, List.getElem?_append_left (by simp)]
      exact this

theorem sigOf_cons {prior : List (String × Option Sig)} {n : String} {o : Option Sig} {j : Fin (prior.length + 1)}
    {sig : Sig} (h : sigOf ((n, o) :: prior) j = some sig) :
    o = some sig ∨ ∃ j' : Fin prior.length, sigOf prior j' = some sig := by
  simp only [sigOf, List.reverse_cons] at h
  by_cases hj : j.val < prior.length
  · rw [List.getElem?_append_left (by simpa using hj)] at h
    exact .inr ⟨⟨j.val, hj⟩, h⟩
  · have hj' : j.val = prior.length := by have := j.isLt; omega
    rw [List.getElem?_append_right (by simp; omega)] at h
    simp [hj'] at h
    exact .inl h

structure Inferred (W : NodeRef → Prop) (T : TypeTable) where
  prior : List (String × Option Sig)
  result : Globals W T prior.length ⊕ Errors (LoadError W)
  aligned : ∀ gs, result = .inl gs → gs.Aligned ∧ ∀ j : Fin prior.length, sigOf prior j = some (gs.get j j.isLt).sig
  sigsOk : ∀ j sig, sigOf prior j = some sig → WfTy T (· ∈ sig.tvars) false sig.ty

def Inferred.push {T : TypeTable} (acc : Inferred W T) (g : Written W) (sig : Option Sig)
    (hsig : ∀ s, sig = some s → WfTy T (· ∈ s.tvars) false s.ty)
    (r : Except (LoadError W) {x : Global W T acc.prior.length // x.name = g.name ∧ x.sigAt = sigOf acc.prior ∧
      sig = some x.sig}) : Inferred W T :=
  { prior := (g.name, sig) :: acc.prior
    sigsOk := fun _ s h => (sigOf_cons h).elim (hsig s) fun ⟨j', h'⟩ => acc.sigsOk j' s h'
    result := match acc.result, r with
      | .inl gs, .ok x => .inl (gs.snoc x.1)
      | .inl _, .error e => .inr (.one e)
      | .inr es, .ok _ => .inr es
      | .inr es, .error e => .inr (es.snoc e)
    aligned := by
      intro gs' h
      revert h
      match hres : acc.result, r with
      | .inl gs, .ok x =>
        intro h
        simp only [Sum.inl.injEq] at h
        subst h
        obtain ⟨hal, hsig⟩ := acc.aligned gs hres
        refine ⟨⟨hal, fun j => by rw [x.2.2.1]; exact hsig j⟩, fun j => ?_⟩
        obtain ⟨jv, hjlt⟩ := j
        have hjlt' : jv < acc.prior.length + 1 := by simpa using hjlt
        by_cases hj : jv = acc.prior.length
        · subst hj
          simp only [sigOf, List.reverse_cons]
          rw [List.getElem?_append_right (by simp)]
          simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some]
          rw [Globals.get_last]
          exact x.2.2.2
        · have hj' : jv < acc.prior.length := by omega
          have := hsig ⟨jv, hj'⟩
          simp only [sigOf] at this ⊢
          rw [List.reverse_cons, List.getElem?_append_left (by simp [hj']), this,
            Globals.get_snoc gs x.1 jv hj']
      | .inl _, .error _ => intro h; cases h
      | .inr _, .ok _ => intro h; cases h
      | .inr _, .error _ => intro h; cases h }

/-- The globals so far whose type inference did not find. -/
def Inferred.untyped {T : TypeTable} (acc : Inferred W T) : List String :=
  acc.prior.filterMap fun (n, s) => if s.isNone then some n else none

/-- A global with no type has an error among the result's. -/
theorem Inferred.untyped_nil {T : TypeTable} (acc : Inferred W T) {gs : Globals W T acc.prior.length}
    (h : acc.result = .inl gs) : acc.untyped = [] := by
  refine List.filterMap_eq_nil_iff.2 fun (n, s) hm => ?_
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_reverse.2 hm)
  have hs := (acc.aligned gs h).2 ⟨i, by simpa using hi⟩
  simp only [sigOf, List.getElem?_eq_getElem hi, he, Option.bind_some] at hs
  simp [hs]

def checkWrittens (T : TypeTable) (pos : RefIn W) : (ps : List SurfaceTy) →
    Except (Failure W) (PLift (WfTys T (fun _ => True) false ps))
  | [] => pure ⟨trivial⟩
  | p :: ps => do
    let ⟨hp⟩ ← Infer.checkWritten T false pos p
    let ⟨hps⟩ ← checkWrittens T pos ps
    pure ⟨⟨writtenTyError_wf p hp, hps⟩⟩

def checkSig (T : TypeTable) (pos : RefIn W) (ps : List SurfaceTy) (ret : SurfaceTy) :
    Except (Failure W) (PLift (WfTy T (fun _ => True) false (.fn ps ret))) := do
  let ⟨hps⟩ ← checkWrittens T pos ps
  let ⟨hr⟩ ← Infer.checkWritten T false pos ret
  pure ⟨⟨hps, writtenTyError_wf ret hr⟩⟩

def inferStep (T : TypeTable) (hT : TableOk T)
    (acc : Inferred W T) (g : Written W) : Inferred W T :=
  let fail (f : Failure W) : LoadError W := f.inGlobal g.name
  let untyped := acc.untyped
  if h : g.refs.any (untyped.contains ·.1) then
    { prior := (g.name, none) :: acc.prior
      result := .inr (match hr : acc.result with
        | .inl _ => False.elim (by simp [untyped, acc.untyped_nil hr] at h)
        | .inr es => es)
      aligned := fun _ h => (by cases h),
      sigsOk := fun _ s h => (sigOf_cons h).elim (fun e => nomatch e) fun ⟨j', h'⟩ => acc.sigsOk j' s h' }
  else
    let cx (rigid : List String) : Infer.Cx W acc.prior.length :=
      { T, table := hT, sigs := priorSig acc.prior, sigAt := sigOf acc.prior,
        sigs_at := priorSig_at acc.prior, sigsOk := acc.sigsOk, rigid }
    match g.source with
    | .fn params ret body =>
      let sig := fnSig params ret
      -- A signature that fails its check is no signature: a global naming it is not inferred, like one naming a
      -- constant that failed.
      match checkSig T g.pos (params.map (·.2.2)) ret with
      | .error f => acc.push g none (fun _ h => nomatch h) (.error (fail f))
      | .ok ⟨hw⟩ =>
        have hty : WfTy T (· ∈ sig.tvars) false sig.ty :=
          WfTy.mono (fun _ h => h []) _ (wfTy_tvarsOf _ hw)
        have hsig : ∀ ty ∈ ret :: params.map (·.2.2), WfTy T (· ∈ sig.tvars) false ty := fun ty hty' => by
          rcases List.mem_cons.1 hty' with rfl | hm
          · exact hty.2
          · exact (wfTys_iff _).1 hty.1 ty hm
        acc.push g (some sig) (fun s e => by cases e; exact hty) <|
          match Infer.function (cx sig.tvars) (params.map (·.2)) ret body
            (fun ty hm => hsig ty (by simpa [List.map_map, Function.comp_def] using hm)) with
          | .ok ⟨b, hb⟩ => .ok ⟨⟨g.name, g.pos, sig, .fn params ret b.body, rfl, sigOf acc.prior,
              ⟨b.scope, b.ty, b.written, b.typed, hb⟩, ⟨hsig, b.bodyWf⟩⟩, rfl, rfl, rfl⟩
          | .error f => .error (fail f)
    | .const annotation value =>
      match Infer.constant (cx []) g.pos annotation value with
      | .ok v =>
        let sig : Sig := ⟨[], none, v.ty, fun _ h => nomatch h⟩
        acc.push g (some sig) (fun s e => by cases e; exact v.tyWf) (.ok ⟨⟨g.name, g.pos, sig, .const v.ty v.body,
          rfl, sigOf acc.prior, ⟨v.scope, v.written, v.typed⟩, ⟨v.tyWf, v.bodyWf⟩⟩, rfl, rfl, rfl⟩)
      | .error f => acc.push g none (fun _ h => nomatch h) (.error (fail f))

def inferGlobals (T : TypeTable) (hT : TableOk T)
    (ordered : List (Written W)) : Except (Errors (LoadError W)) ((n : Nat) × Globals W T n) := do
  let final := ordered.foldl (inferStep T hT)
    { prior := [], result := .inl .nil, aligned := fun _ h => (by cases h; exact ⟨trivial, fun j => j.elim0⟩),
      sigsOk := fun j => j.elim0 }
  match final.result with
  | .inl gs => return ⟨_, gs⟩
  | .inr errors => throw errors

theorem push_names {T : TypeTable} {acc : Inferred W T} {g : Written W} {sig : Option Sig}
    {hsig : ∀ s, sig = some s → WfTy T (· ∈ s.tvars) false s.ty}
    {r : Except (LoadError W) {x : Global W T acc.prior.length // x.name = g.name ∧ x.sigAt = sigOf acc.prior ∧
      sig = some x.sig}} {gs : Globals W T (acc.prior.length + 1)}
    (h : (acc.push g sig hsig r).result = .inl gs) : ∃ gs0 : Globals W T acc.prior.length, acc.result = .inl gs0 ∧
      gs.names = gs0.names ++ [g.name] := by
  revert h
  show (match acc.result, r with
      | .inl gs, .ok x => Sum.inl (gs.snoc x.1)
      | .inl _, .error e => .inr (Errors.one e)
      | .inr es, .ok _ => .inr es
      | .inr es, .error e => .inr (es.snoc e)) = .inl gs → _
  cases hr : acc.result <;> cases r <;> simp only [reduceCtorEq, false_imp_iff, Sum.inl.injEq]
  rename_i gs0 x
  intro h
  subst h
  exact ⟨gs0, rfl, by simp [Globals.names, x.2.1]⟩

theorem inferStep_names {T : TypeTable} {hT : TableOk T}
    {acc : Inferred W T} {g : Written W} :
    ∀ {gs : Globals W T (inferStep T hT acc g).prior.length}, (inferStep T hT acc g).result = .inl gs →
      ∃ gs0 : Globals W T acc.prior.length, acc.result = .inl gs0 ∧ gs.names = gs0.names ++ [g.name] := by
  suffices ∀ i, i = inferStep T hT acc g → ∀ gs : Globals W T i.prior.length, i.result = .inl gs →
      ∃ gs0 : Globals W T acc.prior.length, acc.result = .inl gs0 ∧ gs.names = gs0.names ++ [g.name] from
    fun {gs} h => this _ rfl gs h
  intro i hi
  unfold inferStep at hi
  dsimp (config := { zeta := true }) only at hi
  split at hi
  · subst hi; intro gs h; cases h
  · cases hs : g.source with
    | fn params ret body =>
      rw [hs] at hi; dsimp only at hi
      split at hi <;> (subst hi; intro gs h; exact push_names h)
    | const annotation value =>
      rw [hs] at hi; dsimp only at hi
      split at hi <;> (subst hi; intro gs h; exact push_names h)

theorem foldl_inv' {α β : Type} (f : β → α → β) (I : List α → β → Prop) (hf : ∀ d a b, I d b → I (d ++ [a]) (f b a)) :
    ∀ (l d : List α) (b : β), I d b → I (d ++ l) (l.foldl f b)
  | [], d, b, h => by simpa using h
  | a :: l, d, b, h => by
    have := foldl_inv' f I hf l (d ++ [a]) (f b a) (hf d a b h)
    simpa using this

theorem inferGlobals_names {T : TypeTable} {hT : TableOk T}
    {ordered : List (Written W)} {r : (n : Nat) × Globals W T n}
    (h : inferGlobals T hT ordered = .ok r) : r.2.names = ordered.map (·.name) := by
  unfold inferGlobals at h
  simp only at h
  split at h
  · rename_i gs hres
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    revert gs
    refine fun gs hres => (foldl_inv' (I := fun d (acc : Inferred W T) => ∀ gs, acc.result = .inl gs → gs.names = d.map (·.name))
      _ (fun d g acc hacc gs hgs => by
        obtain ⟨gs0, h0, hn⟩ := inferStep_names hgs
        rw [hn, hacc gs0 h0]; simp)
      ordered [] _ (fun gs hgs => by cases hgs; rfl)) gs hres
  · cases h

theorem inferGlobals_aligned {T : TypeTable} {hT : TableOk T}
    {ordered : List (Written W)} {r : (n : Nat) × Globals W T n}
    (h : inferGlobals T hT ordered = .ok r) : r.2.Aligned := by
  unfold inferGlobals at h
  simp only at h
  split at h
  · rename_i gs hres
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact (Inferred.aligned _ gs hres).1
  · cases h

def read (j : Trace.Wire) : Except PlacedError Surface.Program :=
  (Surface.readProgram j).mapError fun e =>
    let at_ := match e.pos with
      | some pos => s!"{pos.line}:{pos.col}: "
      | none => ""
    .bug (at_ ++ match e.global with | some g => s!"{g}: {e.message}" | none => e.message)

/-- The definitions of one kind the program writes, each with its module's file, by name: Gleam gives top-level
declarations no order, so nothing the engine prints or asks depends on the order the source writes them in. -/
def definitionsOf {D : Type → Type} [Surface.Definition D] (of : Surface.Module → List (D Surface.At))
    (p : Surface.Program) :
    List (String × D Surface.At) :=
  (p.modules.flatMap fun m => (of m).map (m.path, ·)).mergeSort fun a b =>
    (Surface.Definition.name a.2).text ≤ (Surface.Definition.name b.2).text

/-- With each construct's name read as its place, the numbered definitions are the written ones, each construct at its
place in its file. -/
def ReadsBack {D : Type → Type} [Surface.Definition D] (places : SourceMap) (numbered : List (D (RefIn places.Writes)))
    (written : List (String × D Surface.At)) : Prop :=
  numbered.map (Surface.Definition.map places.at) = written.map fun (file, d) => Surface.Definition.map (·.inFile file) d

/-- The definitions of the program `p`, numbered, and where each is written. -/
structure Numbered (p : Surface.Program) where
  places : SourceMap
  definitions : Definitions places.Writes
  types : ReadsBack places definitions.types (definitionsOf (·.types) p)
  functions : ReadsBack places definitions.functions (definitionsOf (·.functions) p)
  constants : ReadsBack places definitions.constants (definitionsOf (·.constants) p)

section
variable {D : Type → Type} [Surface.Definition D]

structure NumberedDefinition (D : Type → Type) [Surface.Definition D] where
  file : String
  written : D Surface.At
  numbered : Surface.NumberedAfter (Surface.Definition.name written) #[] Surface.Definition.map written

def NumberedDefinition.entry (d : NumberedDefinition D) : DefinitionName × DefinitionPlaces :=
  (Surface.Definition.name d.written, ⟨d.file, d.numbered.places⟩)

def numberAll : (ds : List (String × D Surface.At)) →
    Except PlacedError {ns : List (NumberedDefinition D) // ns.map (fun n => (n.file, n.written)) = ds}
  | [] => .ok ⟨[], rfl⟩
  | (file, d) :: ds => do
    let n ← (Surface.Definition.number d #[]).mapError fun pos => .bugAt (pos.inFile file)
      s!"{(Surface.Definition.name d).text}: the IR holds a construct after one written later in the file"
    let ⟨ns, h⟩ ← numberAll ds
    return ⟨⟨file, d, n⟩ :: ns, by rw [List.map_cons, h]⟩

def buildAll {places : SourceMap} (ns : List (NumberedDefinition D)) (hns : ∀ n ∈ ns, n.entry ∈ places.entries) :
    {built : List (D (RefIn places.Writes)) // ReadsBack places built (ns.map fun n => (n.file, n.written))} :=
  have hw (n : NumberedDefinition D) (h : n ∈ ns) (i : Nat) (hi : i < n.numbered.places.size) :
      places.place ⟨Surface.Definition.name n.written, ⟨i⟩⟩ = some (n.numbered.places[i].inFile n.file) :=
    SourceMap.place_of_mem (hns n h) i hi
  let build (n : {n // n ∈ ns}) : D (RefIn places.Writes) := n.1.numbered.build places.Writes fun i hi =>
    Option.isSome_iff_exists.2 ⟨_, hw n.1 n.2 i hi⟩
  ⟨ns.attach.map build, by
    have h : (ns.attach.map Subtype.val).map (fun n => Surface.Definition.map (·.inFile n.file) n.written) =
        (ns.map fun n => (n.file, n.written)).map fun (file, d) => Surface.Definition.map (·.inFile file) d := by
      rw [List.attach_map_subtype_val, List.map_map]; rfl
    rw [ReadsBack, ← h, List.map_map, List.map_map]
    refine List.map_congr_left fun n _ => n.1.numbered.build_written _ _ _ _ fun i hi => ?_
    simp only [SourceMap.at, hw n.1 n.2 i hi, Option.get_some]⟩

theorem ReadsBack.names {places : SourceMap} {numbered : List (D (RefIn places.Writes))}
    {written : List (String × D Surface.At)}
    (h : ReadsBack places numbered written) :
    numbered.map Surface.Definition.name = written.map fun x => Surface.Definition.name x.2 := by
  have := congrArg (List.map Surface.Definition.name) h
  simpa [List.map_map, Function.comp_def, Surface.Definition.name_map] using this

end

def number (p : Surface.Program) : Except PlacedError (Numbered p) := do
  let ⟨types, ht⟩ ← numberAll (definitionsOf (·.types) p)
  let ⟨functions, hf⟩ ← numberAll (definitionsOf (·.functions) p)
  let ⟨constants, hc⟩ ← numberAll (definitionsOf (·.constants) p)
  let entries := types.map (·.entry) ++ (functions.map (·.entry) ++ constants.map (·.entry))
  match h : nodup (entries.map (·.1)) with
  | some n => throw (.bug s!"{n.text} is defined twice")
  | none =>
    let places : SourceMap := ⟨entries, nodup_none h⟩
    let ⟨ts, hts⟩ := buildAll (places := places) types fun d h => List.mem_append_left _ (List.mem_map_of_mem h)
    let ⟨fs, hfs⟩ := buildAll (places := places) functions fun d h =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))
    let ⟨cs, hcs⟩ := buildAll (places := places) constants fun d h =>
      List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem h))
    have hn : ((ts.map (·.name)).map DefinitionName.type ++
        (fs.map (·.name) ++ cs.map (·.name)).map DefinitionName.value).Nodup := by
      have h1 := hts.names
      have h2 := hfs.names
      have h3 := hcs.names
      simp only [Surface.Definition.name, List.map_map, Function.comp_def] at h1 h2 h3
      have := nodup_none h
      simp only [entries, List.map_append, List.map_map, Function.comp_def, NumberedDefinition.entry,
        Surface.Definition.name] at this
      simpa only [List.map_append, List.map_map, Function.comp_def, h1, h2, h3] using this
    have inj {f : String → DefinitionName} {xs : List String} (h : (xs.map f).Nodup) : xs.Nodup :=
      List.Pairwise.of_map f (S := (· ≠ ·)) (fun _ _ h he => h (congrArg _ he)) h
    return ⟨places, ⟨ts, fs, cs, inj (List.nodup_append.1 hn).1, inj (List.nodup_append.1 hn).2.1⟩,
      ht ▸ hts, hf ▸ hfs, hc ▸ hcs⟩

/-- The module's model functions in the order of their names in the module, each with its global's name. -/
def models (p : Surface.Program) (module : String) : List (String × String) :=
  ((p.modules.flatMap (·.functions)).filterMap fun f =>
    match f.params, f.ret with
    | [], .con "tazuna.Model" [] => if moduleOf f.name == module then (f.name.splitOn ".").getLast? else none
    | _, _ => none).mergeSort (· ≤ ·) |>.map fun name => (name, module ++ "." ++ name)

def noSpec (j : Trace.Wire) (module : String) : Except PlacedError (Option String) := do
  let p ← read j
  return match (p.modules.flatMap (·.functions)).find? (·.name == module ++ ".spec") with
    | none => some s!"{module} defines no spec() -> tazuna.Spec, the function the engine evaluates"
    | some f => match f.params, f.ret with
      | [], .con "tazuna.Spec" [] => none
      | _, _ => some s!"{module} defines spec with another type; the engine evaluates spec() -> tazuna.Spec"

structure Prepared (W : NodeRef → Prop) where
  c : LoadContext W
  declared : List (Declaration × RefIn W)
  declared_eq : declared.map (·.1) = c.types.declarations

def one {α : Type} (e : Except (LoadError W) α) : Except (Errors (LoadError W)) α := e.mapError .one

/-- The globals an error keeps from being checked, and the errors. -/
structure Failed (W : NodeRef → Prop) where
  names : List String
  errors : Errors (LoadError W)

/-- Makes every global at its own type variables and keeps only the errors, so a global no root reaches is checked too; the
roots' definitions (`demandRoot`) start again from none. `ordered` holds the globals as written. One that uses a global with
an error is not checked: its errors could be that one's, said again. -/
def checkGlobals (c : LoadContext W) (ordered : List (Written W)) (h : c.globals.names = ordered.map (·.name)) :
    Except (Errors (LoadError W)) Unit :=
  let (_, failed) := (List.finRange c.n).foldl
    (init := ((State.empty : State c false), (none : Option (Failed W)))) fun (st, failed) i =>
      let written := ordered[i]'(by rw [← List.length_map (·.name), ← h, Globals.length_names]; exact i.isLt)
      match failed.filter fun f => written.refs.any (f.names.contains ·.1) with
      | some f => (st, some { f with names := written.name :: f.names })
      | none =>
      let own : Instance c false := ⟨i, i.isLt, (c.globals.get i i.isLt).sig.tvars.zipIdx.map fun (_, k) => .param k,
        fun a ha => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; exact ⟨⟨rfl, rfl, fun h => nomatch h⟩, rfl⟩, by simp⟩
      match demand own st with
      | .ok ⟨st', _⟩ => (st', failed)
      | .error e => (st, some (match failed with
        | some f => ⟨written.name :: f.names, f.errors.snoc e⟩
        | none => ⟨[written.name], .one e⟩))
  match failed with
  | some f => .error f.errors
  | none => .ok ()

def prepare (p : Definitions W) (root : String) : Except (Errors (LoadError W)) (Prepared W) := do
  let ⟨(T, declared), hT, hdeclared⟩ ← one <| userTypes p.types
  let ⟨written, _⟩ ← one <| writtenOf p
  let ⟨ordered, hord⟩ ← match ho : order written with
    | .error e => throw (.one e)
    | .ok ordered => pure (⟨ordered, order_spec ho⟩ :
        {o : List (Written W) // (o.map (·.name)).Nodup})
  let ⟨⟨n, globals⟩, hnames, haligned⟩ ← match hi : inferGlobals T hT ordered with
    | .error es => throw es
    | .ok r => pure (⟨r, inferGlobals_names hi, inferGlobals_aligned hi⟩ :
        {r : (n : Nat) × Globals W T n // r.2.names = ordered.map (·.name) ∧ r.2.Aligned})
  let c : LoadContext W :=
    { n, types := T, typesOk := hT, globals, names := by rw [hnames]; exact hord, aligned := globals.aligned_get haligned }
  unless (globals.find root).isSome do throw (.one (.bug s!"root {root} is not defined"))
  checkGlobals c ordered hnames
  return ⟨c, declared, hdeclared⟩

/-- `st` with the root `name`, a function of the type `ty`, and all it reaches. -/
def demandRoot {c : LoadContext W} (st : State c true) (name : String) (ty : Ty) :
    Except (LoadError W) {r : State c true × GlobalName // (∀ s, st.Has s → r.1.Has s) ∧ r.1.Has (.global r.2 ty)} := do
  let some i := c.globals.find name | throw (.bug s!"root {name} is not defined")
  let root := c.globals.get i i.isLt
  let ⟨htv⟩ ← if h : root.sig.tvars.isEmpty && root.sig.labels.isSome then pure (PLift.up h) else
    throw (.bugAt root.pos s!"root {root.name} must be a function without type variables")
  let a : Instance c true := ⟨i, i.isLt, [], fun _ h => (nomatch h), by
    simp only [Bool.and_eq_true, List.isEmpty_iff] at htv; simp [show (c.globals.get i i.isLt).sig.tvars = [] from htv.1]⟩
  match ht : toTy c.types a.σ a.source.sig.ty with
  | .error _ => absurd (a.conv _ a.source.sigWf) fun ⟨_, hu⟩ => by rw [ht] at hu; cases hu
  | .ok t =>
    let ⟨hty⟩ ← match Ty.same t ty with
      | some h => pure h
      | none => throw (.bugAt root.pos s!"root {root.name} has type {showTy t}; it must be {showTy ty}")
    let ⟨st', grown, h⟩ ← demand a st
    pure ⟨(st', a.name), grown.has, by obtain ⟨_, h⟩ := h; exact State.has_type h (hty ▸ ht)⟩

abbrev modelTy : Ty := .fn [] (.dsl .model [])

structure DemandedModels {c : LoadContext W} (before : State c true) where
  st : State c true
  has : ∀ s, before.Has s → st.Has s
  models : List (String × {n : GlobalName // st.Has (.global n modelTy)})

/-- `st` with the model functions of the list, or an error for each that is none. -/
def demandModels {c : LoadContext W} : (models : List (String × String)) → (st : State c true) →
    Except (Errors (LoadError W)) (DemandedModels st)
  | [], st => .ok ⟨st, fun _ h => h, []⟩
  | (name, root) :: rest, st =>
    match demandRoot st root modelTy with
    | .error e => .error (match demandModels rest st with
      | .ok _ => .one e
      | .error es => es.cons e)
    | .ok ⟨(st1, n), h1, hn⟩ => do
      let r ← demandModels rest st1
      return ⟨r.st, fun s h => r.has s (h1 s h), (name, ⟨n, r.has _ hn⟩) :: r.models⟩

/-- A program with a root of the type `ty` and the model functions beside it. -/
structure Rooted (W : NodeRef → Prop) (ty : Ty) where
  program : Program
  loaded : Loaded program
  placed : loaded.Placed W
  root : program.Global ty
  models : List (String × program.Global modelTy)

def loadRoot (ty : Ty) {p : Surface.Program} (n : Numbered p) (root : String) (models : List (String × String)) :
    Except (Errors PlacedError) (Rooted n.places.Writes ty) :=
  Except.mapError (placedErrors n.places) do
    let pr ← prepare n.definitions root
    let ⟨(st, name), _, hname⟩ ← one <| demandRoot .empty root ty
    let ms ← demandModels models st
    let ⟨infos, h⟩ ← one ms.st.infos
    return {
      program := ⟨ms.st.toSignatures, ms.st.code, infos, h⟩
      loaded :=
        { declared := pr.declared.map fun (d, ref) => (d, ref.ref)
          declared_eq := by rw [List.map_map]; exact pr.declared_eq
          table := pr.c.typesOk
          ok := ms.st.code_ok }
      placed := ⟨ms.st.code_placed, fun d hd => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; exact x.2.holds⟩
      root := ⟨name, (ms.has _ hname).at_⟩
      models := ms.models.map fun (x, m) => (x, ⟨m.1, m.2.at_⟩) }

/-- The spec of a root module and its model functions, as one program. -/
structure SpecLoad where
  places : SourceMap
  rooted : Rooted places.Writes (.fn [] Ty.spec)

def loadSpec (j : Trace.Wire) (module : String) : Except (Errors PlacedError) SpecLoad := do
  let p ← (read j).mapError .one
  let n ← (number p).mapError .one
  return ⟨n.places, ← loadRoot _ n (module ++ ".spec") (models p module)⟩

end Tazuna.Ir.Load
