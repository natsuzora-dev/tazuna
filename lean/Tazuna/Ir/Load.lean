import Tazuna.Ir.Elab
import Tazuna.Ir.Content
import Tazuna.Ir.TypeTextInj
import Tazuna.Ir.InferExpr
import Tazuna.Ir.ShowInj
import Tazuna.Ir.SiteList
import Tazuna.Ir.Program

namespace Tazuna.Ir.Load

variable {W : NodeRef → Prop} {T : TypeTable}

open Surface (SurfaceTy)
open Elab

inductive Source (W : NodeRef → Prop) where
  | fn (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) (body : Surface.Expr (RefIn W))
  | const (annotation : SurfaceTy) (value : Surface.Expr (RefIn W))

structure Written (W : NodeRef → Prop) where
  name : String
  pos : RefIn W
  source : Source W

inductive Body (W : NodeRef → Prop) (k : Nat) where
  | fn (params : List (Option String × String × SurfaceTy)) (ret : SurfaceTy) (body : Typed.Expr (RefIn W) (Elab.Ref k) SurfaceTy)
  | const (ty : SurfaceTy) (value : Typed.Expr (RefIn W) (Elab.Ref k) SurfaceTy)

def Body.Typed {k : Nat} (T : TypeTable) (sigAt : Fin k → Option Sig) : Body W k → Prop
  | .fn params ret b => ∃ sc t, Infer.Written sc (params.map (·.2)) ∧ Typed.HasTy T (Typed.refO T sigAt) sc b t ∧
    (ret.holeFree = true → t = ret)
  | .const s v => ∃ sc, Infer.Written sc [] ∧ Typed.HasTy T (Typed.refO T sigAt) sc v s

def Body.SigTy {k : Nat} : Body W k → SurfaceTy → Prop
  | .fn params ret _, ty => ty = .fn (params.map (·.2.2)) ret
  | .const s _, ty => ty = s

def Body.Wf {k : Nat} (T : TypeTable) (tvars : List String) : Body W k → Prop
  | .fn params ret b => (∀ ty ∈ ret :: params.map (·.2.2), WfTy T (· ∈ tvars) false ty) ∧
    b.AllTys (WfTy T (· ∈ tvars) false)
  | .const s v => WfTy T (· ∈ tvars) false s ∧ v.AllTys (WfTy T (· ∈ tvars) false)

structure Global (W : NodeRef → Prop) (T : TypeTable) (k : Nat) where
  name : String
  pos : RefIn W
  sig : Sig
  body : Body W k
  sigTy : body.SigTy sig.ty
  sigAt : Fin k → Option Sig
  typed : body.Typed T sigAt
  wf : body.Wf T sig.tvars

/-- The globals in the order inference took them, each after every global it names: the `k`-th names only the `k`
before it, so following names always ends. -/
inductive Globals (W : NodeRef → Prop) (T : TypeTable) : Nat → Type
  | nil : Globals W T 0
  | snoc {k : Nat} (gs : Globals W T k) (g : Global W T k) : Globals W T (k + 1)

section

def Globals.get : {n : Nat} → Globals W T n → (i : Nat) → i < n → Global W T i
  | _, .snoc (k := k) gs g, i, h => if he : i = k then he ▸ g else gs.get i (by omega)
  | _, .nil, _, h => absurd h (Nat.not_lt_zero _)

def Globals.find : {n : Nat} → Globals W T n → String → Option (Fin n)
  | _, .nil, _ => none
  | _, .snoc (k := k) gs g, name =>
    if g.name == name then some ⟨k, by omega⟩ else (gs.find name).map fun (i : Fin k) => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def Globals.names : {n : Nat} → Globals W T n → List String
  | _, .nil => []
  | _, .snoc gs g => gs.names ++ [g.name]

theorem Globals.length_names : {n : Nat} → (gs : Globals W T n) → gs.names.length = n
  | _, .nil => rfl
  | _, .snoc gs _ => by simp [Globals.names, Globals.length_names gs]

theorem Globals.get_name : {n : Nat} → (gs : Globals W T n) → (i : Nat) → (hi : i < n) →
    gs.names[i]? = some (gs.get i hi).name
  | _, .snoc (k := k) gs g, i, hi => by
    unfold Globals.get
    split
    · rename_i he; subst he
      simp [Globals.names, Globals.length_names]
    · rename_i he
      have hi' : i < k := by omega
      rw [Globals.names, List.getElem?_append_left (by rw [Globals.length_names]; exact hi')]
      exact Globals.get_name gs i hi'
  | _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)

theorem Globals.get_last {k : Nat} (gs : Globals W T k) (g : Global W T k) (h : k < k + 1) :
    (gs.snoc g).get k h = g := by
  simp [Globals.get]

theorem Globals.get_snoc {k : Nat} (gs : Globals W T k) (g : Global W T k) (i : Nat) (hi : i < k) :
    (gs.snoc g).get i (by omega) = gs.get i hi := by
  simp [Globals.get, show i ≠ k by omega]

def Globals.Aligned : {n : Nat} → Globals W T n → Prop
  | _, .nil => True
  | _, .snoc gs g => gs.Aligned ∧ ∀ j : Fin _, g.sigAt j = some (gs.get j j.isLt).sig

theorem Globals.aligned_get : {n : Nat} → (gs : Globals W T n) → gs.Aligned → ∀ i (hi : i < n) (j : Fin i),
    (gs.get i hi).sigAt j = some (gs.get j (by omega)).sig
  | _, .nil, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _, .snoc (k := k) gs g, ⟨hal, hg⟩, i, hi, j => by
    by_cases he : i = k
    · subst he
      rw [Globals.get_last, Globals.get_snoc gs g j j.isLt]
      exact hg j
    · have hi' : i < k := by omega
      rw [Globals.get_snoc gs g i hi', Globals.get_snoc gs g j (by omega)]
      exact Globals.aligned_get gs hal i hi' j

end

def moduleOf (name : String) : String := ".".intercalate (name.splitOn ".").dropLast

def handleName? (name : String) : Option HandleName := (name.splitOn ".").getLast?.map (⟨moduleOf name, ·⟩)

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

structure LoadContext (W : NodeRef → Prop) where
  n : Nat
  types : TypeTable
  globals : Globals W types n
  /-- A site names its global by the global's name, so no two globals share one, and none holds a parenthesis. -/
  names : globals.names.Nodup
  qualified : ∀ x ∈ globals.names, qualifiedName x = true
  aligned : ∀ i (hi : i < n) (j : Fin i), (globals.get i hi).sigAt j = some (globals.get j (by omega)).sig

/-- A global applied to type arguments. -/
structure Applied where
  global : Nat
  args : List Ty

def LoadContext.OwnerOf (c : LoadContext W) (T : TypeTable) (key : Applied) (s : String) : Prop :=
  ∃ (hi : key.global < c.n) (ha : ∀ a ∈ key.args, a.within T.size = true),
    s = applied (c.globals.get key.global hi).name (key.args.attach.map fun ⟨a, h⟩ => showTy T a (ha a h))

theorem LoadContext.owner_inj (c : LoadContext W) {T : TypeTable} (hT : TableOk T) {k1 k2 : Applied}
    {s : String} (h1 : c.OwnerOf T k1 s) (h2 : c.OwnerOf T k2 s) (hc1 : ∀ a ∈ k1.args, a.Built T)
    (hc2 : ∀ a ∈ k2.args, a.Built T) : k1 = k2 := by
  obtain ⟨i, a⟩ := k1
  obtain ⟨j, b⟩ := k2
  obtain ⟨hi, ha, rfl⟩ := h1
  obtain ⟨hj, hb, he⟩ := h2
  have hname : ∀ k (hk : k < c.n), NameOk (c.globals.get k hk).name := fun k hk =>
    qualified_nameOk (c.qualified _ (List.mem_of_getElem? (c.globals.get_name k hk)))
  have hK := congrArg (fun x => key x.toList) he
  simp only [key_applied (hname i hi), key_applied (hname j hj)] at hK
  have hij : i = j := by
    have e1 := c.globals.get_name i hi
    have e2 := c.globals.get_name j hj
    rw [String.toList_injective hK] at e1
    have hi' : i < c.globals.names.length := by rw [Globals.length_names]; exact hi
    have hj' : j < c.globals.names.length := by rw [Globals.length_names]; exact hj
    rw [List.getElem?_eq_getElem hi'] at e1
    rw [List.getElem?_eq_getElem hj'] at e2
    exact (List.Nodup.getElem_inj c.names (hi := hi') (hj := hj')).1 ((Option.some.inj e1).trans (Option.some.inj e2).symm)
  subst hij
  have item : ∀ (xs : List Ty) (f : ∀ x ∈ xs, x.within T.size = true), (∀ x ∈ xs, x.Built T) →
      ∀ y ∈ (xs.attach.map fun ⟨x, h⟩ => showTy T x (f x h)).map String.toList, Bracket.Item y := by
    intro xs f hc y hy
    simp only [List.map_map, List.mem_map, List.mem_attach, true_and, Subtype.exists, Function.comp_apply] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact showTy_item hT (sizeOf x + 1) x _ (by omega) (hc x hx)
  have hs := applied_inj (item a ha hc1) (item b hb hc2) (congrArg String.toList he)
  have hab := showsAll_inj (T := T) (a ++ b) (fun x _ y s hx hy ⟨hxw, hxs⟩ ⟨hyw, hys⟩ =>
      showTy_inj hT (sizeOf x + 1) x y hxw hyw (by omega) hx hy (hxs.symm.trans hys))
    (fun x hx => List.mem_append_left _ hx) (Ty.builts_iff.2 hc1) (Ty.builts_iff.2 hc2) (shows_attach a ha)
    (hs ▸ shows_attach b hb)
  rw [hab]

def LoadContext.TypeAt (c : LoadContext W) (T : TypeTable) (n : Nat) (args : List Ty) (t : Ty) : Prop :=
  ∃ h : n < c.n, toTy T ((c.globals.get n h).sig.tvars.zip args) (c.globals.get n h).sig.ty = .ok t

/-- An applied global the load defined: its definition is the `pos`th of the definitions, oldest first, of type `ty`. -/
structure Loaded where
  applied : Applied
  pos : Nat
  ty : Ty

structure LoadState (c : LoadContext W) (T : TypeTable) (g : Bool) {G0 : List Ty} (base : Defs T G0) where
  G : List Ty
  defs : Defs T G
  pre : Defs.Prefix base defs
  done : List Loaded
  content : GlobalTable (Content.ContentTerm Empty) G
  names : GlobalTable String G
  ok : defs.All (Ty.Ok T g)
  placed : defs.Placed W
  doneAt : ∀ e ∈ done, G.reverse[e.pos]? = some e.ty
  doneTy : ∀ e ∈ done, c.TypeAt T e.applied.global e.applied.args e.ty
  sitesNodup : g = true → defs.siteNames.Nodup
  sitesOwned : g = true → ∀ s ∈ defs.siteNames, ∃ e ∈ done, c.OwnerOf T e.applied s.global
  doneBuilt : g = true → ∀ e ∈ done, ∀ a ∈ e.applied.args, a.Built T

def LoadState.glob {c : LoadContext W} {T : TypeTable} {g : Bool} {G0 : List Ty} {base : Defs T G0}
    (st : LoadState c T g base) (n : Nat) (args : List Ty) :
    Option ((t : Ty) × Var st.G t × PLift (c.TypeAt T n args t)) :=
  match h : st.done.find? fun e => e.applied.global == n && (Ty.sames e.applied.args args).isSome with
  | some e => some ⟨e.ty, Var.atIdx st.G (st.G.length - 1 - e.pos) (by
      have he := st.doneAt e (List.mem_of_find?_eq_some h)
      have hk := (List.getElem?_eq_some_iff.1 he).1
      rw [List.length_reverse] at hk
      rw [List.getElem?_reverse hk] at he
      exact he), ⟨by
      have hp := List.find?_some h
      obtain ⟨⟨m, a⟩, _⟩ := e
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hs⟩ := hp
      obtain ⟨⟨ha⟩, -⟩ := Option.isSome_iff_exists.1 hs
      subst ha
      exact st.doneTy _ (List.mem_of_find?_eq_some h)⟩⟩
  | none => none

def inGlobal {α} (g : String) (e : E W α) : Except (LoadError W) α :=
  match e with
  | .ok a => pure a
  | .error f => throw (f.inGlobal g)

def siteRanks (ps : List (RefIn W)) : List Nat :=
  ((ps.map (·.ref.node.index)).zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.2)

/-- A site of a body, named, and the construct it is. -/
structure NamedSite (W : NodeRef → Prop) extends SiteName where
  ref : RefIn W

def nameSites {G : List Ty} {t : Ty} (owner : String) (body : ExprAt T (RefIn W) (RefIn W) G [] t) :
    ExprAt T (NamedSite W) (RefIn W) G [] t :=
  body.relabelFrom (fun i ref => ⟨⟨owner, (siteRanks body.siteList).idxOf i + 1⟩, ref⟩) 0

theorem siteRanks_perm (ps : List (RefIn W)) : (siteRanks ps).Perm (List.range (siteRanks ps).length) := by
  have hl : (siteRanks ps).length = ps.length := by simp [siteRanks]
  rw [hl, List.range_eq_range']
  unfold siteRanks
  refine ((List.mergeSort_perm _ _).map _).trans ?_
  rw [List.zipIdx_map_snd, List.length_map]

theorem nameSites_names {G : List Ty} {t : Ty} (owner : String) (body : ExprAt T (RefIn W) (RefIn W) G [] t) :
    ((nameSites owner body).siteList.map (·.toSiteName)).Nodup ∧
      ∀ s ∈ (nameSites owner body).siteList.map (·.toSiteName), s.global = owner := by
  have hl : (siteRanks body.siteList).length = body.siteList.length := by simp [siteRanks]
  have h : (nameSites owner body).siteList.map (·.toSiteName) =
      (List.range' 0 body.siteList.length).map fun i => ⟨owner, (siteRanks body.siteList).idxOf i + 1⟩ := by
    rw [nameSites, ExprAt.siteList_relabelFrom, List.map_map, ← List.zipIdx_map_snd 0 body.siteList, List.map_map]
    rfl
  rw [h]
  refine ⟨rank_nodup (siteRanks_perm _) _ hl.symm, fun s hs => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
  rfl

def reduced {R : Type} (fuel : Nat) (owner : String) (older : R → Content.ContentTerm Empty) (raw : Content.ContentTerm R) :
    Except (LoadError W) ({infos : List (SiteName × Content.Info) // ∀ s ∈ raw.closeSites, (infos.lookup s).isSome} ×
      Content.ContentTerm Empty) := do
  let deep : LoadError W := ⟨s!"{owner}: reducing its body for its sites' digests nests deeper than {fuel} \
    steps", .engineLimit⟩
  match h : (Content.collect raw).mapM (Content.info fuel older) with
  | none => throw deep
  | some infos =>
    let some content := Content.reduce fuel (Content.inline older raw) | throw deep
    return (⟨infos, Content.infos_cover h⟩, content)

def _root_.Tazuna.Ir.Elab.Resolved.lift {G0 G : List Ty} {d0 : Defs T G0} {d : Defs T G} (pre : Defs.Prefix d0 d) : Resolved G0 → Resolved G
  | .prim p => .prim p
  | .global ⟨t, v⟩ => .global ⟨t, v.liftPre pre⟩

structure Build {c : LoadContext W} {T : TypeTable} {g : Bool} {G0 : List Ty} {base : Defs T G0} (bound : Nat)
    (s : LoadState c T g base) (F : List Ty → Type) where
  st : LoadState c T g base
  pre : Defs.Prefix s.defs st.defs
  fresh : ∀ e ∈ st.done, e ∈ s.done ∨ e.applied.global < bound
  val : F st.G

theorem fresh_trans {γ : Type} {d0 d1 d2 : List γ} {P : γ → Prop} (h2 : ∀ e ∈ d2, e ∈ d1 ∨ P e)
    (h1 : ∀ e ∈ d1, e ∈ d0 ∨ P e) : ∀ e ∈ d2, e ∈ d0 ∨ P e :=
  fun e he => (h2 e he).elim (h1 e) .inr

abbrev ZExpr (W : NodeRef → Prop) (k : Nat) (G : List Ty) := Typed.Expr (RefIn W) (Elab.Ref k × Resolved G) SurfaceTy

def Paired {k : Nat} {G : List Ty} (P : Fin k → List SurfaceTy → Ty → Prop) : Elab.Ref k × Resolved G → List SurfaceTy → Prop
  | (.prim p, .prim p'), _ => p = p'
  | (.global j, .global v), targs => P j targs v.1
  | (.prim _, .global _), _ | (.global _, .prim _), _ => False

def RefsOk {k : Nat} {G : List Ty} (P : Fin k → List SurfaceTy → Ty → Prop)
    (gs : List ((Elab.Ref k × Resolved G) × RefIn W × List SurfaceTy)) : Prop :=
  ∀ x ∈ gs, Paired P x.1 x.2.2

def liftPair {k : Nat} {G0 G : List Ty} {d0 : Defs T G0} {d : Defs T G} (pre : Defs.Prefix d0 d) :
    Elab.Ref k × Resolved G0 → Elab.Ref k × Resolved G := fun x => (x.1, x.2.lift pre)

section
variable {k : Nat} {P : Fin k → List SurfaceTy → Ty → Prop}

theorem RefsOk.append {G : List Ty} {a b : List ((Elab.Ref k × Resolved G) × RefIn W × List SurfaceTy)}
    (ha : RefsOk P a)
    (hb : RefsOk P b) : RefsOk P (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)

theorem RefsOk.lift {G0 G : List Ty} {d0 : Defs T G0} {d : Defs T G} (pre : Defs.Prefix d0 d)
    {gs : List ((Elab.Ref k × Resolved G0) × RefIn W × List SurfaceTy)} (h : RefsOk P gs) :
    RefsOk P (gs.map fun x => (liftPair pre x.1, x.2)) := fun x hx => by
  obtain ⟨⟨⟨r, r'⟩, pos, targs⟩, hy, rfl⟩ := List.mem_map.1 hx
  have := h _ hy
  cases r <;> cases r' <;> exact this

theorem fst_liftPair {G0 G : List Ty} {d0 : Defs T G0} {d : Defs T G} (pre : Defs.Prefix d0 d) :
    Prod.fst ∘ (liftPair (k := k) pre) = Prod.fst := rfl

theorem fst_liftPair_comp {α : Type} {G0 G : List Ty} {d0 : Defs T G0} {d : Defs T G} (pre : Defs.Prefix d0 d)
    (h : α → Elab.Ref k × Resolved G0) : Prod.fst ∘ (liftPair pre ∘ h) = Prod.fst ∘ h := rfl

end

def RefsR {k : Nat} (R : Fin k → List SurfaceTy → Prop) (gs : List (Elab.Ref k × RefIn W × List SurfaceTy)) : Prop :=
  ∀ x ∈ gs, ∀ j, x.1 = .global j → R j x.2.2

theorem RefsR.left {k : Nat} {R : Fin k → List SurfaceTy → Prop} {a b : List (Elab.Ref k × RefIn W × List SurfaceTy)}
    (h : RefsR R (a ++ b)) : RefsR R a := fun x hx => h x (List.mem_append_left _ hx)

theorem RefsR.right {k : Nat} {R : Fin k → List SurfaceTy → Prop} {a b : List (Elab.Ref k × RefIn W × List SurfaceTy)}
    (h : RefsR R (a ++ b)) : RefsR R b := fun x hx => h x (List.mem_append_right _ hx)

section Resolve
variable {c : LoadContext W} {T : TypeTable} {g : Bool} {G0 : List Ty} {base : Defs T G0} {k : Nat}
  {P : Fin k → List SurfaceTy → Ty → Prop} {R : Fin k → List SurfaceTy → Prop}
  (dem : (j : Fin k) → (targs : List SurfaceTy) → R j targs → RefIn W → (s : LoadState c T g base) →
    Except (LoadError W) (Build k s fun G => {v : AnyVar G // P j targs v.1}))

include dem

mutual
def resolveE (s : LoadState c T g base) (e : Typed.Expr (RefIn W) (Elab.Ref k) SurfaceTy) (hR : RefsR R e.globals) :
    Except (LoadError W) (Build k s fun G => {e' : ZExpr W k G // e'.mapRefs Prod.fst = e ∧ RefsOk P e'.globals}) :=
  match e with
  | .mk pos node => do
    let ⟨s', p, f, n, hn, ho⟩ ← resolveN s pos node hR
    pure ⟨s', p, f, .mk pos n, by simp only [Typed.Expr.mapRefs, hn], ho⟩
def resolveN (s : LoadState c T g base) (pos : RefIn W) (n : Typed.Node (RefIn W) (Elab.Ref k) SurfaceTy)
    (hR : RefsR R (Typed.Node.globals pos n)) :
    Except (LoadError W) (Build k s fun G => {n' : Typed.Node (RefIn W) (Elab.Ref k × Resolved G) SurfaceTy //
      n'.mapRefs Prod.fst = n ∧ RefsOk P (Typed.Node.globals pos n')}) :=
  match n with
  | .int t => pure ⟨s, .refl, fun _ he => .inl he, .int t, rfl, fun _ h => nomatch h⟩
  | .str t => pure ⟨s, .refl, fun _ he => .inl he, .str t, rfl, fun _ h => nomatch h⟩
  | .var n => pure ⟨s, .refl, fun _ he => .inl he, .var n, rfl, fun _ h => nomatch h⟩
  | .global (.prim p) targs => pure ⟨s, .refl, fun _ he => .inl he, .global (.prim p, .prim p) targs, rfl,
      fun x hx => by simp only [Typed.Node.globals, List.mem_singleton] at hx; subst hx; rfl⟩
  | .global (.global j) targs => do
    let ⟨s', p, f, v, hv⟩ ← dem j targs (hR _ List.mem_cons_self j rfl) pos s
    pure ⟨s', p, f, .global (.global j, .global v) targs, rfl,
      fun x hx => by simp only [Typed.Node.globals, List.mem_singleton] at hx; subst hx; exact hv⟩
  | .ctor ty v t args => do
    let ⟨s', p, f, as, has, ho⟩ ← resolveL s args hR
    pure ⟨s', p, f, .ctor ty v t as, by simp only [Typed.Node.mapRefs, has], ho⟩
  | .field r l => do
    let ⟨s', p, f, r', hr, ho⟩ ← resolveE s r hR
    pure ⟨s', p, f, .field r' l, by simp only [Typed.Node.mapRefs, hr], ho⟩
  | .index e i => do
    let ⟨s', p, f, e', he, ho⟩ ← resolveE s e hR
    pure ⟨s', p, f, .index e' i, by simp only [Typed.Node.mapRefs, he], ho⟩
  | .update ty v r fs => do
    let ⟨s1, p1, f1, r', hr, ho1⟩ ← resolveE s r hR.left
    let ⟨s2, p2, f2, fs', hfs, ho2⟩ ← resolveO s1 fs hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .update ty v (r'.mapRefs (liftPair p2)) fs', by
      simp only [Typed.Node.mapRefs, Typed.Expr.mapRefs_mapRefs, fst_liftPair, hr, hfs], by
      simp only [Typed.Node.globals, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
  | .call f args => do
    let ⟨s1, p1, f1, f', hf, ho1⟩ ← resolveE s f hR.left
    let ⟨s2, p2, f2, as, has, ho2⟩ ← resolveL s1 args hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .call (f'.mapRefs (liftPair p2)) as, by
      simp only [Typed.Node.mapRefs, Typed.Expr.mapRefs_mapRefs, fst_liftPair, hf, has], by
      simp only [Typed.Node.globals, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
  | .lam ps b => do
    let ⟨s', p, f, b', hb, ho⟩ ← resolveE s b hR
    pure ⟨s', p, f, .lam ps b', by simp only [Typed.Node.mapRefs, hb], ho⟩
  | .block stmts => do
    let ⟨s', p, f, ss, hss, ho⟩ ← resolveS s stmts hR
    pure ⟨s', p, f, .block ss, by simp only [Typed.Node.mapRefs, hss], ho⟩
  | .case ss ty cs => do
    let ⟨s1, p1, f1, ss', hss, ho1⟩ ← resolveL s ss hR.left
    let ⟨s2, p2, f2, cs', hcs, ho2⟩ ← resolveC s1 cs hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .case (Typed.Expr.mapRefss (liftPair p2) ss') ty cs', by
      simp only [Typed.Node.mapRefs, Typed.Expr.mapRefss_mapRefss, fst_liftPair, hss, hcs], by
      simp only [Typed.Node.globals, Typed.Expr.globalss_mapRefs]; exact (ho1.lift p2).append ho2⟩
  | .list t items => do
    let ⟨s', p, f, is, his, ho⟩ ← resolveL s items hR
    pure ⟨s', p, f, .list t is, by simp only [Typed.Node.mapRefs, his], ho⟩
  | .tuple items => do
    let ⟨s', p, f, is, his, ho⟩ ← resolveL s items hR
    pure ⟨s', p, f, .tuple is, by simp only [Typed.Node.mapRefs, his], ho⟩
  | .bin op l r => do
    let ⟨s1, p1, f1, l', hl, ho1⟩ ← resolveE s l hR.left
    let ⟨s2, p2, f2, r', hr, ho2⟩ ← resolveE s1 r hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .bin op (l'.mapRefs (liftPair p2)) r', by
      simp only [Typed.Node.mapRefs, Typed.Expr.mapRefs_mapRefs, fst_liftPair, hl, hr], by
      simp only [Typed.Node.globals, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
  | .un op e => do
    let ⟨s', p, f, e', he, ho⟩ ← resolveE s e hR
    pure ⟨s', p, f, .un op e', by simp only [Typed.Node.mapRefs, he], ho⟩
def resolveL (s : LoadState c T g base) (es : List (Typed.Expr (RefIn W) (Elab.Ref k) SurfaceTy))
    (hR : RefsR R (Typed.Expr.globalss es)) :
    Except (LoadError W) (Build k s fun G => {es' : List (ZExpr W k G) //
      Typed.Expr.mapRefss Prod.fst es' = es ∧ RefsOk P (Typed.Expr.globalss es')}) :=
  match es with
  | [] => pure ⟨s, .refl, fun _ he => .inl he, [], rfl, fun _ h => nomatch h⟩
  | e :: es => do
    let ⟨s1, p1, f1, e', he, ho1⟩ ← resolveE s e hR.left
    let ⟨s2, p2, f2, es', hes, ho2⟩ ← resolveL s1 es hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, e'.mapRefs (liftPair p2) :: es', by
      simp only [Typed.Expr.mapRefss, Typed.Expr.mapRefs_mapRefs, fst_liftPair, he, hes], by
      simp only [Typed.Expr.globalss, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
def resolveO (s : LoadState c T g base) (es : List (Option (Typed.Expr (RefIn W) (Elab.Ref k) SurfaceTy)))
    (hR : RefsR R (Typed.Expr.globalsOpts es)) :
    Except (LoadError W) (Build k s fun G => {es' : List (Option (ZExpr W k G)) //
      Typed.Expr.mapRefOpts Prod.fst es' = es ∧ RefsOk P (Typed.Expr.globalsOpts es')}) :=
  match es with
  | [] => pure ⟨s, .refl, fun _ he => .inl he, [], rfl, fun _ h => nomatch h⟩
  | none :: es => do
    let ⟨s', p, f, es', hes, ho⟩ ← resolveO s es hR
    pure ⟨s', p, f, none :: es', by simp only [Typed.Expr.mapRefOpts, hes], ho⟩
  | some e :: es => do
    let ⟨s1, p1, f1, e', he, ho1⟩ ← resolveE s e hR.left
    let ⟨s2, p2, f2, es', hes, ho2⟩ ← resolveO s1 es hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, some (e'.mapRefs (liftPair p2)) :: es', by
      simp only [Typed.Expr.mapRefOpts, Typed.Expr.mapRefs_mapRefs, fst_liftPair, he, hes], by
      simp only [Typed.Expr.globalsOpts, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
def resolveS (s : LoadState c T g base) (ss : List (Typed.Stmt (RefIn W) (Elab.Ref k) SurfaceTy))
    (hR : RefsR R (Typed.Stmt.globalss ss)) :
    Except (LoadError W) (Build k s fun G => {ss' : List (Typed.Stmt (RefIn W) (Elab.Ref k × Resolved G) SurfaceTy) //
      Typed.Stmt.mapRefss Prod.fst ss' = ss ∧ RefsOk P (Typed.Stmt.globalss ss')}) :=
  match ss with
  | [] => pure ⟨s, .refl, fun _ he => .inl he, [], rfl, fun _ h => nomatch h⟩
  | .let_ pos pat v :: ss => do
    let ⟨s1, p1, f1, v', hv, ho1⟩ ← resolveE s v hR.left
    let ⟨s2, p2, f2, ss', hss, ho2⟩ ← resolveS s1 ss hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .let_ pos pat (v'.mapRefs (liftPair p2)) :: ss', by
      simp only [Typed.Stmt.mapRefss, Typed.Expr.mapRefs_mapRefs, fst_liftPair, hv, hss], by
      simp only [Typed.Stmt.globalss, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
  | .expr v :: ss => do
    let ⟨s1, p1, f1, v', hv, ho1⟩ ← resolveE s v hR.left
    let ⟨s2, p2, f2, ss', hss, ho2⟩ ← resolveS s1 ss hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .expr (v'.mapRefs (liftPair p2)) :: ss', by
      simp only [Typed.Stmt.mapRefss, Typed.Expr.mapRefs_mapRefs, fst_liftPair, hv, hss], by
      simp only [Typed.Stmt.globalss, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
def resolveC (s : LoadState c T g base) (cs : List (Typed.Clause (RefIn W) (Elab.Ref k) SurfaceTy))
    (hR : RefsR R (Typed.Clause.globalss cs)) :
    Except (LoadError W) (Build k s fun G => {cs' : List (Typed.Clause (RefIn W) (Elab.Ref k × Resolved G) SurfaceTy) //
      Typed.Clause.mapRefss Prod.fst cs' = cs ∧ RefsOk P (Typed.Clause.globalss cs')}) :=
  match cs with
  | [] => pure ⟨s, .refl, fun _ he => .inl he, [], rfl, fun _ h => nomatch h⟩
  | .mk alts none b :: cs => do
    let ⟨s1, p1, f1, b', hb, ho1⟩ ← resolveE s b hR.left
    let ⟨s2, p2, f2, cs', hcs, ho2⟩ ← resolveC s1 cs hR.right
    pure ⟨s2, p1.trans p2, fresh_trans f2 f1, .mk alts none (b'.mapRefs (liftPair p2)) :: cs', by
      simp only [Typed.Clause.mapRefss, Typed.Expr.mapRefs_mapRefs, fst_liftPair, hb, hcs], by
      simp only [Typed.Clause.globalss, Typed.Expr.globals_mapRefs]; exact (ho1.lift p2).append ho2⟩
  | .mk alts (some g) b :: cs => do
    let ⟨s1, p1, f1, g', hg, ho1⟩ ← resolveE s g hR.left.left
    let ⟨s2, p2, f2, b', hb, ho2⟩ ← resolveE s1 b hR.left.right
    let ⟨s3, p3, f3, cs', hcs, ho3⟩ ← resolveC s2 cs hR.right
    pure ⟨s3, (p1.trans p2).trans p3, fresh_trans f3 (fresh_trans f2 f1),
      .mk alts (some ((g'.mapRefs (liftPair p2)).mapRefs (liftPair p3))) (b'.mapRefs (liftPair p3)) :: cs', by
      simp only [Typed.Clause.mapRefss, Typed.Expr.mapRefs_mapRefs, fst_liftPair_comp, fst_liftPair, hg, hb, hcs], by
      simp only [Typed.Clause.globalss, Typed.Expr.globals_mapRefs]
      exact (((ho1.lift p2).lift p3).append (ho2.lift p3)).append ho3⟩
end

end Resolve

theorem LoadState.glob_none {c : LoadContext W} {T : TypeTable} {g : Bool} {G0 : List Ty} {base : Defs T G0}
    {st : LoadState c T g base} {i : Nat} {args : List Ty} (h : st.glob i args = none) : ∀ e ∈ st.done, e.applied ≠ ⟨i, args⟩ := by
  intro e he hk
  unfold LoadState.glob at h
  split at h
  · cases h
  · rename_i hf
    have := List.find?_eq_none.1 hf e he
    obtain ⟨⟨m, a⟩, _⟩ := e
    obtain ⟨rfl, rfl⟩ := Applied.mk.inj hk
    simp [Ty_sames_self] at this

def toTysBuilt {T : TypeTable} {g : Bool} {G : List Ty} (cx : ElabContext W T g G)
    (hc : g = true → ∀ p ∈ cx.σ, p.2.Built T) : (ss : List SurfaceTy) → (∀ s ∈ ss, Conv cx s) →
    {us : List Ty // (∀ u ∈ us, Ty.Ok T g u ∧ (g = true → u.Built T) ∧ u.keptFree = true) ∧
      ss.mapM (toTy T cx.σ) = .ok us}
  | [], _ => ⟨[], (fun _ h => by cases h), rfl⟩
  | s :: ss, hcs =>
    let p : {u : Ty // (Ty.Ok T g u ∧ (g = true → u.Built T) ∧ u.keptFree = true) ∧ toTy T cx.σ s = .ok u} :=
      match h : toTy T cx.σ s with
      | .ok u => ⟨u, ⟨toTy_closed (ok_closed T g) cx.σOk s h,
          fun hg => toTy_closed (built_closed T) (hc hg) s h, toTy_closed (keptFree_closed T) cx.σFree s h⟩, rfl⟩
      | .error _ => absurd (hcs s List.mem_cons_self) fun ⟨_, hu⟩ => by rw [h] at hu; cases hu
    let ⟨u, hu, hs⟩ := p
    let ⟨us, hus, hss⟩ := toTysBuilt cx hc ss fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    ⟨u :: us, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · exact hus x hx, List.mapM_except_cons.2 ⟨u, us, hs, hss, rfl⟩⟩

theorem paired_typed {k : Nat} {G : List Ty} {T : TypeTable} {σ : List (String × Ty)} {sigAt : Fin k → Option Sig}
    (x : (Elab.Ref k × Resolved G) × RefIn W × List SurfaceTy)
    (h : Paired (fun j targs t => ∀ s, Typed.refO T sigAt (.global j) targs s → Fits T σ t s) x.1 x.2.2) :
    ∀ s, Typed.refO T sigAt x.1.1 x.2.2 s → Resolved.Typed T σ x.1.2 x.2.2 s := by
  obtain ⟨⟨r, r'⟩, pos, targs⟩ := x
  cases r <;> cases r' <;> simp only [Paired] at h
  · subst h; exact fun s hs => hs
  · rename_i v; obtain ⟨t, v⟩ := v; exact h

theorem scFits_written {T : TypeTable} {σ : List (String × Ty)} : {ps : List (String × SurfaceTy)} →
    {tys : List Ty} → {sc : Typed.Sc} → (ps.map (·.2)).mapM (toTy T σ) = .ok tys → Infer.Written sc ps →
    ScFits T σ ((ps.map (·.1)).zip tys) sc
  | [], tys, [], h, _ => by simp [pure, Except.pure] at h; subst h; trivial
  | (n, ty) :: ps, tys, (m, s) :: sc, h, ⟨hnm, hs, hw⟩ => by
    obtain ⟨u, us, hu, hus, rfl⟩ := List.mapM_except_cons.1 h
    exact ⟨hnm.symm, by rw [hs (toTy_holeFree ty hu)]; exact Fits.of_toTy hu, scFits_written hus hw⟩

def demand {T : TypeTable} {gr : Bool} {G0 : List Ty} {base : Defs T G0} (hT : TableOk T)
    (c : LoadContext W) (hcT : c.types = T) (i : Nat) (hi : i < c.n) (args : List Ty)
    (hargs : ∀ a ∈ args, Ty.Ok T gr a) (hfree : ∀ a ∈ args, a.keptFree = true)
    (hcanon : gr = true → ∀ a ∈ args, a.Built T) (hlen : args.length = (c.globals.get i hi).sig.tvars.length)
    (st : LoadState c T gr base) :
    Except (LoadError W) (Build (i + 1) st fun G => {v : AnyVar G // c.TypeAt T i args v.1}) := do
  match hglob : st.glob i args with
  | some ⟨t, v, ⟨ht⟩⟩ => return ⟨st, .refl, fun _ h => .inl h, ⟨t, v⟩, ht⟩
  | none =>
  let g := c.globals.get i hi
  let σ := g.sig.tvars.zip args
  have hσ : ∀ p ∈ σ, Ty.Ok T gr p.2 := fun p hp => hargs p.2 (List.of_mem_zip hp).2
  have hσf : ∀ p ∈ σ, p.2.keptFree = true := fun p hp => hfree p.2 (List.of_mem_zip hp).2
  have hσc : gr = true → ∀ p ∈ σ, p.2.Built T := fun hg p hp => hcanon hg p.2 (List.of_mem_zip hp).2
  have hconv : ∀ t, WfTy T (· ∈ g.sig.tvars) false t → ∃ u, toTy T σ t = .ok u := fun t ht =>
    toTy_ok (fun n hn => let ⟨u, _, h⟩ := Infer.lookup_zip_mem _ _ hn hlen.symm; ⟨u, h⟩) t ht
  let name := g.name
  let cxAt (s : LoadState c T gr base) : ElabContext W T gr s.G :=
    { σ, table := hT, σOk := hσ, σFree := hσf, globals := s.ok.globals }
  let P (j : Fin i) (targs : List SurfaceTy) (t : Ty) : Prop :=
    ∀ s, Typed.refO T g.sigAt (.global j) targs s → Fits T σ t s
  let R (j : Fin i) (targs : List SurfaceTy) : Prop :=
    (∀ t ∈ targs, ∃ u, toTy T σ t = .ok u) ∧ ∃ s, Typed.refO T g.sigAt (.global j) targs s
  let dem (j : Fin i) (targs : List SurfaceTy) (hR : R j targs) (_ : RefIn W) (s : LoadState c T gr base) :
      Except (LoadError W) (Build i s fun G => {v : AnyVar G // P j targs v.1}) := do
    let ⟨args', hargs', hmap⟩ := toTysBuilt (cxAt s) hσc targs hR.1
    have hlen' : args'.length = (c.globals.get j (Nat.lt_trans j.isLt hi)).sig.tvars.length := by
      obtain ⟨_, sig, hsig, hl, -⟩ := hR.2
      rw [c.aligned i hi j] at hsig
      cases hsig
      rw [List.mapM_except_length targs hmap, hl]
    let ⟨s', p, f, v, hv⟩ ← demand hT c hcT j (Nat.lt_trans j.isLt hi) args' (fun a ha => (hargs' a ha).1)
      (fun a ha => (hargs' a ha).2.2) (fun hg a ha => (hargs' a ha).2.1 hg) hlen' s
    pure ⟨s', p, fun e he => (f e he).imp_right fun h => by have := j.isLt; omega, v, fun s' ⟨sig, hsig, _, hinst⟩ => by
      rw [c.aligned i hi j] at hsig
      cases hsig
      obtain ⟨_, hty⟩ := hv
      exact Fits.of_toTy (toTy_instOf hmap _ hinst hty)⟩
  let owner := applied name (args.attach.map fun ⟨a, ha⟩ => showTy T a (hargs a ha).within)
  have hown : c.OwnerOf T ⟨i, args⟩ owner := ⟨hi, fun a ha => (hargs a ha).within, rfl⟩
  have htyped : g.body.Typed T g.sigAt := hcT ▸ g.typed
  have hwf : g.body.Wf T g.sig.tvars := hcT ▸ g.wf
  have hsigTy := g.sigTy
  have refsR : ∀ {e : Typed.Expr (RefIn W) (Elab.Ref i) SurfaceTy} {sc : Typed.Sc} {t : SurfaceTy},
      e.AllTys (WfTy T (· ∈ g.sig.tvars) false) → Typed.HasTy T (Typed.refO T g.sigAt) sc e t → RefsR R e.globals :=
    fun hw ht x hx j hj => ⟨fun u hu => hconv u (Typed.Expr.allTys_globals _ hw x hx u hu), by
      obtain ⟨s, h⟩ := Typed.HasTy.refs _ _ _ ht x hx
      rw [hj] at h
      exact ⟨s, h⟩⟩
  have convs : ∀ {G : List Ty} {e : Typed.Expr (RefIn W) (Elab.Ref i) SurfaceTy} {b : ZExpr W i G}, b.mapRefs Prod.fst = e →
      e.AllTys (WfTy T (· ∈ g.sig.tvars) false) → (b.mapRefs Prod.snd).AllTys fun t => ∃ u, toTy T σ t = .ok u := by
    intro G e b hb hw
    rw [Typed.Expr.allTys_mapRefs]
    rw [← hb, Typed.Expr.allTys_mapRefs] at hw
    exact Typed.Expr.allTys_mono (fun t ht => hconv t ht) b hw
  have transport : ∀ {G : List Ty} (b : ZExpr W i G) (sc : Typed.Sc) (t : SurfaceTy), RefsOk P b.globals →
      Typed.HasTy T (Typed.refO T g.sigAt) sc (b.mapRefs Prod.fst) t →
      Typed.HasTy T (Resolved.Typed T σ) sc (b.mapRefs Prod.snd) t := fun b sc t hok h =>
    (Typed.HasTy.mapRefs _ _ sc b t).2 (Typed.HasTy.mono sc b t (fun x hx => paired_typed x (hok x hx))
      ((Typed.HasTy.mapRefs _ _ sc b t).1 h))
  let ⟨st', pre, fr, t, body, hbody, hty⟩ ← (match hgb : g.body with
    | .fn params ret b0 => do
      have hty0 : ∃ sc t, Infer.Written sc (params.map (·.2)) ∧ Typed.HasTy T (Typed.refO T g.sigAt) sc b0 t ∧
          (ret.holeFree = true → t = ret) := by
        rw [hgb] at htyped; exact htyped
      have hw0 : (∀ ty ∈ ret :: params.map (·.2.2), WfTy T (· ∈ g.sig.tvars) false ty) ∧
          b0.AllTys (WfTy T (· ∈ g.sig.tvars) false) := by
        rw [hgb] at hwf; exact hwf
      let ⟨st, pre, fr, b, hb, hok⟩ ← resolveE dem st b0
        (by obtain ⟨_, _, _, h, -⟩ := hty0; exact refsR hw0.2 h)
      let e ← inGlobal name do
        let cx := cxAt st
        let ⟨tys, hl, htys, hmap⟩ := toTysAt cx (params.map (·.2.2)) fun t ht =>
          hconv t (hw0.1 t (List.mem_cons_of_mem _ ht))
        let ⟨rt, hrt, hrtt⟩ := toTyAt cx ret (hconv ret (hw0.1 ret List.mem_cons_self))
        let pl : Locals := (params.map (·.2.1)).zip tys
        have hl' : tys.length = (params.map (·.2.1)).length := by simpa using hl
        have hpl : ScopeWithin T gr pl := fun u hu => by rw [ctx_zip hl'] at hu; exact htys u hu
        have hfit : ∃ sc, ScopeFits T cx.σ pl sc ∧
            Typed.HasTy T (Resolved.Typed T cx.σ) sc (b.mapRefs Prod.snd) ret := by
          obtain ⟨sc, t, hw, h, hret⟩ := hty0
          rw [← hb, hret (toTy_holeFree ret hrtt)] at h
          have hmap' : ((params.map (·.2)).map (·.2)).mapM (toTy T cx.σ) = .ok tys := by
            rw [List.map_map]; exact hmap
          have hf := scFits_written hmap' hw
          have hf2 : ScopeFits T cx.σ pl sc := by
            have := hf.fits (ScopeFits.nil (T := T) (σ := cx.σ))
            rw [List.append_nil, List.append_nil, List.map_map] at this
            exact this
          exact ⟨sc, hf2, transport b sc ret hok h⟩
        let handle : Option HandleName := if params.isEmpty then handleName? name else none
        let ⟨bt, be, hbe, hbp⟩ ← elabBody cx handle pl hpl (b.mapRefs Prod.snd)
          ⟨convs hb hw0.2, by obtain ⟨sc, hf, h⟩ := hfit; exact ⟨sc, ret, hf, h⟩⟩
        have hbt : bt = rt := by obtain ⟨sc, hf, h⟩ := hfit; exact (hbp sc ret hf h).eq hrtt
        have hbe := (ExprAt.all_castTy hbt be).2 hbe
        let be := be.castTy hbt
        have hc : ctx pl = tys ++ [] := by rw [ctx_zip hl', List.append_nil]
        pure (⟨.fn tys rt, .lam (hc ▸ be), ⟨Ty.ok_fn.2 ⟨htys, hrt⟩, (ExprAt.all_cast hc be).2 hbe⟩, by
          rw [hgb] at hsigTy
          rw [show g.sig.ty = _ from hsigTy, toTy_fn, hmap, hrtt]; rfl⟩ :
          Out W T gr st.G [] fun t => toTy T σ g.sig.ty = .ok t)
      pure ⟨st, pre, fr, e⟩
    | .const s v0 => do
      have hty0 : ∃ sc, Infer.Written sc [] ∧ Typed.HasTy T (Typed.refO T g.sigAt) sc v0 s := by
        rw [hgb] at htyped; exact htyped
      have hw0 : WfTy T (· ∈ g.sig.tvars) false s ∧ v0.AllTys (WfTy T (· ∈ g.sig.tvars) false) := by
        rw [hgb] at hwf; exact hwf
      let ⟨st, pre, fr, v, hv, hok⟩ ← resolveE dem st v0
        (by obtain ⟨_, _, h⟩ := hty0; exact refsR hw0.2 h)
      let e ← inGlobal name do
        let cx := cxAt st
        let ⟨want, hw, hwt⟩ := toTyAt cx s (hconv s hw0.1)
        have hfit : Typed.HasTy T (Resolved.Typed T cx.σ) [] (v.mapRefs Prod.snd) s := by
          obtain ⟨sc, hw, h⟩ := hty0
          rw [← hv] at h
          match sc, hw with
          | [], _ => exact transport v [] s hok h
        let ⟨vt, ve, hve, hvp⟩ ← elabExpr cx [] (fun _ h => by cases h) (v.mapRefs Prod.snd)
          ⟨convs hv hw0.2, [], s, ScopeFits.nil, hfit⟩
        have hvt : vt = want := (hvp [] s ScopeFits.nil hfit).eq hwt
        have hve := (ExprAt.all_castTy hvt ve).2 hve
        let ve := ve.castTy hvt
        pure (⟨want, ve, hve, by rw [hgb] at hsigTy; rw [show g.sig.ty = s from hsigTy]; exact hwt⟩ :
          Out W T gr st.G [] fun t => toTy T σ g.sig.ty = .ok t)
      pure ⟨st, pre, fr, e⟩ : Except (LoadError W) (Build i st fun G => Out W T gr G [] fun t => toTy T σ g.sig.ty = .ok t))
  have hnew : ∀ e ∈ st'.done, e.applied ≠ ⟨i, args⟩ := fun e he hk =>
    (fr e he).elim (fun h => LoadState.glob_none hglob e h hk) fun h => by rw [hk] at h; exact Nat.lt_irrefl _ h
  let body0 := body
  let body := nameSites owner body0
  have hbody : body.All (Ty.Ok T gr) := ExprAt.all_relabelFrom _ 0 body0 hbody
  have hnames := nameSites_names owner body0
  let raw := Content.ofExpr (·.toSiteName) c.types.keys body
  let older (r : AnyVar st'.G) : Content.ContentTerm Empty := r.2.entry st'.content
  let (⟨infos, hinfos⟩, content) ← reduced Content.depth owner older raw
  let f := fun (s : NamedSite W) hs =>
    let i := (infos.lookup s.toSiteName).get (hinfos _ (Content.closeSites_ofExpr (·.toSiteName) c.types.keys body s hs))
    { s.toSiteName with digest := i.digest, label := i.label, ref := s.ref.ref }
  have hbody := ExprAt.all_mapSitesIn _ body f hbody
  have hsl : (body.mapSitesIn (·.ref) f).siteList.map SiteId.toSiteName = body.siteList.map (·.toSiteName) :=
    ExprAt.siteList_mapSitesIn _ _ body f fun _ _ => rfl
  have hplaced : (body.mapSitesIn (·.ref) f).Placed W :=
    ExprAt.placed_mapSitesIn (·.holds) body f fun s _ => s.ref.holds
  let body := body.mapSitesIn (·.ref) f
  let next : LoadState c T gr base :=
    { G := t :: st'.G, defs := .snoc st'.defs t body, pre := Defs.Prefix.snoc st'.pre t body,
      done := ⟨⟨i, args⟩, st'.G.length, t⟩ :: st'.done, content := (content, st'.content),
      doneAt := fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · simp
        · have h := st'.doneAt e he
          rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
          exact h,
      doneTy := fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨hi, hty⟩
        · exact st'.doneTy e he,
      sitesNodup := fun hg => by
        simp only [Defs.siteNames]
        rw [hsl]
        refine List.nodup_append.2 ⟨st'.sitesNodup hg, hnames.1, fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨e, he, hoe⟩ := st'.sitesOwned hg x hx
        rw [hnames.2 x hy] at hoe
        exact hnew e he (c.owner_inj hT hoe hown (st'.doneBuilt hg e he) (hcanon hg)),
      sitesOwned := fun hg x hx => by
        simp only [Defs.siteNames, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨e, he, hoe⟩ := st'.sitesOwned hg x hx
          exact ⟨e, List.mem_cons_of_mem _ he, hoe⟩
        · rw [hsl] at hx
          exact ⟨⟨⟨i, args⟩, st'.G.length, t⟩, List.mem_cons_self, by rw [hnames.2 x hx]; exact hown⟩,
      doneBuilt := fun hg e he => by
        rcases List.mem_cons.1 he with rfl | he
        · exact hcanon hg
        · exact st'.doneBuilt hg e he,
      names := (owner, st'.names), ok := ⟨st'.ok, hbody⟩, placed := ⟨st'.placed, hplaced⟩ }
  return ⟨next, pre.trans (.snoc .refl t body), fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr (Nat.lt_succ_self _)
    · exact (fr e he).imp_right fun h => Nat.lt_succ_of_lt h, ⟨t, .here⟩, ⟨hi, hty⟩⟩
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
      (fin'.map (·.name)).Nodup ∧ ∀ x ∈ fin', x ∈ fin ∨ (x.name ∉ path ∧ x ∈ written) := by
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
        (c.map (·.name)).Nodup ∧ ∀ x ∈ c, x ∈ fin ∨ (x.name ∉ g.name :: path ∧ x ∈ written)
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
        rcases hI.2 x hx with hx' | ⟨hx', -⟩
        · exact hany (List.any_eq_true.2 ⟨x, hx', by simp [he]⟩)
        · exact hx' (by simp [he])
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr ⟨hg, hw⟩
        · rcases hI.2 x hx with hx' | ⟨hx', hxw⟩
          · exact .inl hx'
          · exact .inr ⟨fun hp => hx' (List.mem_cons_of_mem _ hp), hxw⟩

theorem order_spec {written ordered : List (Written W)}
    (h : order written = .ok ordered) : (ordered.map (·.name)).Nodup ∧ ∀ x ∈ ordered, x ∈ written := by
  unfold order at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i fin hfold
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := foldlM_inv (fun c : List (Written W) => (c.map (·.name)).Nodup ∧ ∀ x ∈ c, x ∈ written) written.attach
      (fun c a _ hc c' hstep => by
        obtain ⟨g, hg⟩ := a
        obtain ⟨hn, hx⟩ := order_visit written [] c g (by simp) hg c' hstep hc.1
        exact ⟨hn, fun x hxm => (hx x hxm).elim (hc.2 x) (·.2)⟩) [] fin hfold ⟨List.nodup_nil, fun x hx => by cases hx⟩
    exact ⟨by rw [List.map_reverse]; exact List.pairwise_reverse.2 (this.1.imp fun h => Ne.symm h),
      fun x hx => this.2 x (List.mem_reverse.1 hx)⟩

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
  (hσ : ∀ q ∈ σ, q.2.Written T.size m ∧ q.2.requestsOk = true ∧ q.2.declOk T.toList = true ∧
    q.2.surfOk = true ∧ q.2.keptFree = true)
  (err : String → LoadError W)

abbrev FieldOk (f : Field Ty) : Prop :=
  f.ty.Written T.size m ∧ f.ty.requestsOk = true ∧ f.ty.declOk T.toList = true ∧
    f.ty.surfOk = true ∧ f.ty.keptFree = true

def buildFields : (fs : List (Option String × Surface.SurfaceTy)) →
    Except (LoadError W) {ys : List (Field Ty) // ys.map (·.label) = fs.map (·.1) ∧ ∀ f ∈ ys, FieldOk T m f}
  | [] => pure ⟨[], rfl, fun _ h => by cases h⟩
  | (l, s) :: fs => do
    let ⟨ty, hty⟩ ← match h : toTy T σ s with
      | .ok ty => pure (⟨ty, toTy_written (fun q hq => (hσ q hq).1) s h,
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

/-- The declarations `rest` writes pushed onto the table `T` in order, each read against the table before it, so each
field type names only declarations already in the table, each at its arity (`Ty.declOk`). A definition naming one not
yet pushed fails as naming an unknown type. `user` lists the declarations pushed so far. -/
def appendTypes (err : Surface.TypeDef (RefIn W) → String → LoadError W) :
    (T : TypeTable) → (user : List (TypeDecl × RefIn W)) → TableOk T → (rest : List (Surface.TypeDef (RefIn W))) →
    (∀ t ∈ rest, qualifiedName t.name = true ∧ ownedByTazuna t.name = false ∧ builtinName t.name = false) →
    (T.toList.map (·.name) ++ rest.map (·.name)).Nodup →
    Except (LoadError W) {r : TypeTable × List (TypeDecl × RefIn W) // TableOk r.1}
  | T, user, hT, [], _, _ => pure ⟨(T, user), hT⟩
  | T, user, hT, t :: rest, hnamed, hnd => do
    if let some p := nodup t.params then throw (err t s!"type parameter {p} is declared twice")
    let ⟨hn⟩ ← match h : nodup (t.variants.map (·.1)) with
      | some v => throw (err t s!"variant {v} is declared twice")
      | none => pure (PLift.up (nodup_none h))
    let ⟨ha⟩ ← match h : nodup (t.variants.map (atomName ·.1)) with
      | some a => throw (err t s!"two variants have the Erlang atom {a}")
      | none => pure (PLift.up (nodup_none h))
    let σ := t.params.zipIdx.map fun (p, k) => (p, Ty.param k)
    have hσ : ∀ q : String × Ty, q ∈ σ → q.2.Written T.size t.params.length ∧ q.2.requestsOk = true ∧
        q.2.declOk T.toList = true ∧ q.2.surfOk = true ∧ q.2.keptFree = true :=
      fun q hq => by
        obtain ⟨⟨p, k⟩, hk, rfl⟩ := List.mem_map.1 hq
        exact ⟨⟨rfl, by simpa [Ty.paramsBelow] using (List.mem_zipIdx hk).2.1⟩, rfl, rfl, rfl, rfl⟩
    let ⟨vs, hshape, hvs⟩ ← buildVariants T σ t.params.length hσ (err t) t.variants
    let d : TypeDecl := { name := t.name, params := t.params, variants := vs }
    have hnames : vs.map (·.name) = t.variants.map (·.1) := by
      have := congrArg (List.map Prod.fst) hshape; simpa [List.map_map, Function.comp_def] using this
    have hdist : d.Distinct := by
      refine ⟨by simpa [d, hnames] using hn, ?_, fun v hv => (hvs v hv).2⟩
      have := congrArg (List.map (atomName ·)) hnames
      simp only [List.map_map, Function.comp_def] at this
      simpa [d, this] using ha
    have hp : d.paramsBelow = true := TypeDecl.paramsBelow_iff.2 fun v hv f hf => ((hvs v hv).1 f hf).1.2
    have hb : d.namesBelow T.size = true := TypeDecl.namesBelow_iff.2 fun v hv f hf => ((hvs v hv).1 f hf).1.1
    have hlist : (T.push ⟨d, hdist, hp, hb⟩).toList = T.toList ++ [d] := TypeTable.toList_push
    have hpre : T.toList <+: T.toList ++ [d] := List.prefix_append _ _
    have hmem : ∀ d' ∈ T.toList ++ [d], d' ∈ T.toList ∨ d' = d := fun d' hd' =>
      (List.mem_append.1 hd').imp id List.mem_singleton.1
    have hnd' : ((T.toList ++ [d]).map (·.name) ++ rest.map (·.name)).Nodup := by
      simpa [d, List.map_append, List.append_assoc] using hnd
    have hT' : TableOk (T.push ⟨d, hdist, hp, hb⟩) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [hlist]
      · intro d' hd' v hv f hf
        rcases hmem d' hd' with hd' | rfl
        · obtain ⟨h3, h5, h6, h7⟩ := hT.fields d' hd' v hv f hf
          exact ⟨h3, Ty.declOk_mono hpre _ h5, h6, h7⟩
        · obtain ⟨-, h3, h5, h6, h7⟩ := (hvs v hv).1 f hf
          exact ⟨h3, Ty.declOk_mono hpre _ h5, h6, h7⟩
      · exact (List.nodup_append.1 hnd').1
      · intro d' hd'
        rcases hmem d' hd' with hd' | rfl
        · exact hT.named d' hd'
        · exact .inr (hnamed t List.mem_cons_self)
    appendTypes err (T.push ⟨d, hdist, hp, hb⟩) (user ++ [(d, t.pos)]) hT' rest
      (fun t' ht' => hnamed t' (List.mem_cons_of_mem _ ht')) (by rw [hlist]; exact hnd')

def userTypes (types : List (Surface.TypeDef (RefIn W))) : Except (LoadError W)
    {r : TypeTable × List (TypeDecl × RefIn W) // TableOk r.1} := do
  let err (t : Surface.TypeDef (RefIn W)) (msg : String) : LoadError W := .bugAt t.pos s!"{t.name}: {msg}"
  let ⟨hnew⟩ ← match h : types.find? (fun t => (prelude.map (·.name)).contains t.name) with
    | some t => throw (err t "this type is built in")
    | none => pure (PLift.up (List.find?_eq_none.1 h))
  let ⟨order, hord⟩ ← typeOrder err types
  let ⟨hlean⟩ ← match h : types.find? (fun t => builtinName t.name || ownedByTazuna t.name) with
    | some t => throw (err t "this type belongs to Lean")
    | none => pure (PLift.up (List.find?_eq_none.1 h))
  let ⟨hqual⟩ ← match h : types.find? (!qualifiedName ·.name) with
    | some t => throw (err t "the name is not a qualified Gleam name")
    | none => pure (PLift.up (List.find?_eq_none.1 h))
  have hnamed : ∀ t ∈ order.map Subtype.val, qualifiedName t.name = true ∧ ownedByTazuna t.name = false ∧
      builtinName t.name = false := fun t ht => by
    obtain ⟨⟨t, htm⟩, -, rfl⟩ := List.mem_map.1 ht
    have h1 := hlean t htm
    have h2 := hqual t htm
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true'] at h1 h2
    exact ⟨by simpa using h2, h1.2, h1.1⟩
  have hstart : (TypeTable.ofPrelude.toList.map TypeDecl.name ++ (order.map Subtype.val).map
      (fun t : Surface.TypeDef (RefIn W) => t.name)).Nodup := by
    rw [TypeTable.ofPrelude, TypeTable.toList_ofList, List.map_map]
    refine List.nodup_append.2 ⟨by decide, hord, fun a ha b hb hab => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    have hx : x.1.name ∈ prelude.map (·.name) := by subst hab; exact ha
    exact hnew x.1 x.2 (List.contains_iff_mem.2 hx)
  appendTypes err TypeTable.ofPrelude [] prelude_table (order.map Subtype.val) hnamed hstart

def writtenOf (p : Definitions W) :
    Except (LoadError W) {all : List (Written W) // (all.map (·.name)).Nodup ∧ ∀ g ∈ all, qualifiedName g.name = true} := do
  for f in p.functions do
    if let some l := nodup (f.params.filterMap (·.1)) then throw (.bugAt f.pos s!"{f.name}: label {l} is declared twice")
  for c in p.constants do
    unless (tvarsOf [] c.annotation).isEmpty do throw (.bugAt c.pos s!"{c.name}: a constant's type has type variables")
  let all : List (Written W) := p.functions.map (fun f => { name := f.name, pos := f.pos, source := .fn f.params f.ret f.body }) ++
    p.constants.map fun c => { name := c.name, pos := c.pos, source := .const c.annotation c.value }
  let ⟨hq⟩ ← match h : all.find? (!qualifiedName ·.name) with
    | some g => throw (.bugAt g.pos s!"{g.name}: the name is not a qualified Gleam name")
    | none => pure (PLift.up fun g hg => by simpa using List.find?_eq_none.1 h g hg)
  return ⟨all, by simpa [all, Function.comp_def] using p.valueNames, hq⟩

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
  result : Globals W T prior.length ⊕ List (LoadError W)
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
      | .inl _, .error e => .inr [e]
      | .inr es, .ok _ => .inr es
      | .inr es, .error e => .inr (es ++ [e])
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
  let untyped := acc.prior.filterMap fun (n, s) => if s.isNone then some n else none
  if g.refs.any (untyped.contains ·.1) then
    { prior := (g.name, none) :: acc.prior, result := .inr (match acc.result with | .inl _ => [] | .inr es => es),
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
    (ordered : List (Written W)) : Except (List (LoadError W)) ((n : Nat) × Globals W T n) := do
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
      | .inl _, .error e => .inr [e]
      | .inr es, .ok _ => .inr es
      | .inr es, .error e => .inr (es ++ [e])) = .inl gs → _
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

/-- The names of the module's model functions, in order. -/
def models (j : Trace.Wire) (module : String) : Except PlacedError (List String) := do
  let p ← read j
  return ((p.modules.flatMap (·.functions)).filterMap fun f =>
    match f.params, f.ret with
    | [], .con "tazuna.Model" [] => if moduleOf f.name == module then (f.name.splitOn ".").getLast? else none
    | _, _ => none).mergeSort (· ≤ ·)

def noSpec (j : Trace.Wire) (module : String) : Except PlacedError (Option String) := do
  let p ← read j
  return match (p.modules.flatMap (·.functions)).find? (·.name == module ++ ".spec") with
    | none => some s!"{module} defines no spec() -> tazuna.Spec, the function the engine evaluates"
    | some f => match f.params, f.ret with
      | [], .con "tazuna.Spec" [] => none
      | _, _ => some s!"{module} defines spec with another type; the engine evaluates spec() -> tazuna.Spec"

structure Prepared (W : NodeRef → Prop) where
  T : TypeTable
  table : TableOk T
  c : LoadContext W
  types : c.types = T
  declared : List (TypeDecl × RefIn W)

def one {α : Type} (e : Except (LoadError W) α) : Except (List (LoadError W)) α := e.mapError ([·])

def LoadState.empty {c : LoadContext W} {T : TypeTable} {g : Bool} : LoadState c T g Defs.nil :=
  { G := [], defs := .nil, pre := .refl, done := [], content := (), names := (), ok := trivial, placed := trivial,
    doneAt := fun _ h => (nomatch h), doneTy := fun _ h => (nomatch h), sitesNodup := fun _ => List.nodup_nil, sitesOwned := fun _ _ h => (nomatch h),
    doneBuilt := fun _ _ h => (nomatch h) }

/-- Elaborates every global at its own type variables and keeps only the errors, so a global no root reaches is
checked too; the root's elaboration (`elabRoot`) starts again from the empty state. -/
def checkGlobals (T : TypeTable) (hT : TableOk T) (c : LoadContext W) (hcT : c.types = T) :
    Except (List (LoadError W)) Unit := do
  let (_, errors) := (List.finRange c.n).foldl (init := ((LoadState.empty : LoadState c T false Defs.nil), ([] : List (LoadError W))))
    fun (st, errors) i =>
      let g := c.globals.get i i.isLt
      match demand (gr := false) hT c hcT i i.isLt (g.sig.tvars.zipIdx.map fun (_, k) => Ty.param k)
        (fun a ha => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; exact ⟨rfl, rfl, fun h => nomatch h⟩)
        (fun a ha => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; rfl)
        (fun h => nomatch h) (by simp; rfl) st with
      | .ok ⟨st', _, _, _⟩ => (st', errors)
      | .error e => (st, errors ++ [e])
  unless errors.isEmpty do throw errors

def prepare (p : Definitions W) (root : String) : Except (List (LoadError W)) (Prepared W) := do
  let ⟨(T, user), hT⟩ ← one <| userTypes p.types
  let ⟨written, _, hq⟩ ← one <| writtenOf p
  let ⟨ordered, hord⟩ ← match ho : order written with
    | .error e => throw [e]
    | .ok ordered => pure (⟨ordered, order_spec ho⟩ :
        {o : List (Written W) // (o.map (·.name)).Nodup ∧ ∀ x ∈ o, x ∈ written})
  let ⟨⟨n, globals⟩, hnames, haligned⟩ ← match hi : inferGlobals T hT ordered with
    | .error es => throw es
    | .ok r => pure (⟨r, inferGlobals_names hi, inferGlobals_aligned hi⟩ :
        {r : (n : Nat) × Globals W T n // r.2.names = ordered.map (·.name) ∧ r.2.Aligned})
  have hn : globals.names.Nodup := by rw [hnames]; exact hord.1
  have hqual : ∀ x ∈ globals.names, qualifiedName x = true := fun x hx => by
    rw [hnames] at hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    exact hq g (hord.2 g hg)
  let c : LoadContext W :=
    { n := n, types := T, globals := globals, names := hn, qualified := hqual,
      aligned := globals.aligned_get haligned }
  unless (globals.find root).isSome do throw [.bug s!"root {root} is not defined"]
  checkGlobals T hT c rfl
  return ⟨T, hT, c, rfl, user⟩

def elabRoot (pr : Prepared W) {G0 : List Ty} {base : Defs pr.T G0} (st : LoadState pr.c pr.T true base) (name : String)
    (rootTy : Ty)
    (hroot : rootTy.within prelude.length = true) : Except (LoadError W)
    ((st' : LoadState pr.c pr.T true base) × Var st'.G rootTy × RefIn W) := do
  let some i := pr.c.globals.find name | throw (.bug s!"root {name} is not defined")
  let root := pr.c.globals.get i i.isLt
  let ⟨htv⟩ ← if h : root.sig.tvars.isEmpty && root.sig.labels.isSome then pure (PLift.up h) else
    throw (.bugAt root.pos s!"root {root.name} must be a function without type variables")
  let ⟨st, _, _, ⟨t, v⟩, _⟩ ← demand pr.table pr.c pr.types i i.isLt [] (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ _ h => by cases h)
    (by simp only [Bool.and_eq_true, List.isEmpty_iff] at htv; simp [root, htv.1]) st
  match Ty.same t rootTy with
  | some ⟨h⟩ => pure ⟨st, h ▸ v, root.pos⟩
  | none =>
    let got := showTy pr.T t (st.ok.globals t v.mem).within
    let want := showTy pr.T rootTy (Ty.within_mono pr.T.preludeIn rootTy hroot)
    throw (.bugAt root.pos s!"root {root.name} has type {got}; it must be {want}")

/-- A root and all it reaches, elaborated from the empty state. -/
structure LoadedRoot (W : NodeRef → Prop) (rootTy : Ty) where
  pr : Prepared W
  st : LoadState pr.c pr.T true Defs.nil
  root : Var st.G rootTy

def LoadedRoot.program {rootTy : Ty} (l : LoadedRoot W rootTy) : Program l.pr.T rootTy :=
  { globals := l.st.G, defs := l.st.defs, names := l.st.names, root := l.root,
    declared := l.pr.declared.map fun (d, ref) => (d, ref.ref), table := l.pr.table,
    ok := l.st.ok, sites := l.st.sitesNodup rfl }

theorem LoadedRoot.placed {rootTy : Ty} (l : LoadedRoot W rootTy) : l.program.Placed W :=
  ⟨l.st.placed, fun d hd => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd; exact x.2.holds⟩

def loadRoot (rootTy : Ty) {p : Surface.Program} (n : Numbered p) (root : String)
    (hroot : rootTy.within prelude.length = true := by decide) :
    Except (List PlacedError) (LoadedRoot n.places.Writes rootTy) :=
  Except.mapError (placedErrors n.places) do
    let pr ← prepare n.definitions root
    let ⟨st, v, _⟩ ← one <| elabRoot pr LoadState.empty root rootTy hroot
    return (⟨pr, st, v⟩ : LoadedRoot _ rootTy)

structure SpecLoad where
  places : SourceMap
  loaded : LoadedRoot places.Writes (.fn [] Ty.spec)
  module : String

abbrev SpecLoad.table (s : SpecLoad) : TypeTable := s.loaded.pr.T

abbrev SpecLoad.program (s : SpecLoad) : Program s.table (.fn [] Ty.spec) := s.loaded.program

def loadSpec (j : Trace.Wire) (module : String) : Except (List PlacedError) SpecLoad := do
  let p ← (read j).mapError ([·])
  let n ← (number p).mapError ([·])
  return ⟨n.places, ← loadRoot _ n (module ++ ".spec"), module⟩

abbrev modelRoot : Ty := .fn [] (.tuple [Ty.spec, .dsl .model []])

def pairBody {G : List Ty} (s : Var G (.fn [] Ty.spec)) (m : Var G (.fn [] (.dsl .model []))) (pl : NodeRef) :
    Expr T G [] modelRoot :=
  .lam (.tuple (.cons (.call (.global s) .nil) (.cons (.call (.global m) .nil) .nil)) pl)

def withModel (p : Program T (.fn [] Ty.spec)) {G : List Ty} {d : Defs T G} (pre : Defs.Prefix p.defs d)
    (hd : d.All (Ty.Ok T true)) (hs : d.siteNames.Nodup) (names : GlobalTable String G) (m : Var G (.fn [] (.dsl .model [])))
    (pl : NodeRef) : Program T modelRoot :=
  { globals := modelRoot :: G, defs := .snoc d modelRoot (pairBody (p.root.liftPre pre) m pl),
    names := ("the spec and its model", names),
    root := .here, declared := p.declared, table := p.table,
    ok := ⟨hd, ⟨rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, fun _ => rfl⟩, ⟨⟨⟨rfl, rfl, fun _ => rfl⟩, ⟨⟨rfl, rfl, fun _ => rfl⟩, trivial⟩, trivial⟩, ⟨⟨⟨rfl, rfl, fun _ => rfl⟩, ⟨⟨rfl, rfl, fun _ => rfl⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩,
    sites := by simpa [Defs.siteNames, pairBody, ExprAt.siteList, ExprsAt.siteList] using hs }

/-- The model function `name` of the spec's module, elaborated on top of the spec's elaboration `s`, paired with the
spec. -/
def SpecLoad.model (s : SpecLoad) (name : String) :
    Except (List PlacedError) {p : Program s.table modelRoot // p.Placed s.places.Writes} := do
  let st0 : LoadState s.loaded.pr.c s.loaded.pr.T true s.loaded.st.defs :=
    { G := s.loaded.st.G, defs := s.loaded.st.defs, pre := .refl, done := s.loaded.st.done,
      content := s.loaded.st.content, names := s.loaded.st.names, doneAt := s.loaded.st.doneAt,
      doneTy := s.loaded.st.doneTy, sitesNodup := s.loaded.st.sitesNodup, sitesOwned := s.loaded.st.sitesOwned,
      doneBuilt := s.loaded.st.doneBuilt, ok := s.loaded.st.ok, placed := s.loaded.st.placed }
  let ⟨st, m, pl⟩ ← (one <| elabRoot s.loaded.pr st0
    (s.module ++ "." ++ name) (.fn [] (.dsl .model [])) (by decide)).mapError (placedErrors s.places)
  return ⟨withModel s.loaded.program st.pre (st.ok) (st.sitesNodup rfl) st.names m pl.ref,
    ⟨st.placed, pl.holds, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, s.loaded.placed.declared⟩

end Tazuna.Ir.Load
