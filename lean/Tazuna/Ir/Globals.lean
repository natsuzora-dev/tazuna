import Tazuna.Ir.InferExpr

/-! The globals of a program as inference leaves them, in the order it took them: a generic one once, with its type
parameters. -/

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
  | .fn params ret b => ∃ sc t, Infer.Written sc (params.map (·.2)) ∧ Typed.HasTy T (Typed.refO sigAt) sc b t ∧
    (ret.holeFree = true → t = ret)
  | .const s v => ∃ sc, Infer.Written sc [] ∧ Typed.HasTy T (Typed.refO sigAt) sc v s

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

theorem Global.sigWf {k : Nat} (g : Global W T k) : WfTy T (· ∈ g.sig.tvars) false g.sig.ty := by
  have h := g.wf
  have hs := g.sigTy
  cases hb : g.body with
  | fn params ret b =>
    rw [hb] at h hs
    rw [show g.sig.ty = _ from hs]
    exact ⟨(wfTys_iff _).2 fun ty hty => h.1 ty (List.mem_cons_of_mem _ hty), h.1 ret List.mem_cons_self⟩
  | const s v =>
    rw [hb] at h hs
    rw [show g.sig.ty = s from hs]; exact h.1

structure LoadContext (W : NodeRef → Prop) where
  n : Nat
  types : TypeTable
  typesOk : TableOk types
  globals : Globals W types n
  /-- A global is found by its name, so no two share one. -/
  names : globals.names.Nodup
  aligned : ∀ i (hi : i < n) (j : Fin i), (globals.get i hi).sigAt j = some (globals.get j (by omega)).sig

end Tazuna.Ir.Load
