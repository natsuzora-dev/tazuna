import Tazuna.Ir.Instance

/-! The definitions loading made, as a program. -/

namespace Tazuna.Ir.Load

open Elab

variable {W : NodeRef → Prop} {c : LoadContext W} {g : Bool} (st : State c g)

abbrev State.toSignatures : Signatures := ⟨c.types, st.table⟩

/-- An expression with its names as references to the definitions before the `k`-th. -/
def State.refs {k : Nat} {Γ : List Ty} {t : Ty} (e : ExprAt c.types (fun _ => GlobalName) (fun _ _ => SiteName) (RefIn W) Γ t)
    (h : Names st.table k e) : Expr st.toSignatures k Γ t :=
  e.map _ _ (fun n h => ⟨n, h⟩) (fun n h => ⟨n, h⟩) (·.ref) h

def linkDef {k : Nat} : {s : Signature} → (d : s.DefAt c.types (fun _ => GlobalName) (fun _ _ => SiteName) (RefIn W)) →
    Names st.table k d.body → s.Def st.toSignatures k
  | .global .., e, h => st.refs e h
  | .site .., d, h => ⟨(SiteBodyAt.ref d).ref, st.refs (SiteBodyAt.body d) h⟩

/-- A definition of the program with its place and signature, as one table holds them. -/
abbrev Linked : Type := (k : Nat) × (s : Signature) × s.Def st.toSignatures k

def Linked.def : (x : Linked st) → {k : Nat} → {s : Signature} → x.1 = k → x.2.1 = s → s.Def st.toSignatures k
  | ⟨_, _, d⟩, _, _, rfl, rfl => d

def State.linked (k : Nat) (h : k < st.defs.length) : Linked st := ⟨k, _, linkDef st _ (st.names k h)⟩

theorem State.signature {k : Nat} {s : Signature} (h : st.table.signatures[k]? = some s) :
    ∃ hk : k < st.defs.length, st.defs[k].1 = s := by
  rw [← Array.getElem?_toList, ← st.signatures, List.getElem?_map] at h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hd
  exact ⟨hk, rfl⟩

def State.code : Code st.toSignatures :=
  let defs := st.defs.toArray
  let linked : Array (Linked st) := Array.ofFn fun k : Fin defs.size => st.linked k (by simpa [defs] using k.isLt)
  { definition := fun k _ h =>
      have hk : k < linked.size := by simpa [linked, defs] using (st.signature h).1
      have e : linked[k] = st.linked k (st.signature h).1 := Array.getElem_ofFn _
      linked[k].def st (congrArg (·.1) e) ((congrArg (·.2.1) e).trans (st.signature h).2) }

/-- What holds of every definition linked holds of every definition of the program. -/
theorem State.code_of {P : {k : Nat} → {s : Signature} → s.Def st.toSignatures k → Prop}
    (h : ∀ (k : Nat) (hk : k < st.defs.length), P (linkDef st _ (st.names k hk))) {k : Nat} {s : Signature}
    (hs : st.table.signatures[k]? = some s) : P (st.code.definition k s hs) := by
  have go : (x : Linked st) → x = st.linked k (st.signature hs).1 → (h1 : x.1 = k) → (h2 : x.2.1 = s) → P (x.def st h1 h2) := by
    rintro _ rfl h1 h2
    obtain ⟨hk, rfl⟩ := st.signature hs
    exact h k hk
  exact go _ (Array.getElem_ofFn _) _ _

theorem refs_ok {k : Nat} {Γ : List Ty} {t : Ty} {e : ExprAt c.types (fun _ => GlobalName) (fun _ _ => SiteName) (RefIn W) Γ t}
    {h : Names st.table k e} (ok : e.All (Ty.Ok c.types g)) : (st.refs e h).All (Ty.Ok c.types g) ∧ (st.refs e h).Placed W :=
  ⟨ExprAt.all_map e _ ok, ExprAt.placed_map (fun r => r.holds) e _⟩

theorem State.code_ok : st.code.All (Ty.Ok c.types g) := by
  have h := @State.code_of _ _ _ st (fun {_ s} d => Ty.Ok c.types g (.tuple s.captured) ∧ d.body.All (Ty.Ok c.types g)) fun k hk => by
    have ⟨h1, h2⟩ := st.ok _ (List.getElem_mem hk)
    refine ⟨h1, ?_⟩
    generalize st.names k hk = hn
    revert h1 h2 hn
    generalize st.defs[k] = d
    obtain ⟨s, d⟩ := d
    cases s with
    | global => exact fun _ h2 _ => (refs_ok st h2).1
    | site => exact fun _ h2 _ => (refs_ok st h2).1
  exact ⟨fun x => (h x.2.getElem?_place).2, fun x => h x.2.getElem?_place⟩

theorem State.code_placed : st.code.Placed W := by
  have h := @State.code_of _ _ _ st (fun {_ s} d => (match s, d with | .global .., _ => True | .site .., d => W (SiteBodyAt.ref d)) ∧
    d.body.Placed W) fun k hk => by
    have ⟨h1, h2⟩ := st.ok _ (List.getElem_mem hk)
    generalize st.names k hk = hn
    revert h1 h2 hn
    generalize st.defs[k] = d
    obtain ⟨s, d⟩ := d
    cases s with
    | global => exact fun _ h2 _ => ⟨trivial, (refs_ok st h2).2⟩
    | site => exact fun _ h2 _ => ⟨(SiteBodyAt.ref d).holds, (refs_ok st h2).2⟩
  exact ⟨fun x => (h x.2.getElem?_place).2, fun x => h x.2.getElem?_place⟩

def tooDeep (n : GlobalName) (fuel : Nat) : LoadError W :=
  ⟨s!"{n.text}: reducing its body for its sites' digests nests deeper than {fuel} steps", .engineLimit⟩

def _root_.Tazuna.Ir.DefName.owner : DefName → GlobalName
  | .global n => n
  | .site s => s.global

def State.infos : Except (LoadError W) {infos // st.code.infos = .ok infos} :=
  match st.code.infos with
  | .ok infos => .ok ⟨infos, rfl⟩
  | .error k => .error (tooDeep st.table.signatures[k].name.owner Content.depth)

variable {st}

theorem State.Has.at_ {s : Signature} (h : st.Has s) : st.toSignatures.At st.toSignatures.size s :=
  let ⟨k, hk, e⟩ := Array.getElem_of_mem h
  ⟨k, hk, Array.getElem?_eq_some_iff.2 ⟨hk, e⟩⟩

end Tazuna.Ir.Load
