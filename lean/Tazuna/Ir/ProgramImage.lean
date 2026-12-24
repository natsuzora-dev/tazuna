import Tazuna.Ir.CutImage
import Tazuna.Ir.Cut

/-! A program written so that no two are written the same, and the part of one that a cut keeps written as the cut is. -/

namespace Tazuna.Ir

open Tazuna.Trace CanonicalWire

instance {α : Type} [Image α] : Image (Field α) := .by_ (fun f => (f.label, f.ty)) fun a b h => by cases a; cases b; cases h; rfl
instance {α : Type} [Image α] : Image (Alt α) := .by_ (fun a => (a.name, a.fields)) fun a b h => by cases a; cases b; cases h; rfl
instance : Image TypeDecl := .by_ (fun d => (d.params, d.variants)) fun a b h => by cases a; cases b; cases h; rfl
instance : Image Declaration := .by_ (fun d => (d.name, d.decl)) fun a b h => by cases a; cases b; cases h; rfl
instance : Image GlobalName := .by_ (fun n => (n.name, n.args)) fun a b h => by cases a; cases b; cases h; rfl
instance : Image SiteName := .by_ (fun n => (n.global, n.ordinal)) fun a b h => by cases a; cases b; cases h; rfl

instance : Image Signature where
  image
    | .global n t => node 0 [image n, image t]
    | .site n Γ t => node 1 [image n, image Γ, image t]
  inj {a b} h := by
    cases a <;> cases b <;> simp only [node_inj, List.cons.injEq, and_true, true_and, Nat.reduceEqDiff, false_and] at h
    · rw [Image.inj h.1, Image.inj h.2]
    · rw [Image.inj h.1, Image.inj h.2.1, Image.inj h.2.2]

theorem Signatures.At.eq {T : Signatures} {n m : Nat} {s s' : Signature} (h : T.At n s) (h' : T.At m s') (e : s.name = s'.name) : s = s' := by
  obtain ⟨k, -, hs⟩ := h
  obtain ⟨j, -, hj⟩ := h'
  have hk := Signatures.places_of_getElem? hs
  rw [e, Signatures.places_of_getElem? hj] at hk
  cases hk
  exact Option.some.inj (hs.symm.trans hj)

/-- A definition is written by its name: the program's signatures give its type. -/
def Signatures.names (T : Signatures) (k : Nat) (ref : NodeRef → CanonicalWire) : NameImage (T.GlobalBelow k) (T.SiteBelow k) NodeRef :=
  ⟨fun _ g => image g.name, fun _ _ s => image s.name, ref⟩

theorem Signatures.names_inj {T : Signatures} {k : Nat} : (T.names k image).Inj where
  global g g' h := by
    obtain ⟨n, h1⟩ := g
    obtain ⟨n', h2⟩ := g'
    obtain rfl : n = n' := Image.inj h
    cases h1.eq h2 rfl; rfl
  site s s' h := by
    obtain ⟨n, h1⟩ := s
    obtain ⟨n', h2⟩ := s'
    obtain rfl : n = n' := Image.inj h
    cases h1.eq h2 rfl; rfl
  ref _ _ := Image.inj

section
variable {T : TypeTable} {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} {N : NameImage Gl S R}

def Signature.DefAt.image (N : NameImage Gl S R) : {s : Signature} → s.DefAt T Gl S R → CanonicalWire
  | .global .., e => ExprAt.image N e
  | .site .., d => node 0 [N.ref (SiteBodyAt.ref d), (SiteBodyAt.body d).image N]

theorem Signature.DefAt.image_inj (H : N.Inj) : {s : Signature} → {d d' : s.DefAt T Gl S R} → d.image N = d'.image N → d = d'
  | .global .., e, e', h => by cases ExprAt.image_inj N H e e' h; rfl
  | .site .., ⟨r, e⟩, ⟨r', e'⟩, h => by
    simp only [Signature.DefAt.image, node_inj, List.cons.injEq, and_true, true_and] at h
    cases H.ref _ _ h.1
    cases ExprAt.image_inj N H e e' h.2; rfl

end

/-- What a program is made of: its types and its definitions, each with its signature. -/
structure ProgramParts where
  types : List CanonicalWire
  definitions : List CanonicalWire

def Program.definitionImage (T : Program) (ref : NodeRef → CanonicalWire) (k : Fin T.size) : CanonicalWire :=
  node 0 [image T.signatures[k], (T.code.definition k T.signatures[k] (Array.getElem?_eq_getElem k.2)).image (T.names k ref)]

def Program.parts (T : Program) : ProgramParts :=
  ⟨T.declarations.map image, (List.finRange T.size).map (T.definitionImage image)⟩

/-- The table that adding the signatures makes: what a table holds beside them is worked out from them. -/
def SignatureTable.ofSignatures {T : TypeTable} (S : SignatureTable T) : SignatureTable T :=
  (SignatureTable.empty.append S.signatures.toList (by simpa [SignatureTable.empty] using S.nodup)
    fun s h => S.captures s (Array.mem_toList_iff.1 h)).1

theorem SignatureTable.append_congr {T : TypeTable} {ss ss' : List Signature} (e : ss = ss') (h1 h2 h1' h2') :
    ((SignatureTable.empty (T := T)).append ss h1 h2).1 = (SignatureTable.empty.append ss' h1' h2').1 := by subst e; rfl

/-- The program's tables hold nothing that its declarations and signatures do not give. -/
structure Program.Canonical (T : Program) : Prop where
  types : T.toTypeTable.ofDeclarations = T.toTypeTable
  signatures : T.toSignatureTable.ofSignatures = T.toSignatureTable

theorem Program.parts_inj {T U : Program} (hT : T.Canonical) (hU : U.Canonical) (h : T.parts = U.parts) : T = U := by
  obtain ⟨⟨T, S⟩, C⟩ := T
  obtain ⟨⟨T', S'⟩, C'⟩ := U
  obtain ⟨h1, h2⟩ := ProgramParts.mk.inj h
  obtain rfl : T = T' := hT.types.symm.trans ((TypeTable.ofDeclarations_congr (Image.map_inj h1)).trans hU.types)
  have hn : S.signatures.size = S'.signatures.size := by simpa using congrArg List.length h2
  have hk (k : Nat) (hk : k < S.signatures.size) (hk' : k < S'.signatures.size) := by
    have := List.getElem_of_eq h2 (i := k) (by simpa using hk)
    simp only [List.getElem_map, List.getElem_finRange] at this
    simpa only [Program.definitionImage, node_inj, List.cons.injEq, and_true, true_and] using this
  obtain rfl : S = S' := by
    refine hT.signatures.symm.trans ((SignatureTable.append_congr ?_ _ _ _ _).trans hU.signatures)
    exact List.ext_getElem (by simpa using hn) fun k h h' => by
      simpa using Image.inj (hk k (by simpa using h) (by simpa using h')).1
  refine congrArg (Program.mk _) ?_
  obtain ⟨D⟩ := C
  obtain ⟨D'⟩ := C'
  refine congrArg Code.mk (funext fun k => funext fun s => funext fun hs => ?_)
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.1 hs
  exact Signature.DefAt.image_inj Signatures.names_inj (hk k h h).2

section
variable {T : Program} (K : Marks T.code)

namespace Marks

theorem canonical_program : K.program.Canonical where
  types := K.canonical
  signatures := by
    refine SignatureTable.append_congr ?_ _ _ _ _
    exact K.table.2

/-- The cut's parts, read off the program: no cut is made for them. -/
def parts : ProgramParts :=
  ⟨K.types.declarations.map image, K.places.map (T.definitionImage fun _ => image (default : NodeRef))⟩

theorem image_cutExpr (i : Fin K.places.length) {Γ : List Ty} {t : Ty} (e : Expr T K.places[i] Γ t) (h : K.Names (Nat.le_of_lt K.places[i].2) e)
    (w : e.Within K.types.has) :
    (K.cutExpr i e h w).image (K.signatures.names i image) = e.image (T.names K.places[i] fun _ => image (default : NodeRef)) := by
  refine (ExprAt.image_retable K.le _ _ _).trans ?_
  exact ExprAt.image_map (N := T.names K.places[i] fun _ => image (default : NodeRef)) (N' := K.signatures.names i image)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ e h

theorem image_cutDef (i : Fin K.places.length) : {s : Signature} → (d : s.Def T K.places[i]) → (h : K.Names (Nat.le_of_lt K.places[i].2) d.body) →
    (w : d.body.Within K.types.has) →
    (K.cutDef i d h w).image (K.signatures.names i image) = d.image (T.names K.places[i] fun _ => image (default : NodeRef))
  | .global .., e, h, w => K.image_cutExpr i e h w
  | .site .., d, h, w => congrArg (fun x => node 0 [image (default : NodeRef), x])
    (K.image_cutExpr i (SiteBodyAt.body d) h w)

theorem image_definition {k : Nat} {s : Signature} (hs : K.program.signatures[k]? = some s) :
    ∃ (hk : k < K.places.length) (hj : T.signatures[(K.places[k] : Nat)]? = some s),
      (K.program.code.definition k s hs).image (K.program.names k image) =
        (T.code.definition _ s hj).image (T.names K.places[k] fun _ => image (default : NodeRef)) :=
  Code.ofEntries_of (h := K.entries_all) (P := fun {k s} d => ∃ (hk : k < K.places.length) (hj : T.signatures[(K.places[k] : Nat)]? = some s),
      d.image (K.program.names k image) = (T.code.definition _ s hj).image (T.names K.places[k] fun _ => image (default : NodeRef)))
    (fun i => ⟨i.2, _, K.image_cutDef i _ (K.names i) (K.bodies_within i)⟩) hs

theorem parts_eq : K.program.parts = K.parts := by
  have hn : K.program.signatures.size = K.places.length :=
    Array.length_toList.symm.trans ((congrArg List.length K.table.2).trans (List.length_map _))
  refine congrArg (ProgramParts.mk _) (List.ext_getElem (by simpa using hn) fun k h h' => ?_)
  simp only [List.getElem_map, List.getElem_finRange]
  have hk : k < K.program.signatures.size := by simpa using h
  obtain ⟨hp, hj, e⟩ := K.image_definition (Array.getElem?_eq_getElem hk)
  refine (congrArg (fun w => node 0 [_, w]) e).trans ?_
  have {s : Signature} (hj : T.signatures[(K.places[k] : Nat)]? = some s) :
      node 0 [image s, (T.code.definition _ s hj).image (T.names K.places[k] fun _ => image (default : NodeRef))] =
        T.definitionImage (fun _ => image (default : NodeRef)) K.places[k] := by
    obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.1 hj
    rfl
  exact this hj

end Marks

theorem Closed.canonical_program (K : Closed T) : K.program.Canonical := by
  rcases K with ⟨M, _, rfl⟩
  exact M.canonical_program

end

end Tazuna.Ir
