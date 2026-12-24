import Tazuna.Smt.UnitImage
import Tazuna.Sha256

/-! The key of a unit in the answer cache: a hash of what the unit is made of, in which a hash of each definition stands for the definition, so
a run hashes a definition once however many units keep it. -/

namespace Tazuna

open Trace CanonicalWire

/-- The hash of a value as it is printed. -/
def wireDigest (w : CanonicalWire) : String := Sha256.hex w.1.print.toUTF8

/-- Of the texts hashed for the one and for the other, SHA-256 gives no two that differ one hash. -/
def Apart (ws ws' : List CanonicalWire) : Prop := ∀ w ∈ ws, ∀ w' ∈ ws', wireDigest w = wireDigest w' → w.1.print = w'.1.print

theorem Apart.map_inj : {ws ws' : List CanonicalWire} → Apart ws ws' → ws.map wireDigest = ws'.map wireDigest → ws = ws'
  | [], [], _, _ => rfl
  | w :: ws, w' :: ws', h, e => by
    obtain ⟨h1, h2⟩ := List.cons.inj e
    rw [print_inj (h w List.mem_cons_self w' List.mem_cons_self h1),
      Apart.map_inj (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h2]

namespace Smt

open Tazuna.Ir

/-- Who asks a unit's questions, as its key names it: the engine by its hash, and the options that head every script it sends. -/
structure Asker where
  engine : String
  header : List String

/-- The text of a unit's key: the digests of its definitions, and its other parts. -/
def keyWire (asker : Asker) (digests : List String) (types : List CanonicalWire) (service counts written kind : CanonicalWire) : CanonicalWire :=
  arr [image (asker.engine :: asker.header), image digests, arr types, service, counts, written, kind]

def UnitParts.keyWire (p : UnitParts) (asker : Asker) : CanonicalWire :=
  Smt.keyWire asker (p.program.definitions.map wireDigest) p.program.types p.service p.counts p.written p.kind

def UnitParts.key (p : UnitParts) (asker : Asker) : String := wireDigest (p.keyWire asker)

def UnitParts.hashed (p : UnitParts) (asker : Asker) : List CanonicalWire := p.keyWire asker :: p.program.definitions

theorem UnitParts.key_inj {p q : UnitParts} {asker asker' : Asker} (hs : Apart (p.hashed asker) (q.hashed asker'))
    (h : p.key asker = q.key asker') : p = q := by
  have h := arr_inj (print_inj (hs _ List.mem_cons_self _ List.mem_cons_self h))
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
  have h1 := Apart.map_inj (fun x hx y hy => hs x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) (Image.inj h1)
  obtain ⟨⟨_, _⟩, _, _, _, _⟩ := p
  obtain ⟨⟨_, _⟩, _, _, _, _⟩ := q
  cases h1; cases arr_inj h2; cases h3; cases h4; cases h5; cases h6; rfl

/-- The key of the unit made of the parts. -/
structure KeyOf (p : UnitParts) (asker : Asker) where
  text : String
  eq : text = p.key asker

/-- The digest of each of the program's definitions, as every unit's key reads it. -/
abbrev Digests (T : Program) : Type :=
  {xs : Vector String T.size // xs = Vector.ofFn fun k => wireDigest (T.definitionImage (fun _ => image (default : NodeRef)) k)}

def Digests.of (T : Program) : Digests T := ⟨_, rfl⟩

/-- `UnitParts.key` of a unit, from the program's digests. -/
def unitKey {T : Program} (ds : Digests T) {v : ServiceV T} (sl : Slots v) (K : Marks T.code) (k : StepKind v) (asker : Asker) :
    KeyOf (unitParts sl K k) asker :=
  ⟨wireDigest (keyWire asker (K.places.map (ds.1[·])) (K.types.declarations.map image)
      ((v.only k).ordered.printed fun _ => image (default : NodeRef)) (image sl.counts) (image sl.written) k.unitImage), by
    simp only [UnitParts.key, UnitParts.keyWire, unitParts, Marks.parts, List.map_map, ds.2, Vector.getElem_ofFn, Fin.getElem_fin, Function.comp_def]⟩

end Smt
end Tazuna
