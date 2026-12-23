import Tazuna.Ir.TyHead
import Tazuna.Ir.Declaration
import Tazuna.Sha256

/-! Type text, as content digests and order keys read a type: a declared type by its name and its declaration's
fingerprint. The fingerprint hashes the declaration's text, which names the declared types its fields use by their own
names and fingerprints, so it changes with anything the declaration means. -/

namespace Tazuna.Ir

/-- The fingerprint of each declaration of a table, by name. -/
abbrev Fingerprints := DeclaredName → String

namespace TypeText

/-- The words that name a declared type. A prelude type's declaration is the same in every table, so its name says it. -/
def nameWords (F : Fingerprints) : TypeName → List String
  | .prelude p => [p.name, "prelude"]
  | .declared n => [n.text, F n]

/-- A type's words, by its head as display text writes it: the head's kind, its name, then its parts, the list of them
ended by `.`. -/
def words (F : Fingerprints) (t : Ty) : List String :=
  let parts (a : List Ty) (h : ∀ u ∈ a, sizeOf u < sizeOf t) : List String :=
    a.attach.flatMap (fun ⟨u, hu⟩ => have := h u hu; words F u) ++ ["."]
  match hh : t.head with
  | .named n a => "named" :: n :: parts a fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact hu)
  | .decl n a => "adt" :: nameWords F n ++ parts a fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact hu)
  | .tuple a => "tuple" :: parts a fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact hu)
  | .fn ps r =>
    have := Ty.sizeOf_head t r (by rw [hh]; exact List.mem_cons_self)
    "fn" :: parts ps (fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact List.mem_cons_of_mem _ hu)) ++ words F r
  | .param k => ["param", toString k]
termination_by sizeOf t

def wordsAll (F : Fingerprints) (ts : List Ty) : List String := ts.flatMap (words F) ++ ["."]

/-- Words as text: each followed by a space. -/
def render (ws : List String) (out : String) : String := ws.foldl (fun o w => o ++ w ++ " ") out

/-- A declaration's words: its name, its parameter count, and each variant's name and fields, labels and types. A
name or label is one word, as no Gleam name holds a space. -/
def declWords (F : Fingerprints) (d : Declaration) : List String :=
  "decl" :: d.name.text :: toString d.decl.params.length ::
    d.decl.variants.flatMap (fun v => "variant" :: v.name ::
      v.fields.flatMap fun f => (match f.label with | some l => ["label", l] | none => ["nolabel"]) ++ words F f.ty) ++
    ["."]

/-- The fingerprint of the declaration `d`, those of the declarations before it at hand. -/
def fingerprint (F : Fingerprints) (d : Declaration) : String := Sha256.hex (render (declWords F d) "").toUTF8

/-- The fingerprints of `ds` after those of `F`, each read against those before it. -/
def fingerprintsFrom (F : Fingerprints) : List Declaration → Fingerprints
  | [] => F
  | d :: ds => fingerprintsFrom (fun n => if n = d.name then fingerprint F d else F n) ds

/-- A declaration's fingerprint as text writes it, `none` being a name with no declaration. -/
def orUndeclared : Option String → String
  | some f => f
  | none => "undeclared"

/-- The fingerprints of the declarations `ds`. -/
def fingerprintsOf (ds : List Declaration) : Fingerprints := fingerprintsFrom (fun _ => orUndeclared none) ds

theorem fingerprintsFrom_append (F : Fingerprints) : (ds ds' : List Declaration) →
    fingerprintsFrom F (ds ++ ds') = fingerprintsFrom (fingerprintsFrom F ds) ds'
  | [], _ => rfl
  | _ :: ds, ds' => fingerprintsFrom_append _ ds ds'

/-- The fingerprints with that of `d`, declared after `ds`. -/
theorem fingerprintsOf_push (ds : List Declaration) (d : Declaration) (n : DeclaredName) :
    fingerprintsOf (ds ++ [d]) n =
      if n = d.name then fingerprint (fingerprintsOf ds) d else fingerprintsOf ds n := by
  rw [fingerprintsOf, fingerprintsFrom_append]; rfl

end TypeText

end Tazuna.Ir
