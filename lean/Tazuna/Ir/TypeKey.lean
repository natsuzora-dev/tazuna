import Tazuna.Ir.Builtin
import Tazuna.Sha256

/-! Type text, as content digests and order keys read a type: a declared type by its qualified name and its declaration's
fingerprint, never by its place in the table. The fingerprint hashes the declaration's text, which names the declared
types its fields use by their own names and fingerprints, so it changes with anything the declaration means: rustc's
`DefPathHash` and stable hashes, GHC's interface fingerprints. -/

namespace Tazuna.Ir

/-- A declared type as type text names it. -/
structure DeclKey where
  name : String
  fingerprint : String

namespace TypeText

/-- The words that name the declared type `i`; an index past the table writes itself after an empty name, which no
declaration has. -/
def keyWords (ks : Array DeclKey) (i : Nat) : List String :=
  match ks[i]? with
  | some k => [k.name, k.fingerprint]
  | none => ["", toString i]

/-- A type's words, by its head as display text writes it: the head's kind, its name, then its parts, the list of them
ended by `.`. -/
def words (ks : Array DeclKey) (t : Ty) : List String :=
  let parts (a : List Ty) (h : ∀ u ∈ a, sizeOf u < sizeOf t) : List String :=
    a.attach.flatMap (fun ⟨u, hu⟩ => have := h u hu; words ks u) ++ ["."]
  match hh : t.head with
  | .named n a => "named" :: n :: parts a fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact hu)
  | .decl i a => "adt" :: keyWords ks i ++ parts a fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact hu)
  | .tuple a => "tuple" :: parts a fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact hu)
  | .fn ps r =>
    have := Ty.sizeOf_head t r (by rw [hh]; exact List.mem_cons_self)
    "fn" :: parts ps (fun u hu => Ty.sizeOf_head t u (by rw [hh]; exact List.mem_cons_of_mem _ hu)) ++ words ks r
  | .param k => ["param", toString k]
termination_by sizeOf t

def wordsAll (ks : Array DeclKey) (ts : List Ty) : List String := ts.flatMap (words ks) ++ ["."]

/-- Words as text: each followed by a space. -/
def render (ws : List String) (out : String) : String := ws.foldl (fun o w => o ++ w ++ " ") out

/-- A declaration's words: its name, its parameter count, and each variant's name and fields, labels and types. A
name or label is one word, as no Gleam name holds a space. -/
def declWords (ks : Array DeclKey) (d : TypeDecl) : List String :=
  "decl" :: d.name :: toString d.params.length ::
    d.variants.flatMap (fun v => "variant" :: v.name ::
      v.fields.flatMap fun f => (match f.label with | some l => ["label", l] | none => ["nolabel"]) ++ words ks f.ty) ++
    ["."]

/-- The key of the declaration `d`, the keys `ks` of the declarations before it at hand. -/
def keyOf (ks : Array DeclKey) (d : TypeDecl) : DeclKey := ⟨d.name, Sha256.hex (render (declWords ks d) "").toUTF8⟩

/-- Each declaration's key, built once per table by one left fold: declaration `i` names only declarations before it
(`TypeDecl.Ordered`), so their keys are there when its fingerprint is taken. -/
def declKeys (T : List TypeDecl) : Array DeclKey := T.foldl (fun ks d => ks.push (keyOf ks d)) #[]

theorem size_foldl_push (T : List TypeDecl) : (acc : Array DeclKey) →
    (T.foldl (fun ks d => ks.push (keyOf ks d)) acc).size = acc.size + T.length := by
  induction T with
  | nil => simp
  | cons d T ih => intro acc; simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega

theorem size_declKeys (T : List TypeDecl) : (declKeys T).size = T.length := by
  simpa [declKeys] using size_foldl_push T #[]

/-- A table extended by one declaration has the table's keys and that declaration's key, read by them. -/
theorem declKeys_append_singleton (T : List TypeDecl) (d : TypeDecl) :
    declKeys (T ++ [d]) = (declKeys T).push (keyOf (declKeys T) d) := by
  simp [declKeys, List.foldl_append]

end TypeText

end Tazuna.Ir
