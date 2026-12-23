import Tazuna.Ir.TyFold

/-! What a program names and at which types: its types, its globals and the sites of its kept functions. A value that names
code names one of these, so it cannot name code that is not there or that has another type. -/

namespace Tazuna.Ir

mutual
/-- A declared type hashes by its name and arguments alone. -/
def Ty.hash : Ty → UInt64
  | .int => 1
  | .str => 2
  | .bool => 3
  | .list t => mixHash 4 (Ty.hash t)
  | .tuple ts => mixHash 5 (Ty.hashes ts)
  | .fn ps r => mixHash 6 (mixHash (Ty.hashes ps) (Ty.hash r))
  | .adt i a => mixHash 7 (mixHash (Hashable.hash i) (Ty.hashes a))
  | .param k => mixHash 8 (Hashable.hash k)
  | .bag t => mixHash 9 (Ty.hash t)
  | .table k w => mixHash 10 (mixHash (Ty.hash k) (Ty.hash w))
  | .point u => mixHash 11 (Hashable.hash u.ctorIdx)
  | .span => 12
  | .id => 13
  | .dsl k a => mixHash 14 (mixHash (Hashable.hash k.ctorIdx) (Ty.hashes a))
def Ty.hashes : List Ty → UInt64
  | [] => 15
  | t :: ts => mixHash (Ty.hash t) (Ty.hashes ts)

end

instance : Hashable Ty := ⟨Ty.hash⟩

/-- A function or constant the spec writes, by its name with its module, at type arguments. -/
structure GlobalName where
  name : String
  args : List Ty
deriving DecidableEq, Hashable

structure SiteName where
  global : GlobalName
  /-- Its place among the global's sites, as the source writes them, from 1. -/
  ordinal : Nat
deriving DecidableEq, Hashable

inductive DefName where
  | global (name : GlobalName)
  | site (name : SiteName)
deriving DecidableEq, Hashable

/-- A global with its type, or a site with the types it captures and its function's type. -/
inductive Signature where
  | global (name : GlobalName) (ty : Ty)
  | site (name : SiteName) (captured : List Ty) (ty : Ty)

def Signature.name : Signature → DefName
  | .global n _ => .global n
  | .site n _ _ => .site n

/-- What a kept function captures, the types `Γ`, is data: no function and no structure value. -/
structure Captured (T : TypeTable) (Γ : List Ty) : Prop where
  within : (Ty.tuple Γ).within T.has = true
  structureFree : (Ty.tuple Γ).isStructureFree T = true
  noFn : (Ty.tuple Γ).holdsFn T = false

def Signature.Captures (T : TypeTable) : Signature → Prop
  | .global .. => True
  | .site _ Γ _ => Captured T Γ

/-- The signatures of definitions over the types `T`, found by name. A definition's body names only definitions before it
(`Code`), so the order of `signatures` is the evidence that evaluation ends. -/
structure SignatureTable (T : TypeTable) where
  signatures : Array Signature
  nodup : (signatures.toList.map (·.name)).Nodup
  captures : ∀ s ∈ signatures, s.Captures T
  places : Std.HashMap DefName Nat
  places_eq : ∀ n, places[n]? = signatures.toList.findIdx? (·.name == n)

namespace SignatureTable

variable {T : TypeTable}

def empty : SignatureTable T where
  signatures := #[]
  nodup := List.nodup_nil
  captures := fun _ h => by simp at h
  places := {}
  places_eq := fun n => by simp

def define (D : SignatureTable T) (s : Signature) (hn : ∀ x ∈ D.signatures, x.name ≠ s.name) (hc : s.Captures T) :
    SignatureTable T where
  signatures := D.signatures.push s
  nodup := by
    rw [Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨D.nodup, by simp, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [show b = s.name by simpa using hb]
    exact hn x (Array.mem_toList_iff.1 hx)
  captures := fun x hx => (Array.mem_push.1 hx).elim (D.captures x) fun h => h ▸ hc
  places := D.places.insert s.name D.signatures.size
  places_eq := fun n => by
    rw [Std.HashMap.getElem?_insert, D.places_eq, Array.toList_push, List.findIdx?_append]
    by_cases h : s.name = n
    · subst h
      have : D.signatures.toList.findIdx? (·.name == s.name) = none :=
        List.findIdx?_eq_none_iff.2 fun x hx => by simpa using hn x (Array.mem_toList_iff.1 hx)
      simp [this]
    · simp [h]

/-- The definitions `ss` after those of the table, in order. -/
def append (D : SignatureTable T) : (ss : List Signature) → ((D.signatures.toList ++ ss).map (·.name)).Nodup →
    (∀ s ∈ ss, s.Captures T) → {D' : SignatureTable T // D'.signatures.toList = D.signatures.toList ++ ss}
  | [], _, _ => ⟨D, by simp⟩
  | s :: ss, hn, hc =>
    have hs : ∀ x ∈ D.signatures, x.name ≠ s.name := fun x hx he => by
      rw [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ (List.mem_map_of_mem (Array.mem_toList_iff.2 hx)) _ (List.mem_map_of_mem List.mem_cons_self) he
    let ⟨D', h⟩ := (D.define s hs (hc s List.mem_cons_self)).append ss (by simpa [define] using hn)
      fun x hx => hc x (List.mem_cons_of_mem _ hx)
    ⟨D', by rw [h]; simp [define]⟩

theorem of_place {D : SignatureTable T} {n : DefName} {k : Nat} (h : D.places[n]? = some k) : ∃ s ∈ D.signatures, s.name = n := by
  rw [D.places_eq] at h
  obtain ⟨hk, hn, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨_, Array.mem_toList_iff.1 (List.getElem_mem hk), by simpa using hn⟩

theorem not_mem_of_place {D : SignatureTable T} {n : DefName} (h : D.places[n]? = none) : ∀ s ∈ D.signatures, s.name ≠ n := by
  rw [D.places_eq, List.findIdx?_eq_none_iff] at h
  exact fun s hs => by simpa using h s (Array.mem_toList_iff.2 hs)

end SignatureTable

/-- A program's types and the signatures of its definitions. -/
structure Signatures extends TypeTable, SignatureTable toTypeTable

namespace Signatures

instance : Coe Signatures TypeTable := ⟨toTypeTable⟩

abbrev size (T : Signatures) : Nat := T.signatures.size

/-- The `k`-th signature is `s`, and `k` is before `n`. -/
def At (T : Signatures) (n : Nat) (s : Signature) : Prop := ∃ k < n, T.signatures[k]? = some s

/-- A global of type `t` among the first `n` definitions. -/
structure GlobalBelow (T : Signatures) (n : Nat) (t : Ty) where
  name : GlobalName
  found : T.At n (.global name t)

/-- A site among the first `n` definitions that captures `Γ` and whose function has the type `t`. -/
structure SiteBelow (T : Signatures) (n : Nat) (Γ : List Ty) (t : Ty) where
  name : SiteName
  found : T.At n (.site name Γ t)

abbrev Global (T : Signatures) : Ty → Type := T.GlobalBelow T.size

abbrev Site (T : Signatures) : List Ty → Ty → Type := T.SiteBelow T.size

variable {T : Signatures}

theorem At.lt_size {n : Nat} {s : Signature} (h : T.At n s) : T.At T.size s := by
  obtain ⟨k, -, hs⟩ := h
  exact ⟨k, (Array.getElem?_eq_some_iff.1 hs).1, hs⟩

theorem At.mem {n : Nat} {s : Signature} (h : T.At n s) : s ∈ T.signatures := by
  obtain ⟨k, -, hs⟩ := h; exact Array.mem_of_getElem? hs

theorem places_of_getElem? {k : Nat} {s : Signature} (hs : T.signatures[k]? = some s) : T.places[s.name]? = some k := by
  rw [T.places_eq, List.findIdx?_eq_some_iff_getElem]
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 (Array.getElem?_toList (xs := T.signatures) ▸ hs)
  refine ⟨hl, by simp [he], fun j hj => ?_⟩
  have := (List.pairwise_iff_getElem.1 T.nodup) j k (by rw [List.length_map]; omega) (by simpa using hl) hj
  simp only [List.getElem_map] at this
  simpa [← he] using this

/-- The place of a definition of the program. -/
def At.place {n : Nat} {s : Signature} (h : T.At n s) : Nat :=
  T.places[s.name]?.get (by obtain ⟨k, -, hs⟩ := h; rw [places_of_getElem? hs]; rfl)

theorem At.place_eq {n k : Nat} {s : Signature} (h : T.At n s) (hs : T.signatures[k]? = some s) : h.place = k := by
  simp [At.place, places_of_getElem? hs]

theorem At.place_lt {n : Nat} {s : Signature} (h : T.At n s) : h.place < n := by
  obtain ⟨k, hk, hs⟩ := id h; rw [h.place_eq hs]; exact hk

theorem At.getElem?_place {n : Nat} {s : Signature} (h : T.At n s) : T.signatures[h.place]? = some s := by
  obtain ⟨k, -, hs⟩ := id h; rw [h.place_eq hs]; exact hs

def GlobalBelow.any {n : Nat} {t : Ty} (g : T.GlobalBelow n t) : T.Global t := ⟨g.name, g.found.lt_size⟩

def SiteBelow.any {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : T.Site Γ t := ⟨s.name, s.found.lt_size⟩

theorem SiteBelow.captures {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : Captured T Γ :=
  T.captures _ s.found.mem

theorem SiteBelow.hΓ {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : (Ty.tuple Γ).isStructureFree T = true :=
  s.captures.structureFree

theorem SiteBelow.hF {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : (Ty.tuple Γ).holdsFn T = false :=
  s.captures.noFn

/-- The definitions as they are, over a table with one more declaration. -/
def push (T : Signatures) (d : CheckedDecl T.has) : Signatures where
  toTypeTable := T.toTypeTable.push d
  signatures := T.signatures
  nodup := T.nodup
  captures := fun s hs => by
    have h := T.captures s hs
    cases s with
    | global => trivial
    | site n Γ t =>
      obtain ⟨hw, hd, hf⟩ := h
      refine ⟨?_, ?_, ?_⟩
      · rw [TypeTable.has_push]; exact Ty.within_mono (fun n hn => by simp [Declaration.adding, hn]) _ hw
      · rw [← hd]; exact TyAlg.foldBy_push d _ _ hw
      · rw [← hf]; exact TyAlg.foldBy_push d _ _ hw
  places := T.places
  places_eq := T.places_eq

def empty : Signatures := ⟨TypeTable.empty, .empty⟩

end Signatures

end Tazuna.Ir
