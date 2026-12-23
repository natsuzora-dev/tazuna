import Tazuna.Semantics.Eval

/-! A program written by hand, for the examples: each definition's signature, and its body over the definitions before it. -/

namespace Tazuna.Ir.Handwritten

variable (X : TypeTable) (ss : List Signature)

structure Lawful : Prop where
  nodup : (ss.map (·.name)).Nodup
  captures : ∀ s ∈ ss, s.Captures X

variable {ss} (h : Lawful X ss)

abbrev signatures : Signatures := ⟨X, (SignatureTable.empty.append ss h.nodup h.captures).1⟩

theorem getElem?_signatures (k : Nat) : (signatures X h).signatures[k]? = ss[k]? := by
  rw [← Array.getElem?_toList, (SignatureTable.empty.append ss h.nodup h.captures).2]; rfl

/-- The body of each signature, over any number of definitions that holds those before it. -/
abbrev Bodies : Type := (i : Fin ss.length) → (n : Nat) → i.1 ≤ n → Expr (signatures X h) n ss[i].captured ss[i].ty

variable {X h}

def global {n : Nat} (name : GlobalName) (i : Nat) {t : Ty} (hs : ss[i]? = some (.global name t) := by rfl) (hi : i < n := by omega) :
    (signatures X h).GlobalBelow n t :=
  ⟨name, i, hi, (getElem?_signatures X h i).trans hs⟩

def site {n : Nat} (name : SiteName) (i : Nat) {Γ : List Ty} {t : Ty} (hs : ss[i]? = some (.site name Γ t) := by rfl)
    (hi : i < n := by omega) : (signatures X h).SiteBelow n Γ t :=
  ⟨name, i, hi, (getElem?_signatures X h i).trans hs⟩

theorem lt_size {i : Nat} {s : Signature} (hs : ss[i]? = some s) : i < (signatures X h).size := by
  rw [Signatures.size, ← Array.length_toList, (SignatureTable.empty.append ss h.nodup h.captures).2]
  exact (List.getElem?_eq_some_iff.1 hs).1

variable (b : Bodies X h)

/-- The body of the `i`-th definition, at the signature it is known by. -/
def bodyAt (i : Nat) {s : Signature} (hs : ss[i]? = some s) (n : Nat) (hn : i ≤ n) :
    Expr (signatures X h) n s.captured s.ty :=
  (List.getElem?_eq_some_iff.1 hs).2 ▸ b ⟨i, (List.getElem?_eq_some_iff.1 hs).1⟩ n hn

def code : Code (signatures X h) where
  definition := fun k s hs =>
    let e := bodyAt b k ((getElem?_signatures X h k).symm.trans hs) k (Nat.le_refl k)
    match s, e with
    | .global .., e => e
    | .site .., e => ⟨default, e⟩

/-- What the program's content gives its sites. An example computes it as it runs (`run`): the kernel hashes no name. -/
class Contents where
  infos : Vector (Option SiteInfo) (signatures X h).size
  infos_eq : (code b).infos = .ok infos

def run {α : Type} (f : [Contents b] → α) : Option α :=
  match h : (code b).infos with
  | .ok infos => some (@f ⟨infos, h⟩)
  | .error _ => none

/-- Whether an example holds. -/
def holds (example_ : [Contents b] → Bool) : Bool := run b example_ == some true

abbrev program [Contents b] : Program := ⟨signatures X h, code b, Contents.infos b, Contents.infos_eq⟩

theorem site_body [Contents b] {n : Nat} (name : SiteName) (i : Nat) {Γ : List Ty} {t : Ty} (hs : ss[i]? = some (.site name Γ t))
    (hi : i < n) (ρ : Ty.dens (signatures X h) Γ) :
    ((program b).code.site (site (h := h) name i hs hi)).body.eval (program b).look ρ =
      (bodyAt b i hs i (Nat.le_refl i)).eval (program b).look ρ := by
  have go : ∀ (k : Nat) (hk : (signatures X h).signatures[k]? = some (.site name Γ t)), k = i →
      (SiteBodyAt.body ((code b).definition k _ hk)).eval (program b).look ρ = (bodyAt b i hs i (Nat.le_refl i)).eval (program b).look ρ := by
    rintro k hk rfl; rfl
  exact go _ _ ((site (X := X) (h := h) name i hs hi).2.place_eq ((getElem?_signatures X h i).trans hs))

end Tazuna.Ir.Handwritten
