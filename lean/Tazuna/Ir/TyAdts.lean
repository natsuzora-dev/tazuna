import Tazuna.Ir.TyWithin
import Tazuna.Ir.TyRequests

/-! What the variants of every custom type a program's types hold keep from the declarations: the loader checks each
declaration's variant names, atoms and field labels, and instantiation keeps them, so a value's wire form and canonical
order need no check of their own. -/

namespace Tazuna.Ir

-- A field without a label is keyed by its position, as Gleam writes it.
set_option linter.tazuna.silentDefault false in
def labelKeys (ls : List (Option String)) : List String :=
  ls.zipIdx.map fun (l, k) => l.getD (toString k)

/-- Whether a declaration of the table labels a field `l`. -/
def labelIn (T : List TypeDecl) (l : String) : Bool :=
  T.any fun d => d.variants.any fun v => v.fields.any (·.label == some l)

namespace Ty

/-- Whether the variants of a type of the `i`-th declaration are told apart: `Nil`'s is the one variant without fields,
and otherwise their names, their atoms and each one's wire keys are distinct and each label is one `L` holds. -/
def altsOk (L : String → Bool) (i : Nat) (vs : List (Alt Ty)) : Bool :=
  (i != PreludeTy.nil.index || vs.map (·.fields.length) == [0]) && decide (vs.map (·.name)).Nodup &&
    decide (vs.map (atomName ·.name)).Nodup &&
    vs.all fun a => decide (labelKeys a.labels).Nodup && a.labels.all (·.all L)

mutual
/-- `altsOk` of every custom type the type holds. -/
def adtsOk (L : String → Bool) : Ty → Bool
  | .adt i ts vs => altsOk L i vs && adtsOks L ts && adtsOkss L vs
  | .list t | .bag t => adtsOk L t
  | .tuple ts | .dsl _ ts => adtsOks L ts
  | .fn ps r => adtsOks L ps && adtsOk L r
  | .table k v => adtsOk L k && adtsOk L v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def adtsOks (L : String → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => adtsOk L t && adtsOks L ts
def adtsOkss (L : String → Bool) : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => adtsOkFields L fs && adtsOkss L vs
def adtsOkFields (L : String → Bool) : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => adtsOk L t && adtsOkFields L fs
end

variable {L : String → Bool}

@[simp] theorem adtsOks_iff : {ts : List Ty} → adtsOks L ts = true ↔ ∀ t ∈ ts, adtsOk L t = true
  | [] => by simp [adtsOks]
  | t :: ts => by simp [adtsOks, adtsOks_iff]

@[simp] theorem adtsOkFields_iff : {fs : List (Field Ty)} → adtsOkFields L fs = true ↔ ∀ f ∈ fs, adtsOk L f.ty = true
  | [] => by simp [adtsOkFields]
  | ⟨_, t⟩ :: fs => by simp [adtsOkFields, adtsOkFields_iff]

@[simp] theorem adtsOkss_iff : {vs : List (Alt Ty)} → adtsOkss L vs = true ↔ ∀ a ∈ vs, ∀ t ∈ a.tys, adtsOk L t = true
  | [] => by simp [adtsOkss]
  | ⟨_, fs⟩ :: vs => by simp [adtsOkss, adtsOkss_iff, Alt.tys]

@[simp] theorem adtsOk_adt {i : Nat} {ts : List Ty} {vs : List (Alt Ty)} : adtsOk L (.adt i ts vs) = true ↔
    altsOk L i vs = true ∧ (∀ t ∈ ts, adtsOk L t = true) ∧ ∀ a ∈ vs, ∀ t ∈ a.tys, adtsOk L t = true := by
  simp [adtsOk, and_assoc]

theorem instss_shape (args : List Ty) : (vs : List (Alt Ty)) →
    (instss args vs).map (fun a => (a.name, a.labels)) = vs.map (fun a => (a.name, a.labels))
  | [] => rfl
  | ⟨n, fs⟩ :: vs => by
    have hf : ∀ fs : List (Field Ty), (instFields args fs).map Field.label = fs.map Field.label := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih => obtain ⟨_, _⟩ := f; simp [instFields, ih]
    simp [instss, Alt.labels, hf, instss_shape args vs]

/-- `altsOk` reads only the variants' names and labels, which instantiation keeps. -/
theorem altsOk_shape {i : Nat} {vs ws : List (Alt Ty)}
    (h : vs.map (fun a => (a.name, a.labels)) = ws.map (fun a => (a.name, a.labels))) : altsOk L i vs = altsOk L i ws := by
  have hn : vs.map (·.name) = ws.map (·.name) := by
    have := congrArg (List.map Prod.fst) h; simpa [List.map_map, Function.comp_def] using this
  have ha : vs.map (atomName ·.name) = ws.map (atomName ·.name) := by
    have := congrArg (List.map (atomName ·.1)) h; simpa [List.map_map, Function.comp_def] using this
  have hl : vs.map (·.labels) = ws.map (·.labels) := by
    have := congrArg (List.map Prod.snd) h; simpa [List.map_map, Function.comp_def] using this
  have hlen : vs.map (·.fields.length) = ws.map (·.fields.length) := by
    have := congrArg (List.map List.length) hl; simpa [List.map_map, Function.comp_def, Alt.labels] using this
  have hall : (vs.all fun a => decide (labelKeys a.labels).Nodup && a.labels.all (·.all L)) =
      (ws.all fun a => decide (labelKeys a.labels).Nodup && a.labels.all (·.all L)) := by
    have e : ∀ us : List (Alt Ty), (us.all fun a => decide (labelKeys a.labels).Nodup && a.labels.all (·.all L)) =
        ((us.map (·.labels)).all fun ls => decide (labelKeys ls).Nodup && ls.all (·.all L)) := fun us => by
      simp [List.all_map, Function.comp_def]
    rw [e vs, e ws, hl]
  simp only [altsOk, hn, ha, hlen, hall]

mutual
theorem adtsOk_inst {args : List Ty} (ha : ∀ a ∈ args, adtsOk L a = true) : (t : Ty) → adtsOk L t = true →
    adtsOk L (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, adtsOk] at h ⊢; exact adtsOk_inst ha t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [inst, adtsOk] at h ⊢; exact adtsOks_inst ha ts h
  | .fn ps r, h => by
    simp only [inst, adtsOk, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOks_inst ha ps h.1, adtsOk_inst ha r h.2⟩
  | .adt i ts vs, h => by
    simp only [inst, adtsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨(altsOk_shape (instss_shape args vs)).trans h.1.1, adtsOks_inst ha ts h.1.2⟩, adtsOkss_inst ha vs h.2⟩
  | .table k v, h => by
    simp only [inst, adtsOk, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOk_inst ha k h.1, adtsOk_inst ha v h.2⟩
theorem adtsOks_inst {args : List Ty} (ha : ∀ a ∈ args, adtsOk L a = true) : (ts : List Ty) →
    adtsOks L ts = true → adtsOks L (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, adtsOks, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOk_inst ha t h.1, adtsOks_inst ha ts h.2⟩
theorem adtsOkss_inst {args : List Ty} (ha : ∀ a ∈ args, adtsOk L a = true) : (vs : List (Alt Ty)) →
    adtsOkss L vs = true → adtsOkss L (instss args vs) = true
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [instss, adtsOkss, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOkFields_inst ha fs h.1, adtsOkss_inst ha vs h.2⟩
theorem adtsOkFields_inst {args : List Ty} (ha : ∀ a ∈ args, adtsOk L a = true) : (fs : List (Field Ty)) →
    adtsOkFields L fs = true → adtsOkFields L (instFields args fs) = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [instFields, adtsOkFields, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOk_inst ha t h.1, adtsOkFields_inst ha fs h.2⟩
end

theorem altsOk_mono {L' : String → Bool} (hL : ∀ l, L l = true → L' l = true) {i : Nat} {vs : List (Alt Ty)}
    (h : altsOk L i vs = true) : altsOk L' i vs = true := by
  simp only [altsOk, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true] at h ⊢
  refine ⟨h.1, fun a ha => ⟨(h.2 a ha).1, fun l hl x hx => hL x ((h.2 a ha).2 l hl x hx)⟩⟩

mutual
theorem adtsOk_mono {L' : String → Bool} (hL : ∀ l, L l = true → L' l = true) : (t : Ty) → adtsOk L t = true →
    adtsOk L' t = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ | .param _, _ => rfl
  | .list t, h | .bag t, h => by simp only [adtsOk] at h ⊢; exact adtsOk_mono hL t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [adtsOk] at h ⊢; exact adtsOks_mono hL ts h
  | .fn ps r, h => by
    simp only [adtsOk, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOks_mono hL ps h.1, adtsOk_mono hL r h.2⟩
  | .adt i ts vs, h => by
    simp only [adtsOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨altsOk_mono hL h.1.1, adtsOks_mono hL ts h.1.2⟩, adtsOkss_mono hL vs h.2⟩
  | .table k v, h => by
    simp only [adtsOk, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOk_mono hL k h.1, adtsOk_mono hL v h.2⟩
theorem adtsOks_mono {L' : String → Bool} (hL : ∀ l, L l = true → L' l = true) : (ts : List Ty) →
    adtsOks L ts = true → adtsOks L' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [adtsOks, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOk_mono hL t h.1, adtsOks_mono hL ts h.2⟩
theorem adtsOkss_mono {L' : String → Bool} (hL : ∀ l, L l = true → L' l = true) : (vs : List (Alt Ty)) →
    adtsOkss L vs = true → adtsOkss L' vs = true
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [adtsOkss, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOkFields_mono hL fs h.1, adtsOkss_mono hL vs h.2⟩
theorem adtsOkFields_mono {L' : String → Bool} (hL : ∀ l, L l = true → L' l = true) : (fs : List (Field Ty)) →
    adtsOkFields L fs = true → adtsOkFields L' fs = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [adtsOkFields, Bool.and_eq_true] at h ⊢
    exact ⟨adtsOk_mono hL t h.1, adtsOkFields_mono hL fs h.2⟩
end

end Ty

theorem labelIn_of_prefix {T T' : List TypeDecl} (h : T <+: T') {l : String} (hl : labelIn T l = true) :
    labelIn T' l = true := by
  obtain ⟨d, hd, hv⟩ := List.any_eq_true.1 hl
  exact List.any_eq_true.2 ⟨d, h.subset hd, hv⟩

/-- What the elaborator keeps of every type it builds: it is within the type table, each `RequestClosure` in it keeps
a function that returns requests, its custom types' variants are told apart (`Ty.adtsOk`), and, where `ground` holds, it
has no type parameter. -/
abbrev Ty.Ok (T : List TypeDecl) (ground : Bool) (t : Ty) : Prop :=
  t.within T.length = true ∧ t.requestsOk = true ∧ t.adtsOk (labelIn T) = true ∧ (ground = true → t.paramsBelow 0 = true)

end Tazuna.Ir
