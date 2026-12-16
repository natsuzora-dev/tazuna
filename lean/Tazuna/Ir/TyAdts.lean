import Tazuna.Ir.TyWithin
import Tazuna.Ir.TyRequests

/-! What the variants of a declaration keep: the loader checks each declaration's variant names, atoms and field labels,
and instantiation keeps them, so a value's wire form and canonical order need no check of their own. -/

namespace Tazuna.Ir

-- A field without a label is keyed by its position, as Gleam writes it.
set_option linter.tazuna.silentDefault false in
def labelKeys (ls : List (Option String)) : List String :=
  ls.zipIdx.map fun (l, k) => l.getD (toString k)

def labelIn (T : List TypeDecl) (l : String) : Bool :=
  T.any fun d => d.variants.any fun v => v.fields.any (·.label == some l)

namespace Ty

/-- Whether the variants of a type of the `i`-th declaration are told apart: `Nil`'s is the one variant without fields,
and otherwise their names, their atoms and each one's wire keys are distinct and each label is one `L` holds. -/
def altsOk (L : String → Bool) (i : Nat) (vs : List (Alt Ty)) : Bool :=
  (i != PreludeTy.nil.index || vs.map (·.fields.length) == [0]) && decide (vs.map (·.name)).Nodup &&
    decide (vs.map (atomName ·.name)).Nodup &&
    vs.all fun a => decide (labelKeys a.labels).Nodup && a.labels.all (·.all L)

variable {L : String → Bool}

theorem instss_shape (args : List Ty) : (vs : List (Alt Ty)) →
    (instss args vs).map (fun a => (a.name, a.labels)) = vs.map (fun a => (a.name, a.labels))
  | [] => rfl
  | ⟨n, fs⟩ :: vs => by
    have hf : ∀ fs : List (Field Ty), (instFields args fs).map Field.label = fs.map Field.label := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih => obtain ⟨_, _⟩ := f; simp [instFields, ih]
    simp [instss, Alt.labels, hf, instss_shape args vs]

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

end Ty

theorem labelIn_of_prefix {T T' : List TypeDecl} (h : T <+: T') {l : String} (hl : labelIn T l = true) :
    labelIn T' l = true := by
  obtain ⟨d, hd, hv⟩ := List.any_eq_true.1 hl
  exact List.any_eq_true.2 ⟨d, h.subset hd, hv⟩

end Tazuna.Ir
