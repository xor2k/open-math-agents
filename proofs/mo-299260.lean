import OMAStatements.S_mo_299260

open OMA.S_mo_299260

private lemma twist_mul_eq {H L : Type*} [Group H] [Group L]
    (x y : L) (f : H →* L) : twist x (twist y f) = twist (x * y) f := by
  apply MonoidHom.ext
  intro h
  change x * (y * f h * y⁻¹) * x⁻¹ = (x * y) * f h * (x * y)⁻¹
  group

private lemma twist_one_eq {H L : Type*} [Group H] [Group L]
    (f : H →* L) : twist 1 f = f := by
  apply MonoidHom.ext
  intro h
  change (1 : L) * f h * (1 : L)⁻¹ = f h
  simp

private lemma twist_fixed_iff {H L : Type*} [Group H] [Group L]
    (x : L) (f : H →* L) :
    twist x f = f ↔ x ∈ Subgroup.centralizer (Set.range f) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro hx y hy
    obtain ⟨h, rfl⟩ := hy
    have hh := DFunLike.congr_fun hx h
    change x * f h * x⁻¹ = f h at hh
    have hc : x * f h = f h * x := by
      simpa [mul_assoc] using congrArg (fun z : L => z * x) hh
    first | exact hc | exact hc.symm
  · intro hx
    apply MonoidHom.ext
    intro h
    change x * f h * x⁻¹ = f h
    have hh := hx (f h) ⟨h, rfl⟩
    have hc : x * f h = f h * x := by
      first | exact hh | exact hh.symm
    rw [hc]
    simp [mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_299260.main := by
  intro H L _ _ _ G f
  constructor
  · apply Set.ext
    intro g
    exact twist_fixed_iff (g : L) f
  · intro a b _ _
    constructor
    · rintro ⟨g, hg⟩
      rw [twist_mul_eq] at hg
      let x : L := (g : L) * a
      change twist x f = twist b f at hg
      have hh := congrArg (fun k : H →* L => twist x⁻¹ k) hg
      change twist x⁻¹ (twist x f) = twist x⁻¹ (twist b f) at hh
      simp only [twist_mul_eq, inv_mul_cancel, twist_one_eq] at hh
      refine ⟨g, ⟨x⁻¹ * b, (twist_fixed_iff _ _).mp hh.symm⟩, ?_⟩
      change b = x * (x⁻¹ * b)
      simp [← mul_assoc]
    · rintro ⟨g, c, hb⟩
      have hc := (twist_fixed_iff (c : L) f).mpr c.property
      refine ⟨g, ?_⟩
      calc
        twist (g : L) (twist a f) = twist ((g : L) * a) f :=
          twist_mul_eq _ _ _
        _ = twist ((g : L) * a) (twist (c : L) f) := by rw [hc]
        _ = twist ((g : L) * a * (c : L)) f := twist_mul_eq _ _ _
        _ = twist b f := by rw [hb]
