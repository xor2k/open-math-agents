import OMAStatements.S_mo_337098

open CategoryTheory

/-- An isomorphism represented by a fraction has an invertible localized numerator. -/
theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C D _ _ L W _ saturated X Y
  constructor
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
      have : IsIso (L.map φ.s) := Localization.inverts L W φ.s φ.hs
      refine ⟨φ.Y', φ.f, φ.s, saturated φ.f ?_, φ.hs⟩
      rw [← φ.map_comp_map_s L (Localization.inverts L W), ← hφ]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      exact ⟨Localization.isoOfHom L W f hf ≪≫ (Localization.isoOfHom L W g hg).symm⟩
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W e.hom
      have : IsIso (L.map φ.s) := Localization.inverts L W φ.s φ.hs
      refine ⟨φ.X', φ.s, φ.f, φ.hs, saturated φ.f ?_⟩
      rw [← φ.map_s_comp_map L (Localization.inverts L W), ← hφ]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      exact ⟨(Localization.isoOfHom L W f hf).symm ≪≫ Localization.isoOfHom L W g hg⟩
