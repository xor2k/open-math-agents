import OMAStatements.S_mo_378117
open OMA.S_mo_378117

theorem OMA.solution : type_of% @OMA.S_mo_378117.main := by
  intro V _ _ _ ω hAlt hω n hn L
  have hrefl : ω.IsRefl := by
    intro x y hxy
    have h := hAlt (x + y)
    simp only [map_add, LinearMap.add_apply, hAlt, hxy, zero_add, add_zero] at h
    exact h
  have hmem (W : Submodule ℝ V) (x : V) :
      x ∈ ω.orthogonal W ↔ ∀ y ∈ W, ω y x = 0 := Iff.rfl
  have hdim :
      Module.finrank ℝ (ω.orthogonal L) + Module.finrank ℝ L = Module.finrank ℝ V := by
    have hle := Submodule.finrank_le L
    rw [LinearMap.BilinForm.finrank_orthogonal hω L]
    omega
  have hdouble := LinearMap.BilinForm.orthogonal_orthogonal hω hrefl L
  constructor
  · constructor
    · intro h
      constructor
      · intro x hx y hy
        exact (hmem L y).mp (h.symm ▸ hy) x hx
      · rw [h, hn] at hdim
        omega
    · rintro ⟨hiso, hL⟩
      have hle : L ≤ ω.orthogonal L := by
        intro x hx
        exact (hmem L x).mpr fun y hy => hiso y hy x hx
      apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
      omega
  · constructor
    · intro dH X hX
      have ht : X ∈ L ↔ ∀ v ∈ ω.orthogonal L, dH v = 0 := by
        conv_lhs => rw [← hdouble]
        constructor
        · intro hx v hv
          rw [← hX]
          exact hrefl v X ((hmem (ω.orthogonal L) X).mp hx v hv)
        · intro hz
          apply (hmem (ω.orthogonal L) X).mpr
          intro v hv
          apply hrefl X v
          rw [hX]
          exact hz v hv
      exact ⟨ht, fun h => by simpa only [h] using ht⟩
    · intro e he
      ext x
      constructor
      · intro hx
        apply Submodule.mem_map.mpr
        refine ⟨e.symm x, (hmem L _).mpr ?_, e.apply_symm_apply x⟩
        intro y hy
        rw [← he, e.apply_symm_apply]
        exact (hmem _ _).mp hx (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
      · intro hx
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
        apply (hmem _ _).mpr
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
        exact (he w z).trans ((hmem L z).mp hz w hw)
