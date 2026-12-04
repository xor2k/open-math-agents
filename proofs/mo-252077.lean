import OMAStatements.S_mo_252077
open OMA.S_mo_252077

theorem OMA.solution : type_of% @OMA.S_mo_252077.main := by
  intro H _ _ _ e
  refine ⟨fun z : ℝ => (z * z) • e 0, fun z : ℝ => z • e 0, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.mul contDiff_id).smul contDiff_const
  · exact contDiff_id.smul contDiff_const
  · intro z
    by_cases hz : z = 0
    · subst z
      exact ⟨0, fun i => by simp⟩
    · refine ⟨z⁻¹, fun i => ?_⟩
      simp [map_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  · rintro ⟨a, ha, heq⟩
    have h : ∀ z : ℝ, z ≠ 0 → a z * z = 1 := by
      intro z hz
      have hz' := heq z 0
      simp [map_smul, smul_eq_mul, HilbertBasis.repr_self] at hz'
      apply mul_right_cancel₀ hz
      simpa [mul_assoc] using hz'
    have hc : Continuous (fun z : ℝ => a z * z) := ha.mul continuous_id
    have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    have hzero : (fun z : ℝ => a z * z) 0 = 1 := by
      have hall : Set.EqOn (fun z : ℝ => a z * z) (fun _ : ℝ => (1 : ℝ))
          (closure ({0}ᶜ : Set ℝ)) :=
        (show Set.EqOn (fun z : ℝ => a z * z) (fun _ : ℝ => (1 : ℝ))
          ({0}ᶜ : Set ℝ) from fun z hz => h z hz).closure hc continuous_const
      apply hall
      rw [hd.closure_eq]
      exact Set.mem_univ _
    simp at hzero
