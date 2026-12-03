import OMAStatements.S_mo_452713
open OMA.S_mo_452713
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  let C : ℝ := (max M 0 + 1) / volume.real Ω
  have hC : 0 < C := div_pos (by linarith [le_max_right M 0]) hΩ
  refine ⟨C, ?_, ?_⟩
  · intro x
    apply hasFDerivAt_const
  · calc
      M < max M 0 + 1 := by linarith [le_max_left M 0]
      _ = volume.real Ω * C := by
        dsimp only [C]
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hΩ)]
      _ = ∫ _ in Ω, |C| := by
        simp only [integral_const, abs_of_pos hC, smul_eq_mul, Measure.real,
          Measure.restrict_apply_univ]
