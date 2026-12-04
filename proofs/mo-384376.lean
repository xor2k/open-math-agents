import OMAStatements.S_mo_384376

open OMA.S_mo_384376

theorem OMA.solution : type_of% @OMA.S_mo_384376.main := by
  constructor
  · first
    | exact ⟨Real.expHomeomorph.symm.prodCongr (Homeomorph.refl ℝ)⟩
    | exact ⟨Real.expOrderIso.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ)⟩
  · refine ⟨fun r : ℝ => r ^ 2, ?_, ?_, ?_⟩
    · exact (contDiff_id.pow 2).contDiffOn
    · intro r hr
      positivity
    · have hderiv : deriv (fun r : ℝ => r ^ 2) = fun r => 2 * r := by
        funext r
        convert ((hasDerivAt_id r).pow 2).deriv using 1 <;> norm_num
      have hsecond (r : ℝ) : deriv (fun x : ℝ => 2 * x) r = 2 := by
        simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).deriv
      intro δ hδ B hB
      let r := min (δ / 2) (1 / (B + 1))
      have hB1 : 0 < B + 1 := by linarith
      have hr : 0 < r := lt_min (by positivity) (div_pos one_pos hB1)
      have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hrB : r * (B + 1) ≤ 1 :=
        (le_div_iff₀ hB1).mp (min_le_right _ _)
      have hr1 : r ≤ 1 := by nlinarith [mul_pos hr hB]
      have hBr : B * r ≤ 1 := by nlinarith
      have hBr2 : B * r ^ 2 ≤ r := by
        nlinarith [mul_le_mul_of_nonneg_right hBr hr.le]
      refine ⟨r, ⟨hr, hrδ⟩, ?_⟩
      rw [hderiv, hsecond]
      change -(2 : ℝ) / r ^ 2 < -B
      apply (div_lt_iff₀ (by positivity : 0 < r ^ 2)).2
      linarith
