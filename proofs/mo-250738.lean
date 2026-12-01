import OMAStatements.S_mo_250738

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_250738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    let g : ℝ → ℝ := fun z ↦ min 1 ((u * z) ^ 2)
    have hpos : Integrable g (Measure.dirac 1) := integrable_dirac (by simp)
    have hneg : Integrable g (Measure.dirac (-1)) := integrable_dirac (by simp)
    change (∫ z, g z ∂(Measure.dirac 1 + Measure.dirac (-1))) = 2 * min 1 (u ^ 2)
    rw [integral_add_measure hpos hneg, integral_dirac, integral_dirac]
    simp [g, two_mul]
  · intro u
    calc
      2 * min 1 (u ^ 2) ≤ 2 * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = 2 := mul_one _
  · intro Ω _ μ f hf
    let s : Set Ω := {x | |f x| ≤ 1}
    have hs : MeasurableSet s := measurableSet_le hf.abs measurable_const
    have hcompl : sᶜ = {x | 1 < |f x|} := by
      ext x
      simp [s, not_le]
    have hsq (x : Ω) : f x ^ 2 ≤ 1 ↔ |f x| ≤ 1 := by
      simpa only [one_pow, abs_one] using (sq_le_sq (a := f x) (b := (1 : ℝ)))
    have hsmall :
        (∫⁻ x in s, ENNReal.ofReal (min 1 (f x ^ 2)) ∂μ) =
          ∫⁻ x in s, ENNReal.ofReal (f x ^ 2) ∂μ := by
      apply setLIntegral_congr_fun hs
      intro x hx
      simp only [min_eq_right ((hsq x).2 hx)]
    have hlarge : (∫⁻ x in sᶜ, ENNReal.ofReal (min 1 (f x ^ 2)) ∂μ) = μ sᶜ := by
      calc
        _ = ∫⁻ _ in sᶜ, (1 : ENNReal) ∂μ := by
          apply setLIntegral_congr_fun hs.compl
          intro x hx
          have hlt : 1 < f x ^ 2 := lt_of_not_ge fun h ↦ hx ((hsq x).1 h)
          simp only [min_eq_left hlt.le, ENNReal.ofReal_one]
        _ = μ sᶜ := by rw [setLIntegral_const, one_mul]
    rw [← lintegral_add_compl _ hs, hsmall, hlarge, hcompl]
