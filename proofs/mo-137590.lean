import OMAStatements.S_mo_137590

open OMA.S_mo_137590 MeasureTheory
open scoped Interval Matrix Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_137590.main := by
  intro p q u hu hgroup
  have hinv : Continuous (fun s : V => (u s)⁻¹) := by
    have heq (s : V) : (u s)⁻¹ = (u s).adjugate := by
      simp [Matrix.inv_def, (hgroup s).2, Ring.inverse_one]
    simpa only [heq] using hu.continuous.matrix_adjugate
  have hderiv : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hcoeff : Continuous (coeff u) := by
    unfold coeff
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · have hparam : Continuous (Function.uncurry (fun (s : V) (r : ℝ) => coeff u (r, s.2))) :=
      hcoeff.comp (continuous_snd.prodMk continuous_fst.snd)
    change Continuous (fun s : V => ∫ r in (0 : ℝ)..s.1, coeff u (r, s.2))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hparam continuous_fst
  · intro t z
    have hz : Continuous (fun r : ℝ => coeff u (r, z)) :=
      hcoeff.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable 0 t)
      hz.stronglyMeasurable.stronglyMeasurableAtFilter hz.continuousAt
  · -- The bottom primitive is zero and the interval direction annihilates the lateral form.
    simp [F, H]
