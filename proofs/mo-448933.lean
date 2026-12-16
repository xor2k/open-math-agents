import OMAStatements.S_mo_448933

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL h0 hinf ν
  have hmap : ν.map T = OMA.S_mo_448933.posterior (μ.map T) L := by
    simp only [ν, OMA.S_mo_448933.posterior]
    rw [lintegral_map hL hT]
    ext s hs
    rw [Measure.map_apply hT hs, Measure.smul_apply, Measure.smul_apply,
      withDensity_apply _ (hT hs), withDensity_apply _ hs]
    congr 1
    rw [setLIntegral_map hs hL hT]
    rfl
  refine ⟨?_, hmap, ?_, ?_⟩
  · simp only [ν, OMA.S_mo_448933.posterior, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Function.comp_apply]
    exact ENNReal.inv_mul_cancel h0 hinf
  · intro Y _ F hF
    rw [← Measure.map_map hF hT, hmap]
  · intro v hv
    have hEq : (w ∘ OMA.S_mo_448933.observe v t ∘ T) = (L ∘ T) := by
      ext z
      simp only [L, Function.comp_apply, OMA.S_mo_448933.observe]
      congr 1
      ext j
      exact hv z j
    simp only [ν, hEq]
