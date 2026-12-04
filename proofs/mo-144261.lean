import OMAStatements.S_mo_144261

open OMA.S_mo_144261
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_144261.main := by
  intro X _ μ ψ hψ
  let f : X → ℝ≥0∞ := fun x => ENNReal.ofReal (‖ψ x‖ ^ 2)
  have hnorm : eLpNorm (⇑ψ) 2 μ = 1 := by
    rw [← Lp.enorm_def, ← ofReal_norm, hψ]
    simp
  have hf : ∫⁻ x, f x ∂μ = 1 := by
    have he : eLpNorm (⇑ψ) 2 μ = (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      norm_num
      congr 1
      apply lintegral_congr
      intro x
      simp [f, ENNReal.ofReal_pow, ofReal_norm]
    have h := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) (he.symm.trans hnorm)
    change ((∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = (1 : ℝ≥0∞) ^ (2 : ℝ) at h
    rw [← ENNReal.rpow_mul] at h
    norm_num at h
    exact h
  refine ⟨μ.withDensity f, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [withDensity_apply f MeasurableSet.univ]
    simpa using hf
  · intro s hs
    exact withDensity_apply f hs
  · intro ν hν
    ext s hs
    rw [hν.2 s hs, withDensity_apply f hs]
