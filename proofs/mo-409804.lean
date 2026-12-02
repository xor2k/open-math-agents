import OMAStatements.S_mo_409804

open Filter MeasureTheory ProbabilityTheory Set
open OMA.S_mo_409804

private theorem gaussian_halfLine (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ t : ℝ, gaussianReal 0 1 (Iic t) = ENNReal.ofReal p := by
  let μ := gaussianReal 0 1
  have hcont : Continuous (cdf μ : ℝ → ℝ) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hnull : (cdf μ).measure {t} = 0 := by
      rw [measure_cdf]
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) (measure_singleton t)
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hnull
    have hleft : Function.leftLim (cdf μ) t = cdf μ t :=
      le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp hnull)
    exact continuousAt_iff_continuous_left_right.mpr
      ⟨continuousWithinAt_Iio_iff_Iic.mp
        ((cdf μ).mono.continuousWithinAt_Iio_iff_leftLim_eq.mpr hleft),
        (cdf μ).right_continuous t⟩
  have hpimage : p ∈ (cdf μ : ℝ → ℝ) '' (univ : Set ℝ) :=
    isPreconnected_univ.intermediate_value_Ioo (le_principal_iff.mpr (by simp))
      (le_principal_iff.mpr (by simp)) hcont.continuousOn (tendsto_cdf_atBot μ)
      (tendsto_cdf_atTop μ) ⟨hp, hp'⟩
  obtain ⟨t, -, ht⟩ := hpimage
  exact ⟨t, (ofReal_cdf μ t).symm.trans (congrArg ENNReal.ofReal ht)⟩

theorem OMA.solution : type_of% @OMA.S_mo_409804.main := by
  intro n k hkn ε hε
  have subset_expand (V : Submodule ℝ (Fin n → ℝ)) (A : Set (Fin n → ℝ)) :
      A ⊆ expand V A ε := by
    intro x hx
    exact ⟨x, hx, 0, V.zero_mem, by simpa using hε, by simp⟩
  refine ⟨fun V A ↦ measure_mono (subset_expand V A), ?_⟩
  intro p hp hp'
  obtain ⟨t, ht⟩ := gaussian_halfLine p hp hp'
  let i : Fin n := ⟨k, hkn⟩
  let e : Fin k ↪ Fin n := Fin.castLEEmb hkn.le
  let b := Pi.basisFun ℝ (Fin n)
  let V := Submodule.span ℝ (range (b ∘ e))
  have hdim : Module.finrank ℝ V = k := by
    simpa [V] using finrank_span_eq_card (b.linearIndependent.comp e e.injective)
  have hzero : V ≤ LinearMap.ker (LinearMap.proj i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change b (e j) i = 0
    have hij : i ≠ e j := fun h ↦ j.isLt.not_ge (congrArg Fin.val h).le
    rw [show b (e j) = Pi.single (e j) (1 : ℝ) from Pi.basisFun_apply ℝ (Fin n) (e j),
      Pi.single_eq_of_ne hij]
  let A : Set (Fin n → ℝ) := Function.eval i ⁻¹' Iic t
  have hmeas : MeasurableSet A := (measurable_pi_apply i) measurableSet_Iic
  have hmeasure : gauss n A = ENNReal.ofReal p := by
    have hmap : (gauss n).map (Function.eval i) = gaussianReal 0 1 := by
      simp [gauss, Measure.pi_map_eval]
    rw [← ht, ← hmap, Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
  have hexpand : expand V A ε = A := by
    refine Subset.antisymm ?_ (subset_expand V A)
    rintro x ⟨a, ha, v, hv, -, rfl⟩
    have hvi : v i = 0 := LinearMap.mem_ker.mp (hzero hv)
    change a i ≤ t at ha
    change v i + a i ≤ t
    simpa only [hvi, zero_add] using ha
  exact ⟨V, hdim, A, hmeas, hmeasure, by rw [hexpand, hmeasure]⟩
