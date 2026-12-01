import OMAStatements.S_mo_84484

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_84484.main := by
  classical
  intro ε hε
  rintro ⟨A, ⟨P, hP⟩, hApprox⟩
  let square : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hVolume : volume square = 1 := by
    change (volume : Measure ℝ).prod volume (_ ×ˢ _) = 1
    rw [Measure.prod_prod]
    simp [Real.volume_Icc]
  -- The query values agree with the zero input, while the integral is that of a constant.
  let f : ℝ × ℝ → ℝ := fun x => if x ∈ P then 0 else 3 * ε
  have hOutput : A f = A 0 := hP f fun x hx => if_pos hx
  have hNull : volume (P : Set (ℝ × ℝ)) = 0 := P.finite_toSet.countable.measure_zero _
  have hAvoid : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∉ P :=
    ae_iff.mpr (by simpa using hNull)
  have hAE : f =ᵐ[volume.restrict square] (fun _ => 3 * ε) := by
    filter_upwards [ae_restrict_of_ae (s := square) hAvoid] with x hx
    exact if_neg hx
  have hIntegrable : IntegrableOn f square :=
    (integrable_congr hAE).2 (integrableOn_const (by simp [hVolume]))
  have hIntegral : (∫ x in square, f x) = 3 * ε := by
    rw [integral_congr_ae hAE, setIntegral_const]
    simp [Measure.real, hVolume]
  have hError : |3 * ε - A 0| ≤ ε := by
    have h := hApprox f hIntegrable
    change |(∫ x in square, f x) - A f| ≤ ε at h
    rwa [hIntegral, hOutput] at h
  have hZero : |0 - A 0| ≤ ε := by
    simpa only [Pi.zero_apply, integral_zero] using hApprox 0 integrableOn_zero
  linarith [(abs_le.mp hZero).1, (abs_le.mp hError).2]
