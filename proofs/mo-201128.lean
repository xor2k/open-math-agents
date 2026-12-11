import OMAStatements.S_mo_201128

open MeasureTheory MeasureTheory.Measure Set
open OMA.S_mo_201128

theorem OMA.solution : type_of% @OMA.S_mo_201128.main := by
  intro f M L hM hL hf hmax
  let τ := L / f M
  have hτ : 0 < τ := div_pos hL hf
  have hdist : τ * f M = L := div_mul_cancel₀ L hf.ne'
  have heq : (fun t => fullLoad M τ t * f (fullLoad M τ t))
      =ᵐ[volume.restrict (uIoc 0 τ)] (fun _ => M * f M) := by
    rw [uIoc_of_le hτ.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := τ))] with t ht
    simp [fullLoad, ht]
  constructor
  · change Transport f M L τ (fullLoad M τ)
    refine ⟨hτ, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fullLoad]
    · simp [fullLoad]
    · intro t _
      by_cases ht : t ∈ Ioo 0 τ
      · simpa [fullLoad, ht] using (show M ∈ Icc 0 M from ⟨hM.le, le_rfl⟩)
      · simpa [fullLoad, ht] using (show (0 : ℝ) ∈ Icc 0 M from ⟨le_rfl, hM.le⟩)
    · exact (intervalIntegrable_congr_ae heq).2 intervalIntegrable_const
    · rw [intervalIntegral.integral_congr_ae_restrict heq, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      calc
        τ * (M * f M) = M * (τ * f M) := by ring
        _ = M * L := by rw [hdist]
  · intro T w hw
    rcases hw with ⟨hT, _, _, hbounds, hint, htotal⟩
    have hcompare := intervalIntegral.integral_mono_on_of_le_Ioo
      (g := fun _ => M * f M) hT.le hint intervalIntegrable_const
      (fun t ht => hmax (w t) (hbounds t ⟨ht.1.le, ht.2.le⟩))
    rw [htotal, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcompare
    apply (div_le_iff₀ hf).2
    apply le_of_mul_le_mul_left _ hM
    calc
      M * L ≤ T * (M * f M) := hcompare
      _ = M * (T * f M) := by ring
