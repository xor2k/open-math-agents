import OMAStatements.S_mo_249950
import Mathlib

open OMA.S_mo_249950

theorem OMA.solution : type_of% @OMA.S_mo_249950.main := by
  have hint_inv : ∀ (μ Lam : ℝ), 0 < μ → μ < Lam →
      (∫ t in μ..Lam, t⁻¹) = Real.log (Lam / μ) := fun μ Lam hμ hlt => by
    have hF : ∀ t ∈ Set.uIcc μ Lam, HasDerivAt Real.log t⁻¹ t := fun t ht => by
      rw [Set.uIcc_of_le hlt.le] at ht
      exact Real.hasDerivAt_log (lt_of_lt_of_le hμ ht.1).ne'
    have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc μ Lam) := by
      rw [Set.uIcc_of_le hlt.le]
      intro t ht
      exact (continuousAt_id.inv₀ (lt_of_lt_of_le hμ ht.1).ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable (μ := MeasureTheory.volume)),
      ← Real.log_div (by linarith) hμ.ne']
  refine ⟨hint_inv, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) IR divergence as mu -> 0+
    intro Lam hLam
    have hneg : Filter.Tendsto (fun μ : ℝ => -Real.log μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hadd : Filter.Tendsto (fun μ : ℝ => -Real.log μ + Real.log Lam)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      hneg.atTop_add tendsto_const_nhds
    refine hadd.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds hLam)] with μ hμ
    rw [hint_inv μ Lam hμ.1 hμ.2, Real.log_div hLam.ne' hμ.1.ne']; ring
  · -- (3) UV divergence as Lam -> +infty
    intro μ hμ
    have hadd : Filter.Tendsto (fun Lam : ℝ => Real.log Lam + -Real.log μ)
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop μ] with Lam hLam
    rw [hint_inv μ Lam hμ hLam, Real.log_div (by linarith) hμ.ne']; ring
  · -- (4) Binomial shift expansion of (L + 2 pi i)^k
    intro k L
    rw [add_pow]; exact Finset.sum_congr rfl fun j _ => by ring
  · -- (5) Unipotent 2x2 Jordan block
    dsimp only
    refine ⟨fun h => ?_, ?_⟩
    · have h01 := congr_fun (congr_fun h 0) 1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      exact hne h01
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · -- (6) KLN-type finite IR cancellation model
    intro Lam hLam
    have heq : ∀ μ : ℝ, 0 < μ → μ < Lam →
        (∫ t in μ..Lam, t⁻¹) - (∫ t in μ..Lam, (t⁻¹ - (1 + t)⁻¹)) =
          Real.log (1 + Lam) - Real.log (1 + μ) := fun μ hμ hlt => by
      have hc1 : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc μ Lam) := by
        rw [Set.uIcc_of_le hlt.le]; intro t ht
        exact (continuousAt_id.inv₀ (lt_of_lt_of_le hμ ht.1).ne').continuousWithinAt
      have hc2 : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Set.uIcc μ Lam) := by
        rw [Set.uIcc_of_le hlt.le]; intro t ht
        exact ((continuousAt_const.add continuousAt_id).inv₀ (show 1 + t ≠ 0 by linarith [ht.1])).continuousWithinAt
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := MeasureTheory.volume))
          (hc2.intervalIntegrable (μ := MeasureTheory.volume)), sub_sub_cancel]
      have hF : ∀ t ∈ Set.uIcc μ Lam, HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 + t)⁻¹ t :=
        fun t ht => by
          rw [Set.uIcc_of_le hlt.le] at ht
          have hin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
          simpa using hin.log (by linarith [ht.1] : 1 + t ≠ 0)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc2.intervalIntegrable (μ := MeasureTheory.volume))
    have hlim : Filter.Tendsto (fun μ : ℝ => Real.log (1 + Lam) - Real.log (1 + μ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 + Lam))) := by
      have h1 : Filter.Tendsto (fun μ : ℝ => Real.log (1 + μ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have ht : ContinuousAt (fun μ : ℝ => Real.log (1 + μ)) 0 :=
          (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
        simpa [Real.log_one] using ht.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.const_sub (Real.log (1 + Lam))
    refine hlim.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (isOpen_Iio.mem_nhds hLam)] with μ hμ
    exact (heq μ hμ.1 hμ.2).symm
