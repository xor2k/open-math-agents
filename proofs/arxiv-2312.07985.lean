import OMAStatements.S_arxiv_2312_07985
open OMA.S_arxiv_2312_07985
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_07985.main := by
  intro n m k f x ξ hξ τ hτ
  have hmoment (i : Fin m → Fin n) :
      (∫ t : ℝ, t ^ k • f.coeff (x + t • (τ • ξ)) i) =
        ((τ ^ k)⁻¹ * |τ|⁻¹) • (∫ t : ℝ, t ^ k • f.coeff (x + t • ξ) i) := by
    let g : ℝ → ℂ := fun t => t ^ k • f.coeff (x + t • ξ) i
    calc
      _ = ∫ t : ℝ, (τ ^ k)⁻¹ • g (t * τ) := by
        apply integral_congr_ae
        filter_upwards with t
        dsimp only [g]
        rw [smul_smul t τ, smul_smul, mul_pow]
        rw [show (τ ^ k)⁻¹ * (t ^ k * τ ^ k) = t ^ k by
          have hpow : τ ^ k ≠ 0 := pow_ne_zero _ hτ
          field_simp]
      _ = _ := by
        rw [integral_smul, Measure.integral_comp_mul_right g τ, abs_inv, smul_smul]
  have hprod (i : Fin m → Fin n) :
      (∏ j : Fin m, (τ • ξ) (i j)) = τ ^ m * ∏ j : Fin m, ξ (i j) := by
    change (∏ j : Fin m, τ * ξ (i j)) = _
    rw [Finset.prod_mul_distrib]
    simp
  unfold momentumRay
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hmoment, hprod]
  simp only [smul_smul, zpow_sub₀ hτ, zpow_natCast, div_eq_mul_inv]
  congr 1
  ring
