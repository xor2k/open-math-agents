import OMAStatements.S_mo_13562
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory

namespace OMA.ShintaniAux

private theorem geometric (u : ℝ) (hu : 0 < u) :
    ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) =
      Real.exp (-u) / (1 - Real.exp (-u)) := by
  calc
    _ = ∑' n : ℕ, Real.exp (-u) ^ n * Real.exp (-u) := by
      apply tsum_congr
      intro n
      rw [← mul_neg, Real.exp_nat_mul, pow_succ]
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_pos _).le]
      · rw [div_eq_mul_inv, mul_comm]
      · simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hu)

private theorem gammaScale (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) =
      Real.Gamma k * c ^ (-k) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := k - 1)
    zero_lt_one (by linarith : -1 < k - 1) hc
  simpa only [Real.rpow_one, sub_add_cancel, div_one, mul_one, mul_comm] using h

private theorem splitPower (a k : ℝ) (ha : 0 < a) (n : ℕ) :
    (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
      a ^ (-k) * ((n + 1 : ℕ) : ℝ) ^ (-k) :=
  Real.mul_rpow ha.le (by positivity)

private theorem shintani (a k : ℝ) (ha : 0 < a) (hk : 1 < k) :
    ∑' n : ℕ, (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
      (Real.Gamma k)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let f (n : ℕ) (t : ℝ) :=
    Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1)
  have hc (n : ℕ) : 0 < a * ((n + 1 : ℕ) : ℝ) := by positivity
  have hk0 : 0 < k := by linarith
  have hint (n : ℕ) : Integrable (f n) μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k - 1)
      (by linarith : -1 < k - 1) zero_lt_one (hc n)
    simp only [Real.rpow_one] at h
    change IntegrableOn (f n) (Set.Ioi 0)
    convert h using 1
    funext t
    exact mul_comm _ _
  have hterm (n : ℕ) :
      ∫ t, f n t ∂μ = Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) :=
    gammaScale _ _ (hc n) hk0
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hnorm (n : ℕ) : ∫ t, ‖f n t‖ ∂μ = ∫ t, f n t ∂μ := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    have ht0 : 0 < t := ht
    exact Real.norm_of_nonneg (by dsimp [f]; positivity)
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-k)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have hs : Summable (fun n : ℕ => ∫ t, ‖f n t‖ ∂μ) := by
    simp only [hnorm, hterm, splitPower a k ha]
    exact (hshift.mul_left (a ^ (-k))).mul_left (Real.Gamma k)
  have hkernel :
      ∫ t, (∑' n, f n t) ∂μ =
        ∫ t, (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    have ht0 : 0 < t := ht
    have he (n : ℕ) : -(a * ((n + 1 : ℕ) : ℝ)) * t = -(((n + 1 : ℕ) : ℝ) * (a * t)) := by
      ring
    simp only [f, he, tsum_mul_right, geometric (a * t) (mul_pos ha ht0), neg_mul a t]
  have h := integral_tsum_of_summable_integral_norm hint hs
  rw [hkernel] at h
  simp only [hterm, tsum_mul_left] at h
  change _ = (Real.Gamma k)⁻¹ *
    (∫ t, (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) ∂μ)
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hk0).ne', one_mul]

end OMA.ShintaniAux

theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  refine ⟨?_, OMA.ShintaniAux.geometric, OMA.ShintaniAux.gammaScale,
    OMA.ShintaniAux.shintani, ?_⟩
  · intro m A t n
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro m a k ha hk
    simp only [OMA.ShintaniAux.splitPower _ _ (ha _), tsum_mul_left]
    rw [Finset.prod_mul_distrib]
    simp
