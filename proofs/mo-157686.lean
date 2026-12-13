import OMAStatements.S_mo_157686
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

open MeasureTheory Set

namespace JumpGap

private lemma divergent :
    ¬ IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Ioi 0) volume := by
  intro h
  have hi := h.mono_set (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1)
  apply lt_irrefl (-1 : ℝ)
  apply (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) zero_lt_one).mp
  simp only [Real.rpow_neg_one]
  refine Integrable.mono' (Integrable.const_mul hi (Real.exp 1)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), ← one_div, ← mul_div_assoc,
    ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hx.2.le)) hx.1.le

private lemma moment {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * (r * Real.exp (-r * t))) (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), t ^ n * (r * Real.exp (-r * t))) =
      (n.factorial : ℝ) / r ^ n := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hr
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast] at h
  simp only [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast] at h
  have he : (∫ t in Ioi (0 : ℝ), t ^ n * (r * Real.exp (-r * t))) =
      (n.factorial : ℝ) / r ^ n := by
    simp_rw [neg_mul, mul_left_comm ( _ ^ n) r]
    rw [integral_const_mul, h, pow_succ, div_pow, one_pow]
    field_simp
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  exact (ne_of_gt (show 0 < (n.factorial : ℝ) / r ^ n by positivity)) he.symm

end JumpGap

theorem OMA.solution : type_of% @OMA.S_mo_157686.main := by
  refine ⟨JumpGap.divergent, ?_⟩
  intro r hr
  have h0 := JumpGap.moment hr 0
  have h1 := JumpGap.moment hr 1
  have h2 := JumpGap.moment hr 2
  norm_num [Nat.factorial] at h0 h1 h2
  simp only [neg_mul]
  refine ⟨h0.1, h0.2, h1.1, by simpa only [one_div] using h1.2, ?_⟩
  let f := fun t : ℝ => r * Real.exp (-(r * t))
  have he : (fun t : ℝ => (t - 1 / r) ^ 2 * f t) =
      fun t => t ^ 2 * f t - (2 / r) * (t * f t) + (1 / r ^ 2) * f t := by
    funext t
    ring
  change IntegrableOn (fun t : ℝ => (t - 1 / r) ^ 2 * f t) (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), (t - 1 / r) ^ 2 * f t) = 1 / r ^ 2
  rw [he]
  have hi := Integrable.const_mul h1.1 (2 / r)
  have hj := Integrable.const_mul h0.1 (1 / r ^ 2)
  have hk := Integrable.sub h2.1 hi
  refine ⟨hk.add hj, ?_⟩
  unfold f
  rw [integral_add _ hj, integral_sub h2.1 hi, integral_const_mul, integral_const_mul]
  · rw [h2.2, h1.2, h0.2]
    ring
  · exact hk
