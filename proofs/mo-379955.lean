import OMAStatements.S_mo_379955
import Mathlib

open scoped ContDiff

private lemma sin_mul_deriv_zero (n : ℕ) :
    deriv (fun t : ℝ => Real.sin ((n : ℝ) * t)) 0 = (n : ℝ) := by
  have h := (hasDerivAt_const_mul (x := (0 : ℝ)) (n : ℝ)).sin
  simpa only [mul_zero, Real.cos_zero, one_mul] using h.deriv

theorem OMA.solution : type_of% @OMA.S_mo_379955.main := by
  refine ⟨BoundedContinuousFunction ℕ ℝ, inferInstance, inferInstance, inferInstance,
    BoundedContinuousFunction.evalCLM ℝ, fun t n => Real.sin ((n : ℝ) * t), ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · funext n
    simp
  · intro t
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n : ℕ => Real.sin ((n : ℝ) * t)) 1 (fun n => ?_), fun _ => rfl⟩
    simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (x := (n : ℝ) * t)
  · rintro ⟨v, hv⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖
    have hcoord : (n : ℝ) = v n := (sin_mul_deriv_zero n).symm.trans (hv n)
    have hbound := v.norm_coe_le_norm n
    rw [← hcoord, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hbound
    exact (not_lt_of_ge hbound) hn
