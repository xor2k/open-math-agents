import OMAStatements.S_mo_480673
import Mathlib

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  have hpt : ∀ x : ℝ, ‖∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2
      = ∑ n ∈ Finset.range (N+1), ∑ m ∈ Finset.range (N+1), Real.cos (2 * π * ((2:ℝ)^n - 2^m) * x) := by
    intro x
    set z := ∑ n ∈ Finset.range (N + 1), Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) with hz
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : z * (starRingEnd ℂ) z = ∑ n ∈ Finset.range (N+1), ∑ m ∈ Finset.range (N+1),
        Complex.exp (((2 * π * ((2:ℝ)^n - 2^m) * x : ℝ) : ℂ) * Complex.I) := by
      rw [hz, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re] at h3
    rw [h3, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.exp_ofReal_mul_I_re]
  simp_rw [hpt]
  have hcos : ∀ n m : ℕ, ∫ x in (0:ℝ)..1, Real.cos (2 * π * ((2:ℝ)^n - 2^m) * x) = if n = m then 1 else 0 := by
    intro n m
    split_ifs with h
    · subst h; simp
    · have hne : (2 * π * ((2:ℝ)^n - 2^m)) ≠ 0 := by
        have : (2:ℝ)^n ≠ 2^m := fun e => h (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e))
        have := sub_ne_zero.2 this
        positivity
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hne]
      simp only [mul_one, mul_zero, integral_cos, Real.sin_zero, sub_zero]
      have hs : Real.sin (2 * π * ((2:ℝ)^n - 2^m)) = 0 := by
        have : (2 * π * ((2:ℝ)^n - 2^m)) = ((2 * (2^n - 2^m) : ℤ) : ℝ) * π := by push_cast; ring
        rw [this]
        exact Real.sin_int_mul_pi _
      rw [hs]; simp
  rw [intervalIntegral.integral_finset_sum]
  · have hh : ∀ n : ℕ, ∫ x in (0:ℝ)..1, ∑ m ∈ Finset.range (N+1), Real.cos (2 * π * ((2:ℝ)^n - 2^m) * x)
        = ∑ m ∈ Finset.range (N+1), ∫ x in (0:ℝ)..1, Real.cos (2 * π * ((2:ℝ)^n - 2^m) * x) := fun n =>
      intervalIntegral.integral_finset_sum (fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _)
    simp_rw [hh, hcos]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    simp
    rw [Finset.filter_true_of_mem (fun x hx => Nat.lt_succ_iff.1 (Finset.mem_range.1 hx))]
    simp
  · intro n _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
