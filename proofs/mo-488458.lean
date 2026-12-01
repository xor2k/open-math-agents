import OMAStatements.S_mo_488458

open scoped ENat

private theorem mul_deriv_term {f : ℝ → ℝ} (c : ℝ) (k : ℕ) (x : ℝ)
    (hd : DifferentiableAt ℝ (iteratedDeriv k f) x) :
    x * deriv (fun t => c * t ^ k * iteratedDeriv k f t) x =
      (k : ℝ) * c * x ^ k * iteratedDeriv k f x +
        c * x ^ (k + 1) * iteratedDeriv (k + 1) f x := by
  rw [deriv_fun_mul (c := fun t => c * t ^ k) (by fun_prop) hd,
    deriv_const_mul_field, deriv_pow_field, iteratedDeriv_succ]
  cases k with
  | zero =>
    simp
    ring
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf n
  have hDiff (k : ℕ) : Differentiable ℝ (iteratedDeriv k f) :=
    hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', funext ih]
    let c (k : ℕ) := (Nat.stirlingSecond n k : ℝ)
    let A (k : ℕ) := (k : ℝ) * c k * x ^ k * iteratedDeriv k f x
    let B (k : ℕ) := c k * x ^ (k + 1) * iteratedDeriv (k + 1) f x
    have hsum : deriv (fun t => ∑ k ∈ Finset.range (n + 1),
          c k * t ^ k * iteratedDeriv k f t) x =
        ∑ k ∈ Finset.range (n + 1), deriv (fun t => c k * t ^ k * iteratedDeriv k f t) x :=
      deriv_fun_sum fun k _ => (show DifferentiableAt ℝ (fun t => c k * t ^ k) x by
        fun_prop).mul (hDiff k x)
    change x * deriv (fun t => ∑ k ∈ Finset.range (n + 1),
      c k * t ^ k * iteratedDeriv k f t) x = _
    rw [hsum, Finset.mul_sum]
    calc
      _ = ∑ k ∈ Finset.range (n + 1), (A k + B k) :=
        Finset.sum_congr rfl fun k _ => mul_deriv_term (c k) k x (hDiff k x)
      _ = _ := by
        -- The zero-index term and the term beyond the Stirling row both vanish.
        have hshift : (∑ k ∈ Finset.range (n + 1), A k) =
            ∑ k ∈ Finset.range (n + 1), A (k + 1) := by
          rw [Finset.sum_range_succ' A n, Finset.sum_range_succ (fun k => A (k + 1)) n]
          simp [A, c, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
        rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib,
          Finset.sum_range_succ' _ (n + 1)]
        simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [A, B, c, Nat.stirlingSecond_succ_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_mul]
        ring
