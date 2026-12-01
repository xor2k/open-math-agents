import OMAStatements.S_mo_284469

open OMA.S_mo_284469

/-- The boundary coordinate change of Kristel and Waldorf (arXiv:1905.00222,
Remark 2.4) sends each nonnegative half-integer mode to a monomial. -/
theorem OMA.solution : type_of% @OMA.S_mo_284469.main := by
  intro f _ hf
  obtain ⟨s, a, ha⟩ := hf
  let F (z : ℂ) : ℂ := ∑ n ∈ s, a n * z ^ n
  have hF : Differentiable ℂ F := by
    exact Differentiable.fun_sum fun n _ => (differentiable_id.pow n).const_mul (a n)
  refine ⟨F, hF.continuous.continuousOn, hF.differentiableOn, ?_⟩
  intro t
  have hmode (n : ℕ) : mode n t = halfFrame t * base t ^ n := by
    unfold mode halfFrame base
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  have hframe : halfFrame t ≠ 0 := Complex.exp_ne_zero _
  change (∑ n ∈ s, a n * base t ^ n) = (halfFrame t)⁻¹ * f t
  rw [ha t, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [hmode, mul_left_comm (a n), ← mul_assoc, inv_mul_cancel₀ hframe, one_mul]
