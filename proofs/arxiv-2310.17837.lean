import OMAStatements.S_arxiv_2310_17837

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17837.main := by
  intro F _ _ ψ A B x r hψ hr hr_lt hx hA hB
  have hx_small : ‖x - 1‖ < 1 := hx.trans_lt (by
    simpa using pow_lt_pow_left₀ hr_lt hr.le (by decide : (2 : ℕ) ≠ 0))
  have hx_norm : ‖x‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := x - 1) (y := (1 : F)) (by simpa using hx_small.ne)
    simpa only [sub_add_cancel, norm_one, max_eq_right hx_small.le] using h
  have hx_ne : x ≠ 0 := by
    intro h
    simp [h] at hx_norm
  let S : F := ∑ i, A i.rev * B i
  change ψ (S / x) = ψ S
  have hS : ‖S‖ ≤ (r⁻¹) ^ 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _) ?_
    intro i _
    rw [norm_mul, pow_two]
    exact mul_le_mul (hA i.rev) (hB i) (norm_nonneg _) (inv_nonneg.mpr hr.le)
  have hdiff : S / x - S = (S * (1 - x)) / x := by
    rw [mul_sub, mul_one, sub_div, mul_div_cancel_right₀ _ hx_ne]
  have hball : ‖S / x - S‖ ≤ 1 := by
    rw [hdiff, norm_div, hx_norm, div_one, norm_mul, norm_sub_rev (1 : F) x]
    calc
      ‖S‖ * ‖x - 1‖ ≤ (r⁻¹) ^ 2 * r ^ 2 :=
        mul_le_mul hS hx (norm_nonneg _) (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  calc
    ψ (S / x) = ψ ((S / x - S) + S) := by rw [sub_add_cancel]
    _ = ψ S := by rw [ψ.map_add_eq_mul, hψ _ hball, one_mul]
