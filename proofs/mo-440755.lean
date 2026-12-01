import OMAStatements.S_mo_440755

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_440755.main := by
  intro r Δ a₂ hΔ ha₂
  let c (p : ℤ × ℤ) : ℝ := (-1 : ℝ) ^ p.1 * r p
  have hfirst (x : ℝ) (hx : x ≠ 0) :
      deriv Δ x = ∑ p ∈ r.support, (c p * (p.2 : ℝ)) * x ^ (p.2 - 1) := by
    have hsum : HasDerivAt (fun t : ℝ => ∑ p ∈ r.support, c p * t ^ p.2)
        (∑ p ∈ r.support, (c p * (p.2 : ℝ)) * x ^ (p.2 - 1)) x := by
      apply HasDerivAt.fun_sum
      intro p _
      simpa only [mul_assoc] using (hasDerivAt_zpow p.2 x (Or.inl hx)).const_mul (c p)
    exact (hsum.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono hΔ)).deriv
  have hsecond : HasDerivAt
      (fun t : ℝ => ∑ p ∈ r.support, (c p * (p.2 : ℝ)) * t ^ (p.2 - 1))
      (∑ p ∈ r.support, c p * (p.2 : ℝ) * ((p.2 : ℝ) - 1)) 1 := by
    apply HasDerivAt.fun_sum
    intro p _
    simpa only [one_zpow, mul_one, Int.cast_sub, Int.cast_one] using
      (hasDerivAt_zpow (p.2 - 1) (1 : ℝ) (Or.inl one_ne_zero)).const_mul (c p * (p.2 : ℝ))
  rw [ha₂]
  exact (hsecond.congr_of_eventuallyEq ((eventually_ne_nhds one_ne_zero).mono hfirst)).deriv
