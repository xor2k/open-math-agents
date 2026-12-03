import OMAStatements.S_mo_407813

open OMA.S_mo_407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have h : HasDerivAt Real.tanh (1 - (Real.tanh x)^2) x := by
    have ht : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y := by
      funext y
      exact Real.tanh_eq_sinh_div_cosh y
    have hn : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
    have hq : HasDerivAt (fun y : ℝ => Real.sinh y / Real.cosh y)
        ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
      (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hn
    rw [ht]
    rw [show 1 - (Real.sinh x / Real.cosh x)^2 =
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 by
        field_simp]
    exact hq
  refine ⟨h, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub] using!
    (hasDerivAt_const x (1 : ℝ)).sub (h.pow 2)
