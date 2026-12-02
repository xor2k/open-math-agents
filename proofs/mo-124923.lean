import OMAStatements.S_mo_124923

open OMA.S_mo_124923

/-- At q = 0 only the factor at index zero contributes to the product. -/
theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have geom (z : ℝ) (hz : |z| < 1) : e0 z = (1 - z)⁻¹ :=
    tsum_geometric_of_abs_lt_one hz
  have e0_zero : e0 0 = 1 := by
    simpa using geom 0 (by norm_num)
  have product : HasProd (fun i : ℕ => e0 (x * (0 : ℝ) ^ i)) (e0 (x * (0 : ℝ) ^ 0)) :=
    hasProd_single 0 (fun i hi => by simp [zero_pow hi, e0_zero])
  simpa only [pow_zero, mul_one, geom x hx] using product
