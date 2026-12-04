import OMAStatements.S_mo_243633
open OMA.S_mo_243633

theorem OMA.solution : type_of% @OMA.S_mo_243633.main := by
  constructor
  · intro i j x
    have hc : metric (fun _ => 1) i j = fun _ => metric (fun _ => 1) i j 0 := rfl
    rw [hc]
    simp [LB]
  · intro y hy
    have hm : metric (deriv Real.log) 1 1 = fun u : ℝ => (u⁻¹) ^ 2 := by
      funext u
      norm_num [metric, Real.deriv_log]
    have hpow (u : ℝ) (hu : u ≠ 0) :
        HasDerivAt (fun v : ℝ => (v⁻¹) ^ 2) (-2 / u ^ 3) u := by
      convert (hasDerivAt_inv hu).pow 2 using 1 <;> try rfl
      field_simp
      simp
      rw [mul_right_comm u (2 : ℝ) u⁻¹, mul_inv_cancel₀ hu, one_mul]
    have heq : (fun u : ℝ => (deriv Real.log u)⁻¹ *
        deriv (metric (deriv Real.log) 1 1) u) =ᶠ[nhds y]
        (fun u : ℝ => -2 * (u⁻¹) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hy] with u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      rw [hm, Real.deriv_log, inv_inv, (hpow u hu0).deriv]
      field_simp
    have hd := ((hpow y (ne_of_gt hy)).const_mul (-2)).congr_of_eventuallyEq heq
    have hvalue : LB (deriv Real.log) (metric (deriv Real.log) 1 1) y = 4 / y ^ 2 := by
      unfold LB
      rw [hd.deriv, Real.deriv_log, inv_inv]
      field_simp
      ring
    refine ⟨hvalue, ?_⟩
    rw [hvalue]
    positivity
