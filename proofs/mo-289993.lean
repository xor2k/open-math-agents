import OMAStatements.S_mo_289993

open OMA.S_mo_289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x : ℝ := ε / 2
  have hx : 0 < x := by dsimp [x]; linarith
  have hxε : x < ε := by dsimp [x]; linarith
  let a : ℝ := 2 / (3 * x)
  have hpow (z : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z)
  have hpoly (z : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ 2 - a * t ^ 3) (2 * z - 3 * a * z ^ 2) z := by
    have hcube : HasDerivAt (fun t : ℝ => t ^ 3) (3 * z ^ 2) z := by
      simpa using (hasDerivAt_pow 3 z)
    simpa only [← mul_assoc, mul_comm a 3] using (hpow z).fun_sub (hcube.const_mul a)
  have hzero : 2 * x - 3 * a * x ^ 2 = 0 := by
    dsimp [a]
    field_simp [ne_of_gt hx]; ring
  refine ⟨a, x, hx, hxε, ?_, ?_, ?_⟩
  · simpa using hpoly 0
  · simpa only [hzero] using hpoly x
  · have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have hquad : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using hpow 0
    simpa using hlin.fun_sub (hquad.const_mul (3 * a))
