import OMAStatements.S_mo_184205

open OMA.S_mo_184205

theorem OMA.solution : type_of% @OMA.S_mo_184205.main := by
  intro r hr
  let f : ℝ → ℝ := fun x => r ^ 2 * x ^ 2 - x ^ 4
  refine ⟨f, ?_, ?_⟩
  · dsimp only [f]
    fun_prop
  have hder : deriv f = fun x : ℝ => r ^ 2 * (2 * x) - 4 * x ^ 3 := by
    funext x
    have h₂ := hasDerivAt_pow 2 x
    have h₄ := hasDerivAt_pow 4 x
    norm_num at h₂ h₄
    exact ((h₂.const_mul (r ^ 2)).sub h₄).deriv
  have hcubic : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    have h := hasDerivAt_pow 3 (0 : ℝ)
    norm_num at h
    exact h
  have hlinear : HasDerivAt (fun x : ℝ => 2 * x) 2 0 :=
    hasDerivAt_const_mul (x := (0 : ℝ)) 2
  have hsecond : deriv (deriv f) 0 = r ^ 2 * 2 := by
    have hfun :
        ((fun x : ℝ => r ^ 2 * (2 * x)) - (fun x : ℝ => 4 * x ^ 3)) =
          (fun x : ℝ => r ^ 2 * (2 * x) - 4 * x ^ 3) := by
      funext x
      rfl
    rw [hder, ← hfun]
    have h := ((hlinear.const_mul (r ^ 2)).sub (hcubic.const_mul 4)).deriv
    simpa only [mul_zero, sub_zero] using h
  have hsum : (f r - f 0) + (f (-r) - f 0) = 0 := by
    dsimp only [f]
    ring
  intro C
  rw [hsecond, hsum, mul_zero]
  exact ne_of_gt (mul_pos (pow_pos hr 2) (by norm_num))
