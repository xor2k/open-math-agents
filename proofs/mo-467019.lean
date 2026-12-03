import OMAStatements.S_mo_467019

open Real

private lemma hasDerivAt_u (x : ℝ) :
    HasDerivAt OMA.S_mo_467019.u (2 * x * Real.exp (x ^ 2)) x := by
  have h := (Real.hasDerivAt_exp (x ^ 2)).comp x (hasDerivAt_pow 2 x)
  change HasDerivAt OMA.S_mo_467019.u (Real.exp (x ^ 2) * (↑(2 : ℕ) * x ^ (2 - 1))) x at h
  convert h using 1
  norm_num
  ring

private lemma deriv_u :
    deriv OMA.S_mo_467019.u = fun x : ℝ => 2 * x * Real.exp (x ^ 2) := by
  ext x
  exact (hasDerivAt_u x).deriv

private lemma hasDerivAt_deriv_u (x : ℝ) :
    HasDerivAt (deriv OMA.S_mo_467019.u) ((2 + 4 * x ^ 2) * Real.exp (x ^ 2)) x := by
  rw [deriv_u]
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2)) (2 * x * Real.exp (x ^ 2)) x :=
    hasDerivAt_u x
  have h12 := h1.mul h2
  change HasDerivAt (fun t : ℝ => 2 * t * Real.exp (t ^ 2))
    (2 * Real.exp (x ^ 2) + 2 * x * (2 * x * Real.exp (x ^ 2))) x at h12
  convert h12 using 1
  ring

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContDiff.exp (contDiff_id.pow 2)
  · fun_prop
  · intro x
    rw [(hasDerivAt_deriv_u x).deriv]
    unfold OMA.S_mo_467019.u
    ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [(hasDerivAt_deriv_u 0).deriv] at h0
    rw [(hasDerivAt_deriv_u 1).deriv] at h1
    unfold OMA.S_mo_467019.u at h0 h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Real.exp_zero, mul_one, one_pow] at h0 h1
    have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    linarith [mul_right_cancel₀ hexp (by linarith : -(2 + 4 * 1) * Real.exp 1 = c * Real.exp 1)]
