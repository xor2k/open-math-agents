import OMAStatements.S_mo_381331

open Real

/- Marco Golla observed that cylinders at positive roots of `sin r + r * cos r`
are foliated by circular Reeb orbits.
https://mathoverflow.net/questions/381331/overtwisted-contact-forms-on-open-manifolds -/
theorem OMA.solution : type_of% @OMA.S_mo_381331.main := by
  let f (r : ℝ) := sin r + r * cos r
  have hf : Continuous f := by unfold f; fun_prop
  have hleft : 0 < f (π / 2) := by simp [f]
  have hright : f π < 0 := by simp [f, pi_pos]
  -- The sign change gives an interior zero by the intermediate value theorem, as in
  -- proofs/mo-190979.lean.
  obtain ⟨r, hrange, hroot⟩ : (0 : ℝ) ∈ f '' Set.Icc (π / 2) π :=
    intermediate_value_Icc' (by linarith [pi_pos]) hf.continuousOn ⟨hright.le, hleft.le⟩
  have hr : 0 < r := pi_div_two_pos.trans_le hrange.1
  have hrpi : r < π := lt_of_le_of_ne hrange.2 (by rintro rfl; exact hright.ne hroot)
  change sin r + r * cos r = 0 at hroot
  have hsin : 0 < sin r := sin_pos_of_pos_of_lt_pi hr hrpi
  have hden : 0 < r + sin r * cos r := by
    calc
      0 < r * sin r ^ 2 := mul_pos hr (sq_pos_of_pos hsin)
      _ = r * (1 - cos r ^ 2) := by rw [Real.sin_sq]
      _ = r + sin r * cos r := by linear_combination -cos r * hroot
  let ω := sin r / (r + sin r * cos r)
  have hω : 0 < ω := div_pos hsin hden
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => (r * cos (ω * t), r * sin (ω * t), 0)
  have hradius (t : ℝ) : sqrt ((γ t).1 ^ 2 + (γ t).2.1 ^ 2) = r := by
    change sqrt ((r * cos (ω * t)) ^ 2 + (r * sin (ω * t)) ^ 2) = r
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]
  refine ⟨γ, 2 * π / ω, div_pos (by positivity) hω, ?_, ?_, ?_⟩
  · intro t
    have hR : OMA.S_mo_381331.R (γ t) = (-(γ t).2.1 * ω, (γ t).1 * ω, 0) := by
      simp only [OMA.S_mo_381331.R, hradius t, if_neg hr.ne', hroot, zero_div,
        neg_div, mul_div_assoc, neg_mul, ω]
    rw [hR]
    have harg : HasDerivAt (fun u : ℝ => ω * u) ω t := hasDerivAt_const_mul ω
    simpa only [γ, neg_mul, mul_neg, mul_assoc] using
      (harg.cos.const_mul r).prodMk ((harg.sin.const_mul r).prodMk (hasDerivAt_const t (0 : ℝ)))
  · intro t
    have hangle : ω * (t + 2 * π / ω) = ω * t + 2 * π := by
      rw [mul_add, mul_div_cancel₀ _ hω.ne']
    simp only [γ, hangle, cos_add_two_pi, sin_add_two_pi]
  · refine ⟨π / ω, ?_⟩
    intro heq
    have hx : r * cos (ω * (π / ω)) = r * cos (ω * 0) := congrArg Prod.fst heq
    rw [mul_div_cancel₀ _ hω.ne', mul_zero, cos_pi, cos_zero] at hx
    linarith
