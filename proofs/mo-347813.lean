import OMAStatements.S_mo_347813

open OMA.S_mo_347813

theorem OMA.solution : type_of% @OMA.S_mo_347813.main := by
  intro c _
  have hl : ∀ x : ℝ, 0 < x → HasDerivAt (fun t => c * Real.log t) (c / x) x := by
    intro x hx
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul c
  refine ⟨fun x hx => ⟨by field_simp, hl x hx⟩, ?_⟩
  intro z hz
  let f := fun t => z t - c * Real.log t
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 x := by
    intro x hx
    have h := (hz x hx).sub (hl x hx)
    rw [sub_self] at h
    exact h
  refine ⟨f 1, ?_⟩
  intro x hx
  have he : f x = f 1 := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [fderivWithin_of_isOpen isOpen_Ioi hy, (hd y hy).hasFDerivAt.fderiv]
      simp) hx (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
  exact sub_eq_iff_eq_add'.mp he
