import OMAStatements.S_mo_7106
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  have h : IsLocalHomeomorph Complex.exp := by
    intro w
    have hd := (Complex.hasStrictDerivAt_exp w).hasStrictFDerivAt_equiv (exp_ne_zero w)
    exact ⟨hd.toOpenPartialHomeomorph _, hd.mem_toOpenPartialHomeomorph_source, rfl⟩
  refine ⟨h, ?_, ?_⟩
  · intro w
    obtain ⟨e, hw, he⟩ := h w
    refine ⟨e.target, e.symm, e.open_target, ?_, ?_, ?_, ?_⟩
    · rw [he]
      exact e.map_source hw
    · rw [he]
      exact e.left_inv hw
    · intro z hz
      rw [he]
      exact e.right_inv hz
    · intro z hz
      have hez : Complex.exp (e.symm z) = z := by rw [he, e.right_inv hz]
      have hn : z ≠ 0 := hez ▸ exp_ne_zero (e.symm z)
      have hd : HasDerivAt e.symm z⁻¹ z := by
        apply e.hasDerivAt_symm hz hn
        have d := Complex.hasDerivAt_exp (e.symm z)
        rw [hez, he] at d
        exact d
      exact ⟨hd, by rw [hd.deriv, mul_inv_cancel₀ hn]⟩
  · intro w
    refine ⟨w + 2 * Real.pi * I, ?_, Complex.exp_periodic w⟩
    exact fun he => (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (add_left_cancel (he.trans (add_zero w).symm))
