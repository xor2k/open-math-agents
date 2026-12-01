import OMAStatements.S_mo_106100

open Filter

-- The real projective orbit suggested by Allen Knutson in MathOverflow question 106100
-- has diagonal complexified tangent in the holomorphic and antiholomorphic coordinates.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106100.main) := by
  intro inclusion
  have hpoint := inclusion (a := ((1 : ℂ), (0 : ℂ))) rfl
  let diagonal := LinearMap.ker (LinearMap.fst ℂ ℂ ℂ - LinearMap.snd ℂ ℂ ℂ)
  have hdiagonal : ((1 : ℂ), (0 : ℂ)) ∈ diagonal := by
    refine (Submodule.span_le.mpr ?_) hpoint
    rintro p ⟨c, v, _, hcurve, hderiv, rfl⟩
    have him : (fun t => (c t).im) =ᶠ[nhds (0 : ℝ)] 0 := by
      filter_upwards [hcurve] with t ht
      rcases ht with ⟨g, _, hct⟩
      rw [hct, ← Complex.ofReal_div, Complex.ofReal_im]
      rfl
    have himDeriv : HasDerivAt (fun t => (c t).im) v.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv
    have hzero : HasDerivAt (0 : ℝ → ℝ) 0 0 := hasDerivAt_zero 0
    have hv : v.im = 0 := himDeriv.unique (hzero.congr_of_eventuallyEq him)
    change v - star v = 0
    exact sub_eq_zero.mpr (Complex.conj_eq_iff_im.mpr hv).symm
  change (1 : ℂ) - 0 = 0 at hdiagonal
  simp at hdiagonal
