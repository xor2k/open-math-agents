import OMAStatements.S_mo_253322
import Mathlib

open OMA.S_mo_253322 in
theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ h hd hpos
    constructor
    · intro hc
      have h0 : ∀ z, fderiv ℝ h z = 0 := by
        intro z
        ext v
        have := hc z v
        have hz := hpos z
        have h2 := congrArg Complex.re this
        simp only [chernForm, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, mul_zero, Complex.zero_re] at h2
        have h3 : fderiv ℝ h z v = 0 := by
          have := div_eq_zero_iff.mp h2
          rcases this with h4 | h4
          · exact h4
          · exact absurd h4 (by positivity)
        simpa using h3
      obtain ⟨c, hcst⟩ : ∃ c, ∀ z, h z = c :=
        ⟨h 0, fun z => is_const_of_fderiv_eq_zero hd h0 z 0⟩
      exact ⟨c, hcst⟩
    · rintro ⟨c, hc⟩ z v
      have : h = fun _ => c := funext hc
      subst this
      simp [chernForm]
  · refine ⟨fun z => Real.exp z.re, ?_, fun z => Real.exp_pos _, 0, 1, ?_⟩
    · exact Real.contDiff_exp.comp Complex.reCLM.contDiff
    · have hd : HasFDerivAt (fun z : ℂ => Real.exp z.re) (Real.exp (0:ℂ).re • Complex.reCLM) 0 :=
        (Real.hasDerivAt_exp _).comp_hasFDerivAt (0:ℂ) Complex.reCLM.hasFDerivAt
      simp [chernForm, hd.fderiv]
