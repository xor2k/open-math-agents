import OMAStatements.S_mo_435908
import Mathlib

namespace OMA.S_mo_435908_aux
open Complex

noncomputable def U : ℝ × ℝ → ℂ := fun p => (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * Complex.I * (p.1 : ℂ))

lemma d1 (t : ℝ) : HasDerivAt (fun t : ℝ => (4 / 5 : ℂ) * Complex.exp ((3 / 5 : ℂ) * Complex.I * (t : ℂ)))
    ((4 / 5 : ℂ) * ((3 / 5 : ℂ) * Complex.I) * Complex.exp ((3 / 5 : ℂ) * Complex.I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (3 / 5 : ℂ) * Complex.I * (t : ℂ)) ((3 / 5 : ℂ) * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((3 / 5 : ℂ) * Complex.I)
  have h2 := (h1.cexp).const_mul (4 / 5 : ℂ)
  refine h2.congr_deriv ?_
  ring

lemma d2 (t : ℝ) : HasDerivAt (fun t : ℝ => (4 / 5 : ℂ) * ((3 / 5 : ℂ) * Complex.I) * Complex.exp ((3 / 5 : ℂ) * Complex.I * (t : ℂ)))
    ((4 / 5 : ℂ) * ((3 / 5 : ℂ) * Complex.I) * ((3 / 5 : ℂ) * Complex.I) * Complex.exp ((3 / 5 : ℂ) * Complex.I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (3 / 5 : ℂ) * Complex.I * (t : ℂ)) ((3 / 5 : ℂ) * Complex.I) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((3 / 5 : ℂ) * Complex.I)
  have h2 := (h1.cexp).const_mul ((4 / 5 : ℂ) * ((3 / 5 : ℂ) * Complex.I))
  refine h2.congr_deriv ?_
  ring

lemma sol : OMA.S_mo_435908.IsGLSolution U := by
  refine ⟨?_, ?_⟩
  · have hp : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact contDiff_const.mul ((ContDiff.restrict_scalars ℝ (Complex.contDiff_exp : ContDiff ℂ 2 Complex.exp)).comp (contDiff_const.mul hp))
  · intro x y
    have e1 : deriv (fun t : ℝ => U (t, y)) = fun t : ℝ => (4 / 5 : ℂ) * ((3 / 5 : ℂ) * Complex.I) * Complex.exp ((3 / 5 : ℂ) * Complex.I * (t : ℂ)) := by
      funext t; exact (d1 t).deriv
    have e2 : deriv (fun t : ℝ => U (x, t)) = fun t : ℝ => 0 := by
      funext t; simp [U]
    rw [e1, e2, (d2 x).deriv]
    simp only [deriv_const', add_zero]
    have hU : ‖U (x, y)‖ = 4 / 5 := by
      simp [U, Complex.norm_exp]
    rw [hU]
    simp only [U]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

lemma nonrad : ¬ OMA.S_mo_435908.IsRadial U := by
  rintro ⟨c, d, f, h⟩
  have hA := h 1 (Real.pi / 2) zero_le_one
  have hB := h 1 (-(Real.pi / 2)) zero_le_one
  have hC := h 1 0 zero_le_one
  have hD := h 1 Real.pi zero_le_one
  simp only [U, Real.cos_pi_div_two, Real.cos_neg, Real.cos_zero, Real.cos_pi, mul_zero, add_zero, mul_one, mul_neg] at hA hB hC hD
  push_cast at hA hB hC hD
  set E := Complex.exp ((3 / 5 : ℂ) * Complex.I * (c.1 : ℂ)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hf0 : f 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hA
    have : (4 / 5 : ℂ) * E ≠ 0 := mul_ne_zero (by norm_num) hE0
    exact this hA
  have e1 : Complex.exp ((d : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I) = Complex.exp ((d : ℂ) * (-((Real.pi : ℂ) / 2)) * Complex.I) :=
    mul_left_cancel₀ hf0 (hA.symm.trans hB)
  have hdpi : Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I) = 1 := by
    have : Complex.exp ((d : ℂ) * (Real.pi : ℂ) * Complex.I)
        = Complex.exp ((d : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I) * Complex.exp ((d : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this]
    nth_rewrite 2 [e1]
    rw [← Complex.exp_add]
    have : (d : ℂ) * ((Real.pi : ℂ) / 2) * Complex.I + (d : ℂ) * (-((Real.pi : ℂ) / 2)) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  rw [hdpi, mul_one] at hD
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one] at hC
  have e2 : Complex.exp ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + 1)) = Complex.exp ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + -1)) := by
    have := hC.trans hD.symm
    exact mul_left_cancel₀ (by norm_num) this
  have e3 : Complex.exp ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + 1)) = Complex.exp ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + -1)) * Complex.exp (((6 / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e4 : Complex.exp (((6 / 5 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [e2] at e3
    have h1 := Complex.exp_ne_zero ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + -1))
    have : Complex.exp ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + -1)) * 1 = Complex.exp ((3 / 5 : ℂ) * Complex.I * ((c.1 : ℂ) + -1)) * Complex.exp (((6 / 5 : ℝ) : ℂ) * Complex.I) := by
      rw [mul_one]; exact e3
    exact (mul_left_cancel₀ h1 this).symm
  have e5 := congrArg Complex.re e4
  rw [Complex.exp_ofReal_mul_I_re] at e5
  simp only [Complex.one_re] at e5
  have hpi := Real.pi_gt_three
  have := (Real.cos_eq_one_iff_of_lt_of_lt (x := 6 / 5) (by linarith) (by linarith)).mp e5
  norm_num at this

end OMA.S_mo_435908_aux

theorem OMA.solution : type_of% @OMA.S_mo_435908.main :=
  ⟨OMA.S_mo_435908_aux.U, OMA.S_mo_435908_aux.sol, OMA.S_mo_435908_aux.nonrad⟩
