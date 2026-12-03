import OMAStatements.S_mo_176050
import Mathlib

namespace OMA.H176050
open OMA.S_mo_176050 Real

lemma hs (x : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (π * x)) (π * Real.cos (π * x)) x := by
  have := ((hasDerivAt_id x).const_mul π).sin
  simpa [mul_comm] using this

lemma hc (x : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (π * x)) (-(π * Real.sin (π * x))) x := by
  have := ((hasDerivAt_id x).const_mul π).cos
  simp only [id, mul_one] at this
  convert this using 1; ring

lemma d1 : deriv (fun x : ℝ => Real.sin (π * x)) = fun x => π * Real.cos (π * x) :=
  funext fun x => (hs x).deriv

lemma d2 : deriv (deriv (fun x : ℝ => Real.sin (π * x))) = fun x => -(π ^ 2) * Real.sin (π * x) := by
  rw [d1]; funext x
  have := (hc x).const_mul π
  rw [this.deriv]; ring

lemma e1 : IsDirichletEigenfunction (fun x : ℝ => Real.sin (π * x)) := by
  refine ⟨?_, by simp, by simp, ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩, -(π ^ 2), ?_⟩
  · fun_prop
  · have : π * (1/2 : ℝ) = π / 2 := by ring
    simp only [this, Real.sin_pi_div_two]; norm_num
  · intro x _; rw [d2]

lemma dw : deriv (deriv (fun x : ℝ => Real.sin (π * x) * Real.sin (π * x))) =
    fun x => 2 * π ^ 2 * (Real.cos (π * x) ^ 2 - Real.sin (π * x) ^ 2) := by
  have h1 : deriv (fun x : ℝ => Real.sin (π * x) * Real.sin (π * x)) =
      fun x => 2 * π * (Real.cos (π * x) * Real.sin (π * x)) := by
    funext x
    have := (hs x).mul (hs x)
    exact this.deriv.trans (by ring)
  rw [h1]; funext x
  have := ((hc x).mul (hs x)).const_mul (2 * π)
  exact this.deriv.trans (by ring)

lemma ne : ¬ IsDirichletEigenfunction (fun x : ℝ => Real.sin (π * x) * Real.sin (π * x)) := by
  rintro ⟨-, -, -, -, μ, hμ⟩
  have a := hμ (1/2) ⟨by norm_num, by norm_num⟩
  have b := hμ (1/4) ⟨by norm_num, by norm_num⟩
  rw [dw] at a b
  have e2 : π * (1/2 : ℝ) = π / 2 := by ring
  have e4 : π * (1/4 : ℝ) = π / 4 := by ring
  simp only [e2, e4, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four,
    Real.cos_pi_div_four] at a b
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h2] at b
  have hp : 0 < π ^ 2 := by positivity
  nlinarith

end OMA.H176050

theorem OMA.solution : type_of% @OMA.S_mo_176050.main :=
  ⟨_, _, OMA.H176050.e1, OMA.H176050.e1, OMA.H176050.ne⟩
