import OMAStatements.S_mo_386903
import Mathlib

open Polynomial

namespace OMA.helper386903

lemma expPart (p : ℝ[X]) :
    (∃ x : ℝ, OMA.S_mo_386903.MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => p.eval (Real.exp t)) (p.derivative.eval (Real.exp t) * Real.exp t) t := by
    intro t
    exact (p.hasDerivAt (Real.exp t)).comp t (Real.hasDerivAt_exp t)
  constructor
  · rintro ⟨x, h1, h2⟩
    rw [(hd x).deriv] at h2
    refine ⟨Real.exp x, Real.exp_pos x, h1, ?_⟩
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h (Real.exp_pos x).ne'
  · rintro ⟨y, hy, h1, h2⟩
    refine ⟨Real.log y, ?_, ?_⟩
    · simpa [Real.exp_log hy] using h1
    · rw [(hd _).deriv]; simp [Real.exp_log hy, h2]

lemma logPart (p : ℝ[X]) :
    (∃ x : ℝ, 0 < x ∧ OMA.S_mo_386903.MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0 := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => p.eval (Real.log t)) (p.derivative.eval (Real.log t) * t⁻¹) t := by
    intro t ht
    exact (p.hasDerivAt (Real.log t)).comp t (Real.hasDerivAt_log ht.ne')
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    rw [(hd x hx).deriv] at h2
    refine ⟨Real.log x, h1, ?_⟩
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h (inv_pos.mpr hx).ne'
  · rintro ⟨y, h1, h2⟩
    have hx := Real.exp_pos y
    refine ⟨Real.exp y, hx, ?_, ?_⟩
    · simpa using h1
    · show deriv _ _ = 0
      rw [(hd _ hx).deriv]; simp [h2]

lemma quad (a b c : ℝ) (ha : a ≠ 0) :
    (∃ y : ℝ, 0 < y ∧ a * y ^ 2 + b * y + c = 0 ∧ 2 * a * y + b = 0) ↔
      discrim a b c = 0 ∧ 0 < -b / (2 * a) := by
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    have hy' : y = -b / (2 * a) := by field_simp; linarith
    refine ⟨?_, hy' ▸ hy⟩
    unfold discrim
    have : b = -(2 * a * y) := by linarith
    subst this
    have hc : c = a * y ^ 2 := by linarith
    rw [hc]; ring
  · rintro ⟨hd, hp⟩
    refine ⟨-b / (2 * a), hp, ?_, by field_simp; ring⟩
    unfold discrim at hd
    field_simp
    nlinarith [hd]

lemma quad' (a b c : ℝ) (ha : a ≠ 0) :
    (∃ y : ℝ, a * y ^ 2 + b * y + c = 0 ∧ 2 * a * y + b = 0) ↔ discrim a b c = 0 := by
  constructor
  · rintro ⟨y, h1, h2⟩
    unfold discrim
    have : b = -(2 * a * y) := by linarith
    subst this
    have hc : c = a * y ^ 2 := by linarith
    rw [hc]; ring
  · intro hd
    refine ⟨-b / (2 * a), ?_, by field_simp; ring⟩
    unfold discrim at hd
    field_simp
    nlinarith [hd]

lemma dq (a b c y : ℝ) :
    eval y (derivative (C a * X ^ 2 + C b * X + C c)) = 2 * a * y + b := by
  simp; ring

end OMA.helper386903

open OMA.helper386903 in
theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  refine ⟨fun p => ⟨expPart p, logPart p⟩, fun a b c ha => ⟨?_, ?_⟩⟩
  · have := expPart (C a * X ^ 2 + C b * X + C c)
    have e : (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) =
        fun t => (C a * X ^ 2 + C b * X + C c).eval (Real.exp t) := by
      funext t; simp
    rw [e, this, ← quad a b c ha]
    simp only [dq, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  · have := logPart (C a * X ^ 2 + C b * X + C c)
    have e : (fun t => a * Real.log t ^ 2 + b * Real.log t + c) =
        fun t => (C a * X ^ 2 + C b * X + C c).eval (Real.log t) := by
      funext t; simp
    rw [e, this, ← quad' a b c ha]
    simp only [dq, eval_add, eval_mul, eval_C, eval_pow, eval_X]
