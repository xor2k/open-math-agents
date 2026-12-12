import OMAStatements.S_mo_80625
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

open OMA.S_mo_80625
open scoped ContDiff

namespace Oscillator

private lemma gaussian (x : ℝ) :
    HasDerivAt psi0 (-(x / 2) * psi0 x) x := by
  have h : HasDerivAt (fun y : ℝ => -y ^ 2 / 4) (-(x / 2)) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 4) using 1 <;> first | rfl | ring
  simpa only [psi0, mul_comm] using! h.exp

private lemma ground (x : ℝ) : H psi0 x = (1 / 2) * psi0 x := by
  have d : deriv psi0 = fun y => -(y / 2) * psi0 y :=
    funext fun y => (gaussian y).deriv
  have dd : HasDerivAt (deriv psi0)
      (-(1 / 2) * psi0 x + -(x / 2) * (-(x / 2) * psi0 x)) x := by
    rw [d]
    exact ((hasDerivAt_id' x).div_const 2).neg.mul (gaussian x)
  unfold H
  rw [dd.deriv]
  ring

private lemma commutator (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f) (x : ℝ) :
    H (A f) x - A (H f) x = A f x := by
  have h₁ : ContDiff ℝ 2 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2
  have df := hf.differentiable (by simp)
  have df' := h₁.differentiable (by simp)
  have df'' := h₁.differentiable_deriv_two
  have dA : deriv (A f) = fun y =>
      1 / 2 * f y + y / 2 * deriv f y - deriv (deriv f) y := by
    funext y
    exact ((((hasDerivAt_id' y).div_const 2).mul
      (df y).hasDerivAt).sub (df' y).hasDerivAt).deriv
  have ddA : HasDerivAt (deriv (A f))
      (1 / 2 * deriv f x + (1 / 2 * deriv f x + x / 2 * deriv (deriv f) x) -
        deriv (deriv (deriv f)) x) x := by
    rw [dA]
    exact (((df x).hasDerivAt.const_mul (1 / 2)).add
      (((hasDerivAt_id' x).div_const 2).mul (df' x).hasDerivAt)).sub
        (df'' x).hasDerivAt
  have dH : HasDerivAt (H f)
      (-deriv (deriv (deriv f)) x +
        (x / 2 * f x + x ^ 2 / 4 * deriv f x)) x := by
    have q : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x := by
      convert ((hasDerivAt_id' x).pow 2).div_const 4 using 1 <;> first | rfl | ring
    exact (df'' x).hasDerivAt.neg.add (q.mul (df x).hasDerivAt)
  change (-deriv (deriv (A f)) x + x ^ 2 / 4 * A f x) -
    (x / 2 * H f x - deriv (H f) x) = A f x
  rw [ddA.deriv, dH.deriv]
  unfold H A
  ring

private lemma smooth (n : ℕ) : ContDiff ℝ ∞ (A^[n] psi0) := by
  induction n with
  | zero => exact (((contDiff_id.pow 2).neg).div_const 4).exp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ((contDiff_id.div_const 2).mul ih).sub (contDiff_infty_iff_deriv.mp ih).2

private lemma step (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (he : ∀ y, H f y = c * f y) (x : ℝ) : H (A f) x = (c + 1) * A f x := by
  have h₃ : ContDiff ℝ 3 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have h := commutator f h₃ x
  have d : deriv (H f) x = c * deriv f x := by
    rw [show H f = fun y => c * f y from funext he]
    exact (((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt.const_mul c).deriv
  rw [sub_eq_iff_eq_add.mp h]
  unfold A
  rw [d, he]
  ring

end Oscillator

theorem OMA.solution : type_of% @OMA.S_mo_80625.main := by
  refine ⟨Oscillator.ground, Oscillator.commutator, ?_⟩
  intro n
  induction n with
  | zero => simpa using Oscillator.ground
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_right_comm]
    exact Oscillator.step _ (Oscillator.smooth n) _ ih
