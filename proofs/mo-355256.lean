import OMAStatements.S_mo_355256
import Mathlib

open OMA.S_mo_355256

lemma hasDerivAt_linear (k x : ℝ) : HasDerivAt (fun y => k * y) k x := by
  have hf : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h : HasDerivAt (fun y => k * y) (k * 1) x := hf.const_mul k
  rw [mul_one] at h
  exact h

lemma hasDerivAt_u (k x : ℝ) :
    HasDerivAt (fun y => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
  convert (hasDerivAt_linear k x).sin using 1
  ring

lemma hasDerivAt_v (k x : ℝ) :
    HasDerivAt (fun y => Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
  convert (hasDerivAt_linear k x).cos using 1
  ring

lemma deriv_u_eq (k : ℝ) :
    deriv (fun z => Real.sin (k * z)) = fun y => k * Real.cos (k * y) := by
  funext y
  exact (hasDerivAt_u k y).deriv

lemma deriv_v_eq (k : ℝ) :
    deriv (fun z => Real.cos (k * z)) = fun y => -k * Real.sin (k * y) := by
  funext y
  exact (hasDerivAt_v k y).deriv

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hkL : k * L = Real.pi := div_mul_cancel₀ Real.pi (ne_of_gt hL)
  have hkL2 : k * (L / 2) = Real.pi / 2 := by
    calc
      k * (L / 2) = k * L / 2 := by ring
      _ = Real.pi / 2 := by rw [hkL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Real.sin (k * 0) = 0
    rw [mul_zero, Real.sin_zero]
  · change Real.sin (k * L) = 0
    rw [hkL, Real.sin_pi]
  · change Real.sin (k * (L / 2)) = 1
    rw [hkL2, Real.sin_pi_div_two]
  · change deriv (fun y => Real.cos (k * y)) 0 = 0
    rw [(hasDerivAt_v k 0).deriv, mul_zero, Real.sin_zero, mul_zero]
  · change deriv (fun y => Real.cos (k * y)) L = 0
    rw [(hasDerivAt_v k L).deriv, hkL, Real.sin_pi, mul_zero]
  · change Real.cos (k * 0) = 1
    rw [mul_zero, Real.cos_zero]
  · intro x
    change deriv (deriv (fun z => Real.sin (k * z))) x = -(k ^ 2) * Real.sin (k * x)
    rw [deriv_u_eq k]
    refine ((hasDerivAt_v k x).const_mul k).deriv.trans ?_
    ring
  · intro x
    change deriv (deriv (fun z => Real.cos (k * z))) x = -(k ^ 2) * Real.cos (k * x)
    rw [deriv_v_eq k]
    refine ((hasDerivAt_u k x).const_mul (-k)).deriv.trans ?_
    ring
