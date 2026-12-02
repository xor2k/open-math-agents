import OMAStatements.S_arxiv_2104_15128
import Mathlib

open Polynomial OMA.S_arxiv_2104_15128 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128.main := by
  intro A B ι _ _ _ _ _ b T N
  set p := normPolynomial b T N with hp
  have hev : ∀ a : A, eval a p = (Algebra.leftMulMatrix b (T ^ 2 + a • N)).det := by
    intro a
    rw [hp, normPolynomial]
    change (Polynomial.evalRingHom a) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [map_add, map_smul, add_comm]
    ring
  have h0 : p.coeff 0 = Algebra.norm A T ^ 2 := by
    rw [coeff_zero_eq_eval_zero, hev 0, zero_smul, add_zero, ← Algebra.norm_eq_matrix_det b, map_pow]
  have h4 : eval (-4) p = Algebra.norm A (T ^ 2 - 4 * N) := by
    rw [hev (-4), ← Algebra.norm_eq_matrix_det b]
    congr 1
    rw [Algebra.smul_def]
    simp [sub_eq_add_neg, map_ofNat]
  have hx : (X : A[X]) * p.divX = p - C (p.coeff 0) := by
    have := divX_mul_X_add p
    linear_combination this
  have := congrArg (eval (-4)) hx
  simp only [eval_mul, eval_X, eval_sub, eval_C] at this
  rw [h4, h0] at this
  linear_combination this
