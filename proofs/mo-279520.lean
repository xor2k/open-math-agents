import OMAStatements.S_mo_279520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  open OMA.S_mo_279520 Polynomial in
  unfold P₁ P₂ P₃ P₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_ofNat, derivative_add, derivative_X_pow, derivative_C]
    ring_nf
    simp
    ring
  · simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_ofNat, derivative_add, derivative_X_pow, derivative_C]
    ring_nf
    simp
    ring
  · simp only [derivative_sub, derivative_mul, derivative_pow, derivative_X, derivative_ofNat, derivative_add, derivative_X_pow, derivative_C]
    ring_nf
    simp
    ring
  · intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
