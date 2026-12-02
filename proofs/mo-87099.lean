import OMAStatements.S_mo_87099
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have h1 : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * Bᵀ * B * Aᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 : Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly
      = Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    have k := Matrix.charpoly_mul_comm' (A * Bᵀ * B) Aᵀ
    simp only [Fintype.card_fin] at k
    rw [h1, k]
    simp only [Matrix.mul_assoc]
  refine ⟨h1, h2, fun μ hμ => ?_⟩
  have e := congrArg (Polynomial.eval μ) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at e
  simp only [Polynomial.IsRoot.def]
  have a : μ ^ n ≠ 0 := pow_ne_zero _ hμ
  have b : μ ^ d ≠ 0 := pow_ne_zero _ hμ
  constructor
  · intro h; rw [h, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left b
  · intro h; rw [h, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left a
