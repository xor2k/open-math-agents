import OMAStatements.S_mo_282717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282717.main := by
  constructor
  · intro F _ n d₁ d₂ P Q hPQ hQP
    have hdiag : Matrix.diagonal d₁ * Matrix.diagonal d₂ =
        Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
      simp only [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    calc (P * Matrix.diagonal d₁ * Q) * (P * Matrix.diagonal d₂ * Q)
        = P * Matrix.diagonal d₁ * (Q * P) * Matrix.diagonal d₂ * Q := by simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal d₂ * Matrix.diagonal d₁) * Q := by rw [hdiag]
      _ = P * Matrix.diagonal d₂ * (Q * P) * Matrix.diagonal d₁ * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (P * Matrix.diagonal d₂ * Q) * (P * Matrix.diagonal d₁ * Q) := by simp only [Matrix.mul_assoc]
  · intro F _ d hns
    dsimp only
    have hmul : ∀ a₁ b₁ a₂ b₂ : F,
        (!![a₁, b₁ * d; b₁, a₁] : Matrix (Fin 2) (Fin 2) F) * !![a₂, b₂ * d; b₂, a₂] =
          !![a₁ * a₂ + d * b₁ * b₂, (a₁ * b₂ + a₂ * b₁) * d; a₁ * b₂ + a₂ * b₁, a₁ * a₂ + d * b₁ * b₂] := by
      intro a₁ b₁ a₂ b₂
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    refine ⟨hmul, fun a₁ b₁ a₂ b₂ ↦ ?_, fun a b ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [hmul, hmul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> ring
    · rw [Matrix.det_fin_two]; simp; ring
    · have hne : a ^ 2 - d * b ^ 2 ≠ 0 := by
        intro h0
        rcases hab with ha | hb
        · have hb0 : b ≠ 0 := fun hb0 ↦ ha (by
            rw [hb0] at h0; simpa using h0)
          apply hns (a / b)
          field_simp [hb0]; linear_combination h0
        · apply hns (a / b)
          field_simp [hb]; linear_combination h0
      refine ⟨hne, ?_⟩
      rw [Matrix.mul_smul, hmul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.one_apply,
          smul_eq_mul, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
          show (1 : Fin 2) ≠ 0 by decide] <;> field_simp [hne] <;> ring
