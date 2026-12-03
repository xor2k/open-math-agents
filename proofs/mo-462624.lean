import OMAStatements.S_mo_462624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  unfold OMA.S_mo_462624.M OMA.S_mo_462624.Ω
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp
  constructor
  · rintro ⟨-, -, h3, h4⟩
    have h4' := h4
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h4'
    simp at h4'
    have ha : a = 0 := by
      funext i
      have := congr_fun (congr_fun h3 (Sum.inr i)) ()
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this
    exact ⟨ha, (add_neg_eq_zero.mp h4').symm⟩
  · rintro ⟨rfl, h⟩
    have h0 : (Matrix.of fun i (x : Unit) => Sum.elim (0 : Fin n → ℝ) (0 : Fin n → ℝ) i) = 0 := by
      ext i j; cases i <;> rfl
    rw [h0, h]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]
    simp
