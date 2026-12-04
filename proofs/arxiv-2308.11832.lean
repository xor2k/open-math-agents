import OMAStatements.S_arxiv_2308_11832
import Mathlib

open OMA.S_arxiv_2308_11832

lemma ortho_inv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (hab : a * a + b * b = 1) (x y : V) :
    a • (a • x + b • y) + b • (b • x - a • y) = x ∧
    b • (a • x + b • y) - a • (b • x - a • y) = y := by
  constructor
  · calc a • (a • x + b • y) + b • (b • x - a • y)
      _ = ((a * a) • x + (a * b) • y) + ((b * b) • x - (b * a) • y) := by
          rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      _ = ((a * a) • x + (a * b) • y) + ((b * b) • x - (a * b) • y) := by
          rw [mul_comm b a]
      _ = (a * a) • x + (b * b) • x := by abel
      _ = (a * a + b * b) • x := (add_smul (a * a) (b * b) x).symm
      _ = (1 : ℝ) • x := by rw [hab]
      _ = x := one_smul ℝ x
  · calc b • (a • x + b • y) - a • (b • x - a • y)
      _ = ((b * a) • x + (b * b) • y) - ((a * b) • x - (a * a) • y) := by
          rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      _ = ((a * b) • x + (b * b) • y) - ((a * b) • x - (a * a) • y) := by
          rw [mul_comm b a]
      _ = (a * a) • y + (b * b) • y := by abel
      _ = (a * a + b * b) • y := (add_smul (a * a) (b * b) y).symm
      _ = (1 : ℝ) • y := by rw [hab]
      _ = y := one_smul ℝ y

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11832.main := by
  intro V inst1 inst2 Q hQ0 hQ2 Φ₂ Ψ
  have h1 : 0 ≤ 2 - Q := by linarith
  have h2 : 0 ≤ 2 + Q := by linarith
  have h4 : 0 ≤ 4 - Q ^ 2 := by
    calc (0 : ℝ) ≤ (2 - Q) * (2 + Q) := mul_nonneg h1 h2
      _ = 4 - Q ^ 2 := by ring
  have hab : (Q / 2) * (Q / 2) + (Real.sqrt (4 - Q ^ 2) / 2) * (Real.sqrt (4 - Q ^ 2) / 2) = 1 := by
    calc (Q / 2) * (Q / 2) + (Real.sqrt (4 - Q ^ 2) / 2) * (Real.sqrt (4 - Q ^ 2) / 2)
      _ = (Q ^ 2 + Real.sqrt (4 - Q ^ 2) ^ 2) / 4 := by ring
      _ = (Q ^ 2 + (4 - Q ^ 2)) / 4 := by rw [Real.sq_sqrt h4]
      _ = 1 := by ring
  exact ortho_inv (Q / 2) (Real.sqrt (4 - Q ^ 2) / 2) hab Φ₂ Ψ
