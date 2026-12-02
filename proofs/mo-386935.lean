import OMAStatements.S_mo_386935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hP hQ
  have e : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ) =
    Matrix.hadamard (P - a • (1 : Matrix n n ℝ)) (Q - b • (1 : Matrix n n ℝ)) +
    (a • Matrix.diagonal (fun i => (Q - b • (1 : Matrix n n ℝ)) i i) + b • Matrix.diagonal (fun i => (P - a • (1 : Matrix n n ℝ)) i i)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.hadamard]; ring
    · simp [Matrix.hadamard, h, Matrix.one_apply_ne h]
  rw [e]
  refine (hP.hadamard hQ).add ?_
  have dP : ∀ (R : Matrix n n ℝ), R.PosSemidef → (Matrix.diagonal (fun i => R i i)).PosSemidef := by
    intro R hR
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact hR.diag_nonneg
  exact ((dP _ hQ).smul ha).add ((dP _ hP).smul hb)
