import OMAStatements.S_mo_443809
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1] with hA
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hA, Matrix.det_diagonal]
    simp [Fin.prod_univ_two]
  obtain ⟨c, hc⟩ := h 2 A hu
  have key : ∀ μ : ℂ, (μ = 1 - c ∨ μ = 1 + c) → μ ∈ spectrum ℂ (1 - c • A) := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    intro hd
    have : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ - (1 - c • A)).det = 0 := by
      rw [hA]
      rcases hμ with rfl | rfl
      · have : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (1 - c) - (1 - c • Matrix.diagonal ![(1:ℂ), -1])) = Matrix.diagonal ![0, -2*c] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Algebra.algebraMap_eq_smul_one] <;> ring
        rw [this, Matrix.det_diagonal]; simp [Fin.prod_univ_two]
      · have : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (1 + c) - (1 - c • Matrix.diagonal ![(1:ℂ), -1])) = Matrix.diagonal ![2*c, 0] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Algebra.algebraMap_eq_smul_one] <;> ring
        rw [this, Matrix.det_diagonal]; simp [Fin.prod_univ_two]
    rw [this] at hd
    exact not_isUnit_zero hd
  have h1 := hc _ (key (1 - c) (Or.inl rfl))
  have h2 := hc _ (key (1 + c) (Or.inr rfl))
  have := norm_add_le (1 - c) (1 + c)
  have e : (1 - c) + (1 + c) = (2:ℂ) := by ring
  rw [e] at this
  simp at this
  linarith
