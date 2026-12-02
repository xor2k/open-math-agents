import OMAStatements.S_mo_489410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  constructor
  · intro ψ h
    have h1 := h 1 0
    have h2 := h 0 1
    have d1 : Matrix.diagonal ![(1:ℂ), 0] = Matrix.single (0:Fin 2) (0:Fin 2) (1:ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.single_apply]
    have d2 : Matrix.diagonal ![(0:ℂ), 1] = Matrix.single (1:Fin 2) (1:Fin 2) (1:ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.single_apply]
    rw [d1] at h1
    rw [d2] at h2
    have e2 : (Matrix.single (0:Fin 2) (1:Fin 2) (1:ℂ)) * (Matrix.single (1:Fin 2) (0:Fin 2) (1:ℂ)) = Matrix.single 0 0 1 := by
      simp
    have e3 : (Matrix.single (1:Fin 2) (0:Fin 2) (1:ℂ)) * (Matrix.single (0:Fin 2) (1:Fin 2) (1:ℂ)) = Matrix.single 1 1 1 := by
      simp
    have a1 := congrArg ψ e2
    have a2 := congrArg ψ e3
    simp only [map_mul] at a1 a2
    rw [h1] at a1
    rw [h2, mul_comm] at a2
    rw [a2] at a1
    simp at a1
  · intro π h
    have h1 := h 1
    have e2 : (Matrix.single (0:Fin 2) (1:Fin 2) (1:ℂ)) * (Matrix.single (1:Fin 2) (0:Fin 2) (1:ℂ)) = Matrix.single 0 0 1 := by
      simp
    have e3 : (Matrix.single (1:Fin 2) (0:Fin 2) (1:ℂ)) * (Matrix.single (0:Fin 2) (1:Fin 2) (1:ℂ)) = Matrix.single 1 1 1 := by
      simp
    have e4 : (Matrix.single (1:Fin 2) (1:Fin 2) (1:ℂ)) * (Matrix.single (0:Fin 2) (0:Fin 2) (1:ℂ)) = 0 := by
      simp
    have a1 := congrArg π e2
    have a2 := congrArg π e3
    have a3 := congrArg π e4
    simp only [map_mul, map_zero] at a1 a2 a3
    rw [h1] at a1
    rw [h1, mul_one] at a3
    rw [a3, mul_comm] at a2
    rw [a2] at a1
    simp at a1
