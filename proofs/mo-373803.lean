import OMAStatements.S_mo_373803
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  constructor
  · intro V _ _ _ _ T
    exact Module.End.exists_eigenvalue T
  · let T : Module.End ℝ (Fin 2 → ℝ) :=
      { toFun := fun x => ![-x 1, x 0]
        map_add' := by
          intro x y
          ext i
          fin_cases i <;> simp [add_comm]
        map_smul' := by
          intro c x
          ext i
          fin_cases i <;> simp }
    refine ⟨T, ?_⟩
    intro μ h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have h₀ : -x 1 = μ * x 0 := congrFun hx.apply_eq_smul 0
    have h₁ : x 0 = μ * x 1 := congrFun hx.apply_eq_smul 1
    rw [h₁] at h₀
    have hz : (μ ^ 2 + 1) * x 1 = 0 := by linarith
    have hy := (mul_eq_zero.mp hz).resolve_left (by positivity)
    apply hx.2
    ext i
    fin_cases i <;> simp [h₁, hy]
