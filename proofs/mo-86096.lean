import OMAStatements.S_mo_86096
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open OMA.S_mo_86096

/- The character change discussed by Fabian Werner on MathOverflow (question 86096)
is explicit here. Conjugation by `diag(1, N)` sends translation by `N * b`
to translation by `b`, forcing the two character values to agree. -/
theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N hN χ hadd hnontrivial
  rintro ⟨χ', hrestrict, hcompat⟩
  obtain ⟨x, hx⟩ := hnontrivial
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
  have hzero : χ 0 = 1 := by
    apply mul_left_cancel (a := χ 0)
    simpa using (hadd 0 0).symm
  let α : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, (N : ℤ)]
  let γ : Matrix (Fin 2) (Fin 2) ℤ := !![1, (N : ℤ) * b; 0, 1]
  let δ : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, 1]
  have hα : α ∈ Delta N := by
    simpa [Delta, α, Matrix.det_fin_two_of] using (show 0 < (N : ℤ) by omega)
  have hγ : γ ∈ Gamma1 N := by simp [Gamma1, γ, Matrix.det_fin_two_of]
  have hδ : δ ∈ Gamma1 N := by simp [Gamma1, δ, Matrix.det_fin_two_of]
  have hconj : α * γ = δ * α := by
    dsimp only [α, γ, δ]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [mul_comm b (N : ℤ)]
  have heq := (hrestrict δ hδ).symm.trans (hcompat α hα γ hγ δ hδ hconj)
  apply hx
  simpa [γ, δ, ZMod.natCast_self, hzero] using heq
