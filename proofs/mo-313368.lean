import OMAStatements.S_mo_313368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _ a b
  refine ⟨?_, ?_, ?_⟩
  · simp [a, MonoidAlgebra.single_eq_zero]
  · have h1 : (1 : MonoidAlgebra ℂ G) = MonoidAlgebra.single 1 1 := rfl
    simp only [a, b]
    rw [h1, add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    rw [mul_one, ← MonoidAlgebra.single_add]
    congr 1; norm_num
  · have := hasSum_geometric_of_norm_lt_one (K := ℂ) (ξ := (-1/2 : ℂ)) (by norm_num)
    have e : (fun n : ℕ => (-1 : ℂ)^n * (1/2 : ℂ)^n) = fun n : ℕ => (-1/2 : ℂ)^n := by
      ext n; rw [← mul_pow]; norm_num
    rw [e]
    have h : (1 - -1/2 : ℂ)⁻¹ = 2/3 := by norm_num
    rw [h] at this
    exact this
