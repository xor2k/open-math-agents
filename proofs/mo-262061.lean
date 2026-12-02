import OMAStatements.S_mo_262061
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  have noSquare : ∀ a : ZMod 7, a ^ 2 ≠ 5 := by decide
  intro hp
  have noRoot (x : ℚ_[7]) : x ^ 2 - 3 * x + 1 ≠ 0 := by
    intro hx
    let y : ℚ_[7] := 2 * x - 3
    have hy : y ^ 2 = 5 := by
      dsimp [y]
      linear_combination 4 * hx
    have hsq : ‖y‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hy]
      exact Padic.norm_int_le_one (p := 7) 5
    have hnorm : ‖y‖ ≤ 1 := by
      by_contra! h
      nlinarith only [h, hsq, sq_nonneg (‖y‖ - 1)]
    let z : ℤ_[7] := ⟨y, hnorm⟩
    have hz : z ^ 2 = 5 := PadicInt.ext hy
    have hmod : (PadicInt.toZMod z : ZMod 7) ^ 2 = 5 := by
      simpa only [map_pow, map_ofNat] using congrArg PadicInt.toZMod hz
    exact noSquare _ hmod
  refine ⟨noRoot, ?_⟩
  rintro ⟨x, v, hv, hav⟩
  have h₀ : 2 * v 0 + v 1 = x * v 0 := by
    simpa [Matrix.mulVec, Matrix.vec2_dotProduct, Matrix.vecHead, Matrix.vecTail]
      using congrFun hav (0 : Fin 2)
  have h₁ : v 0 + v 1 = x * v 1 := by
    simpa [Matrix.mulVec, Matrix.vec2_dotProduct, Matrix.vecHead, Matrix.vecTail]
      using congrFun hav (1 : Fin 2)
  have hv₁ : v 1 ≠ 0 := by
    intro hv₁
    have hv₀ : v 0 = 0 := by simpa [hv₁] using h₁
    apply hv
    funext i
    fin_cases i
    · exact hv₀
    · exact hv₁
  have hprod : (x ^ 2 - 3 * x + 1) * v 1 = 0 := by
    linear_combination -h₀ - (x - 2) * h₁
  exact (mul_ne_zero (noRoot x) hv₁) hprod
