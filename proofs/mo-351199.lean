import OMAStatements.S_mo_351199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351199.main := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ _ _ _ ↦ by omega⟩
  · intro R _ _ a₁ a₂ a₃ a₄ a₆ x y
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have h3 : (3 : R) = 1 := by
      have : (3 : R) = 2 + 1 := by norm_num
      rw [this, h2, zero_add]
    have hneg : ∀ z : R, -z = z := fun z ↦ by
      have : z + z = 0 := by rw [← two_mul, h2, zero_mul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -this)
    constructor
    · simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, h2, h3]
      rw [sub_eq_add_neg, hneg, add_assoc]
    · simp [Polynomial.derivative_add, Polynomial.derivative_pow, h2]
  · intro K _ _ _ a₂ a₄ a₆
    have hsq : ∀ c : K, ∃ s : K, s ^ 2 = c := by
      intro c
      let P : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
      have hdeg : P.degree ≠ 0 := by
        rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) c]; decide
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root P hdeg
      refine ⟨s, ?_⟩
      simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hs
      exact hs
    obtain ⟨x₀, hx₀⟩ := hsq a₄
    obtain ⟨y₀, hy₀⟩ := hsq (x₀ ^ 3 + a₂ * x₀ ^ 2 + a₄ * x₀ + a₆)
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    exact ⟨x₀, y₀, hy₀, by linear_combination hx₀ + h2 * a₄, rfl⟩
