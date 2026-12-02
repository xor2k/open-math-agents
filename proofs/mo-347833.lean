import OMAStatements.S_mo_347833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347833.main := by
  intro ε h0 h1 φ₁ φ₂ K hs h1z h2z hL
  have a : φ₁ (-ε) = 1 := by
    have := hs (-ε) ⟨by linarith, by linarith⟩
    have h2 := h2z (-ε) ⟨by linarith, by linarith⟩ le_rfl
    linarith
  have b : φ₁ ε = 0 := h1z ε ⟨by linarith, by linarith⟩ le_rfl
  have := hL.dist_le_mul (-ε) ⟨by linarith, by linarith⟩ ε ⟨by linarith, by linarith⟩
  rw [a, b, Real.dist_eq, Real.dist_eq] at this
  rw [abs_of_nonneg (by norm_num), abs_of_nonpos (by linarith)] at this
  rw [div_le_iff₀ (by linarith)]
  linarith
