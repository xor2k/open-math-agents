import OMAStatements.S_mo_381694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381694.main := by
  intro X J _ div p₀ p₁ n
  have hcol : ∀ p p' : X, n • (div p - div p₀) = n • (div p' - div p₀) ↔ n • (div p - div p') = 0 :=
    fun p p' ↦ by
      rw [← sub_eq_zero, ← nsmul_sub]
      have : div p - div p₀ - (div p' - div p₀) = div p - div p' := by abel
      rw [this]
  have hshift : ∀ p : X, n • (div p - div p₁) = n • (div p - div p₀) + n • (div p₀ - div p₁) :=
    fun p ↦ by
      rw [← nsmul_add]
      have : div p - div p₀ + (div p₀ - div p₁) = div p - div p₁ := by abel
      rw [this]
  refine ⟨hcol, hshift, ?_, fun H w hw i j ↦ ?_⟩
  · constructor
    · intro hinj p p' h
      dsimp only at h
      rw [hshift p, hshift p', add_right_cancel_iff] at h
      exact hinj h
    · intro hinj p p' h
      exact hinj (show n • (div p - div p₁) = n • (div p' - div p₁) by dsimp only at h; rw [hshift p, hshift p', h])
  · have hi : 2 • (div (w i) - div p₀) = H - 2 • div p₀ := by rw [nsmul_sub, hw i]
    have hj : 2 • (div (w j) - div p₀) = H - 2 • div p₀ := by rw [nsmul_sub, hw j]
    exact ⟨hi, hi.trans hj.symm⟩
