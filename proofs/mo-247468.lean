import OMAStatements.S_mo_247468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  refine ⟨?_, ?_⟩
  · have hs0 : s ≠ 0 := ne_of_gt hs
    rw [div_mul_cancel₀ _ hs0]
    have : 1 - μ - 1 = -μ := by ring
    rw [this, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    have h1 : 1 - μ ≤ w * s := by
      have := (abs_le.mp hw).1
      linarith
    have h2 : (1 - μ) / s ≤ w := (div_le_iff₀ hs).mpr h1
    have h3 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) (le_of_lt hs)
    rw [abs_of_nonneg h3]
    exact le_trans h2 (le_abs_self w)
