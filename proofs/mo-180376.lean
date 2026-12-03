import OMAStatements.S_mo_180376
import Mathlib

open OMA.S_mo_180376

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    apply Prod.ext
    · change
        c.2 • (b.2 • a.1 + a.2 • b.1) + (a.2 * b.2) • c.1 =
          (b.2 * c.2) • a.1 + a.2 • (c.2 • b.1 + b.2 • c.1)
      simp only [smul_add, ← mul_smul]
      rw [add_assoc, mul_comm c.2 b.2, mul_comm c.2 a.2]
    · exact mul_assoc a.2 b.2 c.2
  · intro a b
    apply Prod.ext
    · exact add_comm (b.2 • a.1) (a.2 • b.1)
    · exact mul_comm a.2 b.2
  · intro a
    constructor
    · apply Prod.ext <;> simp [op]
    · apply Prod.ext <;> simp [op]
