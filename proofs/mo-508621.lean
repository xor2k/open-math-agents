import OMAStatements.S_mo_508621
import Mathlib

namespace OMA.S_mo_508621_aux
theorem aux (p : ℕ) (hp : p < 500) : ((∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔ (∃ x < 23, ∃ y < 8, p = x ^ 2 + 65 * y ^ 2)) := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h⟩ <;> nlinarith
  · rintro ⟨x, -, y, -, h⟩; exact ⟨x, y, h⟩
end OMA.S_mo_508621_aux

theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hlt h2 h5 h13
  rw [OMA.S_mo_508621_aux.aux p hlt]
  simp only [IsSquare]
  interval_cases p <;> first | exact absurd rfl h2 | exact absurd rfl h5 | exact absurd rfl h13 | (exfalso; revert hp; norm_num; done) | decide +kernel
