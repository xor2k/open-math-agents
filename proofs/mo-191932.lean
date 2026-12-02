import OMAStatements.S_mo_191932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  refine ⟨?_, ?_⟩
  · intro a b c d e f
    have h3 : ∀ x y z : ℤ, OMA.S_mo_191932.S 3 x y z = 24 * (x * y * z) := by
      intro x y z; unfold OMA.S_mo_191932.S; ring
    have h7 : ∀ x y z : ℤ, OMA.S_mo_191932.S 7 x y z = -56 * (x * y * z) * OMA.S_mo_191932.Q x y z := by
      intro x y z; unfold OMA.S_mo_191932.S OMA.S_mo_191932.Q; ring
    refine ⟨by unfold OMA.S_mo_191932.S; ring, fun hp hq => ⟨by rw [h3, h3, hp], by rw [h7, h7, hp, hq]⟩⟩
  · intro u hu
    simp only [OMA.S_mo_191932.table, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h | h | h | h | h | h | h <;> subst h <;>
      simp only [OMA.S_mo_191932.S, OMA.S_mo_191932.Q] <;> norm_num
