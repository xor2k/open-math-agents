import OMAStatements.S_mo_253112
import Mathlib

open OMA.S_mo_253112

theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  rcases le_total 0 (b + c) with h | h
  · have habs : |b + c| = b + c := abs_of_nonneg h
    refine ⟨?_, 1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
    · intro s t hs ht
      rw [habs]
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · have he : energy a b c d 1 1 = a + d + (b + c) := by unfold energy; ring
        linarith
      · have he : energy a b c d 1 (-1) = a + d - (b + c) := by unfold energy; ring
        linarith
      · have he : energy a b c d (-1) 1 = a + d - (b + c) := by unfold energy; ring
        linarith
      · have he : energy a b c d (-1) (-1) = a + d + (b + c) := by unfold energy; ring
        linarith
    · rw [habs]
      unfold energy
      ring
  · have habs : |b + c| = -(b + c) := abs_of_nonpos h
    refine ⟨?_, 1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
    · intro s t hs ht
      rw [habs]
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · have he : energy a b c d 1 1 = a + d + (b + c) := by unfold energy; ring
        linarith
      · have he : energy a b c d 1 (-1) = a + d - (b + c) := by unfold energy; ring
        linarith
      · have he : energy a b c d (-1) 1 = a + d - (b + c) := by unfold energy; ring
        linarith
      · have he : energy a b c d (-1) (-1) = a + d + (b + c) := by unfold energy; ring
        linarith
    · rw [habs]
      unfold energy
      ring
