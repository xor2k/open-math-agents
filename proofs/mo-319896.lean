import OMAStatements.S_mo_319896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hd n
  constructor
  · intro i h x
    funext j
    have hj := j.isLt
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : j.val = i
    · simp [h0]
      intros
      split_ifs <;> first | (exfalso; omega) | rfl | exact (hd _ _ _).symm | exact hd _ _ _
    by_cases h1 : j.val = i + 1
    · simp [h0, h1]
      intros
      split_ifs <;> first | (exfalso; omega) | rfl | exact (hd _ _ _).symm | exact hd _ _ _
    by_cases h2 : j.val = i + 2
    · simp [h0, h1, h2]
      intros
      exfalso; omega
    · simp [h0, h1, h2]
  · intro i j hi hj x hij
    funext k
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : k.val = i
    · simp [h0]
      split_ifs <;> first | (exfalso; omega) | rfl
    by_cases h1 : k.val = i + 1
    · simp [h0, h1]
      split_ifs <;> first | (exfalso; omega) | rfl
    by_cases h2 : k.val = j
    · simp [h0, h1, h2]
      split_ifs <;> first | (exfalso; omega) | rfl
    by_cases h3 : k.val = j + 1
    · simp [h0, h1, h2, h3]
      split_ifs <;> first | (exfalso; omega) | rfl
    · simp [h0, h1, h2, h3]
