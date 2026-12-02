import OMAStatements.S_mo_199245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    have : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · left; have : y = 2 := by linear_combination h
      subst this; norm_num
    · right; have : y = -1 := by simpa [add_eq_zero_iff_eq_neg] using (pow_eq_zero_iff (two_ne_zero)).mp h
      subst this; norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
