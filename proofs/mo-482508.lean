import OMAStatements.S_mo_482508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482508.main := by
  intro K _ a b c h hne
  constructor
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · subst hb hc
        have ha : a = 0 := by
          have h2 : a ^ 2 = 0 := by linear_combination h
          exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
        simp [ha] at hne
      · refine ⟨a, c, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using hc
        · linear_combination h
        · ring
        · ring
        · ring
    · refine ⟨b, -a, 0, 1, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hb
      · ring
      · linear_combination h
      · ring
      · ring
  · intro t ht h'
    have hc : c = 0 := by
      have h2 : t * c = 0 := by linear_combination h' - h
      exact (mul_eq_zero.mp h2).resolve_left ht
    refine ⟨?_, hc⟩
    have h2 : a ^ 2 = 0 := by
      rw [hc] at h
      linear_combination h
    exact (pow_eq_zero_iff two_ne_zero).mp h2
