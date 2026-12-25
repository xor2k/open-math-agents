import OMAStatements.S_mo_266667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266667.main := by
  intro K _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h hy hx
    have hy0 : y = 0 := (mul_eq_zero.mp hy).resolve_left h2
    subst hy0
    refine ⟨?_, rfl⟩
    have h' : x ^ 2 * (x + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    · exfalso
      apply one_ne_zero (α := K)
      linear_combination hx - (3 * x - 1) * h1
  · intro x t
    ring
  · intro s y
    ring
  · intro t
    constructor
    · intro h
      have h' : (t - 1) * (t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h0 | h1
      · left
        linear_combination h0
      · right
        linear_combination h1
    · rintro (rfl | rfl) <;> ring
  · intro h
    apply h2
    linear_combination h
  · intro t h ht
    have h0 : t = 0 := (mul_eq_zero.mp ht).resolve_left h2
    subst h0
    apply one_ne_zero (α := K)
    linear_combination -h
  · intro s y h hs
    have h0 : s = 0 := pow_eq_zero_iff (three_ne_zero) |>.mp hs
    subst h0
    apply one_ne_zero (α := K)
    linear_combination h
