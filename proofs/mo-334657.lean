import OMAStatements.S_mo_334657
import Mathlib

open Polynomial OMA.S_mo_334657

theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hd : derivative P = C 4 * (X ^ 5 - X) ^ 3 * (C 5 * X ^ 4 - 1) := by
    simp only [P, derivative_pow, derivative_sub, derivative_X_pow, derivative_X]
    simp
  have hev : ∀ c : ℂ, (derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c; rw [hd]; simp
  have hP : ∀ c : ℂ, P.eval c = (c ^ 5 - c) ^ 4 := by intro c; simp [P]
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hev, hP]
    constructor
    · rintro ⟨c, h, rfl⟩
      have : (c ^ 5 - c) ^ 3 = 0 ∨ 5 * c ^ 4 - 1 = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · left; rcases mul_eq_zero.mp h with h | h
          · norm_num at h
          · exact h
        · right; exact h
      rcases this with h | h
      · left; rw [pow_eq_zero_iff (by norm_num) |>.mp h]; norm_num
      · right
        have h4 : c ^ 4 = 1 / 5 := by linear_combination h / 5
        have : c ^ 5 - c = -(4/5) * c := by linear_combination c * h4
        rw [this]
        have : ((-(4:ℂ)/5) * c) ^ 4 = (4/5)^4 * c^4 := by ring
        rw [show (-(4:ℂ)/5) = -(4/5) by ring] at this
        rw [this, h4]; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1/5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨c, ?_, ?_⟩
        · rw [hc]; norm_num
        · have : c ^ 5 - c = -(4/5) * c := by
            have : c ^ 5 = c ^ 4 * c := by ring
            rw [this, hc]; ring
          rw [this, mul_pow, hc]; norm_num
  · intro x hx
    rw [hP]
    have : x ^ 5 - x = 1 := by linear_combination hx
    rw [this]; norm_num
