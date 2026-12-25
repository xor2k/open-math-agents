import OMAStatements.S_mo_433224
import Mathlib

theorem OMA_Helpers.key : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_433224.main := by
  intro G _ sign r hr f
  constructor
  · intro h
    have hrr : f r * f r = 1 := by
      rw [← map_mul]
      exact h _ (by rw [map_mul]; exact OMA_Helpers.key _ _ hr hr)
    refine ⟨hrr, fun x => ?_⟩
    split_ifs with hx
    · exact h x hx
    · have h1 : f x * f r = 1 := by
        rw [← map_mul]
        exact h _ (by rw [map_mul]; exact OMA_Helpers.key _ _ hx hr)
      exact mul_right_cancel (h1.trans hrr.symm)
  · rintro ⟨_, h⟩ x hx
    rw [h x, if_pos hx]
