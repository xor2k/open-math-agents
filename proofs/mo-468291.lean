import OMAStatements.S_mo_468291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468291.main := by
  intro G _ point hl hr hi
  have h1 : ∀ a b, point a b = a * b := by
    intro a b
    have h := hi a 1 1 b
    rwa [mul_one, one_mul, hl, hr] at h
  have h2 : ∀ a b, point a b = b * a := by
    intro a b
    have h := hi 1 a b 1
    rwa [mul_one, one_mul, hl, hr] at h
  intro a b
  have hc : a * b = b * a := (h1 a b).symm.trans (h2 a b)
  refine ⟨h1 a b, hc, ?_⟩
  rw [h1, h1, hc, mul_inv_cancel_right]
