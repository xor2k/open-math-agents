import OMAStatements.S_mo_239685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hnzd hβ x y z
  apply hnzd
  apply hnzd
  have key : ∀ a b c : R, h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    rw [hβ (β a b) c, mul_sub, ← mul_assoc, hβ a b, ← mul_assoc h c (β a b), hc c, mul_assoc, hβ a b]
  rw [mul_add, mul_add, mul_add, mul_add, key x y z, key y z x, key z x y]
  noncomm_ring
