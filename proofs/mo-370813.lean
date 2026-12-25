import OMAStatements.S_mo_370813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370813.main := by
  intro R _ x a b u i j k hx hu ha h
  have hn : IsNilpotent (a * x ^ i) := (Commute.all a (x ^ i)).isNilpotent_mul_right ha
  have hv : IsUnit (u * x ^ k) := hu.mul (hx.pow k)
  have hs : IsUnit (a * x ^ i + u * x ^ k) :=
    hn.isUnit_add_right_of_commute hv (Commute.all _ _)
  have he : b * x ^ j = -(a * x ^ i + u * x ^ k) := by linear_combination h
  have hb : IsUnit b := by
    have h1 : IsUnit (b * x ^ j) := by
      rw [he]
      exact hs.neg
    exact isUnit_of_mul_isUnit_left h1
  refine ⟨hb, fun h0 r => ?_⟩
  rw [h0, isUnit_zero_iff] at hb
  rw [← mul_one r, ← hb, mul_zero]
