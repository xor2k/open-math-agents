import OMAStatements.S_mo_69588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    have hx : x = J * Real.arctan x := by linarith
    by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have harctan : Real.arctan x ≤ 0 := by
        rw [← Real.arctan_zero]
        exact Real.arctan_mono hx_neg.le
      have hmul : 0 ≤ J * Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ harctan
      linarith
    · have harctan : 0 ≤ Real.arctan x := by
        rw [← Real.arctan_zero]
        exact Real.arctan_mono hx_pos.le
      have hmul : J * Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ harctan
      linarith
  · intro hx
    subst hx
    simp [Real.arctan_zero]
