import OMAStatements.S_mo_356329

open OMA.S_mo_356329

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d hab hbc hcd
  constructor
  · apply sub_nonneg.mp
    calc
      0 ≤ (d - b) * (c - a) :=
        mul_nonneg (sub_nonneg.mpr (hbc.trans hcd)) (sub_nonneg.mpr (hab.trans hbc))
      _ = (a + d) * (b + c) - (a + b) * (c + d) := by ring
  · apply sub_nonneg.mp
    calc
      0 ≤ (b - a) * (d - c) :=
        mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
      _ = (a + d) * (b + c) - (a + c) * (b + d) := by ring
