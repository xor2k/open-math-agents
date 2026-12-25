import OMAStatements.S_mo_17016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17016.main := by
  intro K _ A B C D _ _ _ _ _ _ _ _ _ _ _ _ q c hA hB hC hD hq
  constructor
  · exact LinearMap.ker_eq_bot.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hA.trans hB.symm)).mpr hq)
  · have h1 := LinearMap.finrank_range_add_finrank_ker c
    have h2 := Submodule.finrank_le (LinearMap.range c)
    omega
