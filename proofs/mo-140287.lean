import OMAStatements.S_mo_140287
import Mathlib.Analysis.Convex.Deriv

theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hc hd h0 x hx
  rcases hx.lt_or_gt with hx | hx
  · have hs := hc.slope_lt_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hx hd
    rw [slope_def_field, h0, div_lt_iff₀ (sub_pos.mpr hx)] at hs
    simpa using hs
  · have hs := hc.lt_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) hx hd
    rw [slope_def_field, h0, lt_div_iff₀ (sub_pos.mpr hx)] at hs
    simpa using hs
