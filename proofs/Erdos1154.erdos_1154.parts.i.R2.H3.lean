import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R2
import Mathlib

/-! Hausdorff dimension is monotone under inclusion of the subgroup and subring carriers. -/

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R2.H3 := by
  intro G R hGR
  exact dimH_mono hGR
