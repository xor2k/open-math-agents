import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
import Mathlib

/-! Filtering a positive finite set at `x` counts its elements in `[1, x]`. -/

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H2 := by
  -- adapted from `prefix_filter_card` in Erdos1191.erdos_1191.parts.i.R2.lean
  exact OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card
