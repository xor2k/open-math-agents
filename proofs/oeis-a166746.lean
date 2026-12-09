import OMAStatements.S_oeis_a166746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a166746.main := by
  refine ⟨1, one_pos, 0, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 13] with n hn
  have : OMA.S_oeis_a166746.a n = 0 := by
    unfold OMA.S_oeis_a166746.a
    apply List.getD_eq_default
    simp; omega
  simp [this]
