import OMAStatements.S_oeis_a383229
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a383229

theorem OMA.solution : type_of% @OMA.S_oeis_a383229.main := by
  intro k₁ k₂ hlt _ _ _
  refine ⟨k₂ - k₁, 1, Nat.sub_pos_of_lt hlt, ?_, (Nat.mul_one (k₂ - k₁)).symm⟩
  unfold IsPiConvOrSemiconvNum
  exact Or.inl ⟨0, by norm_num [GenContFract.contsAux]⟩
