import OMAStatements.S_mo_372353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  apply Finset.sum_neg
  · intro j _
    rw [sub_neg, Real.exp_lt_exp]
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  · exact ⟨0, Finset.mem_range.2 hn⟩
