import OMAStatements.S_mo_435656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · intro G _ ⟨c, hc⟩
    have hc1 : c = 1 := by
      simpa using (hc 1 1).symm
    subst hc1
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [hc a b]
    exact Subgroup.one_mem ⊥
  · rw [Real.one_rpow]
    exact lt_irrefl 1
