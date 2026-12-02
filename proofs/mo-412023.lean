import OMAStatements.S_mo_412023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  constructor
  · intro hx
    have h1 : derivedSeries G k ≤ derivedSeries G 1 := derivedSeries_antitone G hk
    rw [derivedSeries_one] at h1
    have h2 : commutator G = ⊥ := by
      rw [commutator, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a _ b _
      exact mul_comm b a
    rw [h2] at h1
    exact (Subgroup.mem_bot).mp (h1 hx)
  · rintro rfl; exact Subgroup.one_mem _
