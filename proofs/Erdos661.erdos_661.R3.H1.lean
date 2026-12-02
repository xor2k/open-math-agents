import OMAReductions.R_Erdos661_erdos_661_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R3.H1 := by
  classical
  intro A B q R C sq h
  apply Finset.card_le_card
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨h1, h2⟩ := h p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), h2, ?_⟩
  exact Nat.eq_sq_add_sq_iff.mp ⟨_, _, rfl⟩
