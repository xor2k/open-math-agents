import OMAStatements.S_mo_404621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404621.main := by
  intro N _ A _
  dsimp only
  haveI : Fintype (N ⧸ A) := Fintype.ofFinite (N ⧸ A)
  have hpos : 0 < Nat.card (N ⧸ A) := Nat.card_pos
  have hmem : ∀ P : N, Nat.card (N ⧸ A) • P ∈ A := fun P ↦ by
    have hq : Nat.card (N ⧸ A) • (QuotientAddGroup.mk P : N ⧸ A) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hq
    exact hq
  refine ⟨hpos, hmem, fun P ↦ ?_, fun G _ ι P ↦ ?_⟩
  · have hq : Nat.card (N ⧸ A) • (QuotientAddGroup.mk P : N ⧸ A) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
    exact addOrderOf_dvd_of_nsmul_eq_zero hq
  · exact ⟨Nat.card (N ⧸ A) • P, hmem P, map_nsmul ι _ P⟩
