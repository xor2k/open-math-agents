import OMAStatements.S_mo_160865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_160865.main := by
  intro R _ _ _ a
  constructor
  · intro h
    have ht : Module.IsTorsionBySet R a (IsLocalRing.maximalIdeal R) := by
      intro x r
      apply Subtype.ext
      change (r : R) * (x : R) = 0
      exact Ideal.mem_bot.mp (h ▸ Ideal.mul_mem_mul r.property x.property)
    exact ⟨ht.module, fun r x => ht.mk_smul r x⟩
  · rintro ⟨module, h⟩
    apply le_antisymm _ bot_le
    apply Ideal.mul_le.mpr
    intro r hr x hx
    have hzero : IsLocalRing.residue R r = 0 := (IsLocalRing.residue_eq_zero_iff r).mpr hr
    have hsmul : r • (⟨x, hx⟩ : a) = 0 := by
      rw [← h r ⟨x, hx⟩, hzero, zero_smul]
    exact Ideal.mem_bot.mpr (congrArg Subtype.val hsmul)
