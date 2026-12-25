import OMAStatements.S_mo_477489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_477489.main := by
  intro C _ _
  dsimp only
  let sq : C →* C :=
    { toFun := fun c ↦ c ^ 2
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [mul_pow] }
  refine ⟨fun c ↦ Iff.rfl, ?_, ?_, ?_⟩
  · have h1 : Nat.card C = Nat.card sq.range * Nat.card sq.ker := by
      have hl := Subgroup.card_eq_card_quotient_mul_card_subgroup sq.ker
      have hiso := QuotientGroup.quotientKerEquivRange sq
      rw [Nat.card_congr hiso.toEquiv] at hl
      exact hl
    have h2 : Nat.card C = Nat.card (C ⧸ sq.range) * Nat.card sq.range :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup sq.range
    have hpos : 0 < Nat.card sq.range := Nat.card_pos
    rw [mul_comm (Nat.card sq.range)] at h1
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans h2)
  · intro c
    constructor
    · refine ⟨fun d₁ d₂ h ↦ mul_left_cancel h, fun d ↦ ⟨c ^ 2 * d, by group⟩⟩
    · intro d
      rw [QuotientGroup.eq]
      refine ⟨c, ?_⟩
      change c ^ 2 = ((c ^ 2)⁻¹ * d)⁻¹ * d
      rw [mul_inv_rev, inv_inv, mul_comm d⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · intro c₁ c₂
    constructor
    · intro h
      have h1 := h 1
      simp only [mul_one, inv_inj] at h1
      change (c₁ * c₂⁻¹) ^ 2 = 1
      rw [mul_pow, inv_pow, h1, mul_inv_cancel]
    · intro h d
      have hsq : (c₁ * c₂⁻¹) ^ 2 = 1 := h
      rw [mul_pow, inv_pow] at hsq
      have heq : c₁ ^ 2 = c₂ ^ 2 := eq_of_mul_inv_eq_one hsq
      rw [heq]
