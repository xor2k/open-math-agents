import OMAStatements.S_mo_461781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461781.main := by
  intro W T _ _ _
  dsimp only
  let q : T → Quotient (MulAction.orbitRel W T) := Quotient.mk (MulAction.orbitRel W T)
  have hiff : ∀ t₁ t₂ : T, q t₁ = q t₂ ↔ ∃ w : W, w • t₁ = t₂ := fun t₁ t₂ ↦ by
    rw [Quotient.eq]
    constructor
    · rintro ⟨w, hw⟩; exact ⟨w⁻¹, by change w⁻¹ • t₁ = t₂; rw [← hw, inv_smul_smul]⟩
    · rintro ⟨w, hw⟩; exact ⟨w⁻¹, by change w⁻¹ • t₂ = t₁; rw [← hw, inv_smul_smul]⟩
  refine ⟨Quotient.mk_surjective, hiff, fun t ↦ ?_⟩
  have hfib : {s : T | q s = q t} = MulAction.orbit W t := by
    ext s; change q s = q t ↔ s ∈ MulAction.orbit W t
    rw [Quotient.eq]; rfl
  have horb_stab : Nat.card (MulAction.orbit W t) * Nat.card (MulAction.stabilizer W t) = Nat.card W := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer W t)]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer W t) |>.symm
  refine ⟨hfib, horb_stab, fun hbot ↦ ?_, fun hfix ↦ ?_⟩
  · have h1 : Nat.card (MulAction.stabilizer W t) = 1 := by
      rw [hbot]; exact Nat.card_unique
    rw [h1, mul_one] at horb_stab
    exact horb_stab
  · ext s; constructor
    · rintro ⟨w, rfl⟩; exact hfix w
    · rintro rfl; exact ⟨1, one_smul W s⟩
