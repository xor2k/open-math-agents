import OMAStatements.S_mo_84980
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84980.main := by
  intro K L P A _ _ _ _ j s q ρ hq
  refine ⟨⟨fun ⟨r, hr⟩ => ⟨r.comp s, hr⟩, fun ⟨τ, hτ⟩ => ⟨τ.comp q, fun k => ?_⟩⟩, ?_⟩
  · rw [MonoidHom.comp_apply, hq, hτ]
  · intro τ hτ
    refine ⟨τ.comp q, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rw [MonoidHom.comp_apply, hp, map_one]
    · intro l
      rw [MonoidHom.comp_apply, hq]
    · intro k
      rw [MonoidHom.comp_apply, hq, hτ]
    · rintro r ⟨h1, h2, _⟩
      ext p
      have h := h1 (p * (s (q p))⁻¹) (by rw [map_mul, map_inv, hq, mul_inv_cancel])
      rw [map_mul, map_inv, h2, mul_inv_eq_one] at h
      exact h
