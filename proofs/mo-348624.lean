import OMAStatements.S_mo_348624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348624.main := by
  intro cube pairing χ h
  have h1 := h 1
  norm_num at h1
  constructor
  · intro hp
    have hc : cube = 6 * (χ 1 - 3) := by omega
    refine ⟨χ 1 - 3, hc, fun m => ?_⟩
    have hm := h m
    have h2 : 2 * cube * m ^ 3 = 12 * ((χ 1 - 3) * m ^ 3) := by
      rw [hc]; ring
    rw [h2, hp] at hm
    linarith
  · rintro ⟨k, hc, hk⟩
    have h3 := hk 1
    norm_num at h3
    omega
