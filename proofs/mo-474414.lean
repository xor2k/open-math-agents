import OMAStatements.S_mo_474414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474414.main := by
  intro A B C _ _ _ d e hde hB hC
  constructor
  · rintro ⟨z, _, hz, a, ha⟩
    refine ⟨a, ⟨z, ha⟩, fun t ht => hz ⟨t, ?_⟩⟩
    apply hB
    show (3 : ℕ) • d t = (3 : ℕ) • z
    rw [map_sub, map_nsmul, sub_eq_zero] at ht
    rw [← ht, ha]
  · rintro ⟨a, ⟨b, hb⟩, h⟩
    refine ⟨b, ?_, ?_, a, hb⟩
    · apply hC
      show (3 : ℕ) • e b = (3 : ℕ) • (0 : C)
      rw [← map_nsmul, ← hb, hde, smul_zero]
    · rintro ⟨t, ht⟩
      apply h t
      rw [map_sub, map_nsmul, ht, hb, sub_self]
