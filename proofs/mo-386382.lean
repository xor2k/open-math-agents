import OMAStatements.S_mo_386382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386382.main := by
  intro K _ a b x y hb
  constructor
  · rintro ⟨hx, h⟩
    have key : ((y / x) ^ 2 - a) * x = b := by
      field_simp
      linear_combination h
    have hne : (y / x) ^ 2 - a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at key
      exact hb key.symm
    refine ⟨y / x, ⟨sub_ne_zero.mp hne, ?_, ?_⟩, ?_⟩
    · rw [eq_div_iff hne, mul_comm]
      exact key
    · exact (div_mul_cancel₀ y hx).symm
    · rintro t ⟨_, _, ht⟩
      rw [eq_div_iff hx]
      exact ht.symm
  · rintro ⟨t, ⟨ht, hx, hy⟩, _⟩
    have hne : t ^ 2 - a ≠ 0 := sub_ne_zero.mpr ht
    have key : x * (t ^ 2 - a) = b := (eq_div_iff hne).mp hx
    refine ⟨?_, ?_⟩
    · rw [hx]
      exact div_ne_zero hb hne
    · rw [hy, ← key]
      ring
