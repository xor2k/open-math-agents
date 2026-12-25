import OMAStatements.S_mo_302649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302649.main := by
  intro V _ _ a b h ha hb
  constructor
  · rintro ⟨d, had, hbd⟩ ⟨c, hc, hall⟩
    have h1 := hall d
    have h2 := mul_pos hc had
    linarith
  · intro hn
    by_contra hne
    apply hn
    refine ⟨b h / a h, div_pos hb ha, fun d => ?_⟩
    by_contra hd
    apply hne
    have hk : b d - b h / a h * a d ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨h + (-(2 * b h) / (b d - b h / a h * a d)) • (d - (a d / a h) • h), ?_, ?_⟩
    · have h0 : a (d - (a d / a h) • h) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha.ne', sub_self]
      rw [map_add, map_smul, h0, smul_zero, add_zero]
      exact ha
    · have h0 : b (d - (a d / a h) • h) = b d - b h / a h * a d := by
        rw [map_sub, map_smul, smul_eq_mul]
        ring
      rw [map_add, map_smul, h0, smul_eq_mul, div_mul_cancel₀ _ hk]
      linarith
