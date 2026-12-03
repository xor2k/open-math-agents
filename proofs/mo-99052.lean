import OMAStatements.S_mo_99052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, hxyz, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right hxyz
    rw [hz]
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 2)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by norm_num : 0 < 2)
    have hsq : (X + Y - Z) ^ 2 = (2 * x * y) ^ 2 := by
      rw [h, ← hx, ← hy]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · refine ⟨x, -y, -(x + -y), by ring, hx, by rw [neg_sq, hy], ?_⟩
      linear_combination hpos + hx + hy
    · refine ⟨x, y, -(x + y), by ring, hx, hy, ?_⟩
      linear_combination hneg + hx + hy
