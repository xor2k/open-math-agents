import OMAStatements.S_mo_402181

open OMA.S_mo_402181

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  constructor
  · convert (((hw.pow 2).sub_const y).pow 2) using 1 <;> try rfl
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · have h : 0 ≤ (w t) ^ 2 * ((w t) ^ 2 - y) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
