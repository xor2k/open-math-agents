import OMAStatements.S_mo_71384

/-!
Source: https://mathoverflow.net/questions/71384
Credit: @Kay0k1

For C₂ with trivial Weyl action and both orbit groups ℤ, restriction by m permits a Mackey transfer exactly when m divides 2. The transfer is then unique. This is the coefficient-level obstruction, with no realization of non-ordinary theories.
-/

open OMA.S_mo_71384

theorem OMA.solution : type_of% @OMA.S_mo_71384.main := by
  intro m
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨t 1, by simpa using (ht 1).symm⟩
  · rintro ⟨k, hk⟩
    have hm : m ≠ 0 := by intro h; rw [h, zero_mul] at hk; contradiction
    let t : ℤ →+ ℤ := { toFun := fun b => k * b,
                         map_zero' := mul_zero k,
                         map_add' := fun a b => mul_add k a b }
    have ht (b : ℤ) : m * t b = b + b := by
      change m * (k * b) = _
      rw [← mul_assoc, ← hk, two_mul]
    refine ⟨t, ht, ?_⟩
    intro u hu
    apply AddMonoidHom.ext
    intro b
    exact mul_left_cancel₀ hm ((hu b).trans (ht b).symm)
