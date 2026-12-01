import OMAStatements.S_mo_455475

open IntermediateField

private theorem linear_cube (u a b : ℂ) (hu : u ^ 3 = 1) (hq : u ^ 2 = -u - 1) :
    (a + b * u) ^ 3 = (a ^ 3 - 3 * a * b ^ 2 + b ^ 3) + 3 * a * b * (a - b) * u := by
  linear_combination b ^ 3 * hu + 3 * a * b ^ 2 * hq

theorem OMA.solution : type_of% @OMA.S_mo_455475.main := by
  refine ⟨53, by norm_num, by decide, ?_⟩
  intro u hu hne
  have h : (u - 1) * (u ^ 2 + u + 1) = 0 := by
    calc
      _ = u ^ 3 - 1 := by ring
      _ = 0 := by rw [hu, sub_self]
  have hq : u ^ 2 = -u - 1 := by
    have hsum := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hsum
  let K := ℚ⟮u⟯
  have hu_mem : u ∈ K := mem_adjoin_simple_self ℚ u
  have linear_mem (a b d : ℤ) : ((a : ℂ) + (b : ℂ) * u) / (d : ℂ) ∈ ℚ⟮u⟯ := by
    exact K.div_mem (K.add_mem (K.intCast_mem a) (K.mul_mem (K.intCast_mem b) hu_mem))
      (K.intCast_mem d)
  refine ⟨(45721232 + 10475535 * u) / 10125882, ?_,
    (-43400767 + 762344 * u) / 10125882, ?_, ?_⟩
  · simpa only [Int.cast_ofNat] using linear_mem 45721232 10475535 10125882
  · simpa only [Int.cast_neg, Int.cast_ofNat] using linear_mem (-43400767) 762344 10125882
  · rw [div_pow, div_pow, ← add_div, div_eq_iff (by norm_num : (10125882 : ℂ) ^ 3 ≠ 0)]
    simp only [linear_cube _ _ _ hu hq]
    push_cast
    ring
