import OMAStatements.S_mo_330474

open OMA.S_mo_330474

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hab
  have square_pos (x : ℤ) (hx : x ≠ 0) : 0 < x ^ 2 := by
    by_cases h : x < 0
    · simpa only [pow_two] using mul_pos_of_neg_of_neg h h
    · have hpos : 0 < x := by omega
      simpa only [pow_two] using mul_pos hpos hpos
  have norm_pos (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
    rcases h with hx | hy
    · exact add_pos_of_pos_of_nonneg (square_pos x hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (square_pos y hy)
  have hab_pos := norm_pos a b hab
  have scale (m n : ℤ) :
      (a * m - b * n) ^ 2 + (b * m + a * n) ^ 2 =
        (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) := by
    ring
  refine ⟨scale, ?_, ?_⟩
  · intro m n hmn
    have hpos := norm_pos m n hmn
    have hone : 1 ≤ m ^ 2 + n ^ 2 := by omega
    rw [scale m n]
    calc
      a ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) * 1 := (mul_one _).symm
      _ ≤ (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) :=
        mul_le_mul_of_nonneg_left hone (le_of_lt hab_pos)
  · intro m n hm hn
    have hprod : (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) = 0 := by
      rw [← scale m n, hm, hn] <;> norm_num
    by_cases hmn : m = 0 ∧ n = 0
    · exact hmn
    · have hnonzero : m ≠ 0 ∨ n ≠ 0 := by
        by_cases h : m = 0
        · exact Or.inr (fun hnzero => hmn ⟨h, hnzero⟩)
        · exact Or.inl h
      exact False.elim (ne_of_gt (mul_pos hab_pos (norm_pos m n hnonzero)) hprod)
