import OMAStatements.S_mo_396068

open OMA.S_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hterm (i : ℕ) : ‖a i j * X i‖ ≤ |a i j| := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |a i j| * |X i| ≤ |a i j| * 1 :=
        mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _)
      _ = |a i j| := mul_one _
  rw [← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded (hs j).hasSum hterm).trans (hC j)
