import OMAStatements.S_mo_509165

open OMA.S_mo_509165

theorem OMA.solution : type_of% @OMA.S_mo_509165.main := by
  intro r hr
  have hr_lo : 17 / 2 < r := by
    by_contra! h
    by_cases h₄ : r ≤ 4
    · have hprod := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h₄)
      nlinarith only [hr, hprod, sq_nonneg (5 * r - 2)]
    · by_cases h₈ : r ≤ 8
      · have hprod := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h₈)
        have hbound :=
          mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r - 4 by linarith)
        nlinarith only [hr, hprod, hbound]
      · have hprod := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)
        have hbound :=
          mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r - 8 by linarith)
        nlinarith only [hr, hprod, hbound]
  have hr_hi : r < 9 := by
    by_contra! h
    have hprod := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)
    nlinarith only [hr, h, hprod]

  let s : ℝ := Real.sqrt (1 + 8 * r)
  have hs_arg : 0 < 1 + 8 * r := by linarith only [hr_lo]
  have hs_pos : 0 < s := Real.sqrt_pos.2 hs_arg
  have hs_sq : s ^ 2 = 1 + 8 * r := Real.sq_sqrt hs_arg.le
  have hs_lt : s < 9 := by
    by_contra! h
    have hprod :=
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + 9 by linarith only [hs_pos])
    nlinarith only [hs_sq, hr_hi, hprod]

  let q : ℝ := 58 / s
  have hqs : q * s = 58 := div_mul_cancel₀ _ (ne_of_gt hs_pos)
  have hq : 6 < q := by
    change 6 < (58 : ℝ) / s
    apply (lt_div_iff₀ hs_pos).2
    linarith only [hs_lt]

  let a : ℝ := 74 - 8 * r + q
  let b : ℝ := 74 - 8 * r - q
  have ha : 0 < a := by
    change 0 < 74 - 8 * r + q
    linarith only [hr_hi, hq]
  have hb : b < 0 := by
    change 74 - 8 * r - q < 0
    linarith only [hr_lo, hq]
  have hc : (16 * r - 73) ^ 2 - q ^ 2 = 4013 := by
    have hmul : ((16 * r - 73) ^ 2 - 4013 - q ^ 2) * s ^ 2 = 0 := calc
      _ = ((16 * r - 73) ^ 2 - 4013) * s ^ 2 - (q * s) ^ 2 := by ring
      _ = 2048 * (r ^ 3 - 9 * r ^ 2 + 4 * r - 1) := by
        rw [hs_sq, hqs]
        ring
      _ = 0 := by rw [hr, mul_zero]
    have hz := (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 (ne_of_gt hs_pos))
    linarith only [hz]

  have ht_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have ht_sq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  change (5 + s - Real.sqrt a) / 8 ≠ (5 + s + Real.sqrt a) / 8 ∧
    ∀ x : ℝ, 2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 = 0 ↔
      (x = (5 + s - Real.sqrt a) / 8 ∨ x = (5 + s + Real.sqrt a) / 8)
  constructor
  · intro h
    linarith only [ht_pos, h]
  · intro x
    let y : ℝ := 8 * x - 5
    have hf : ((y - s) ^ 2 - a) * ((y + s) ^ 2 - b) =
        2048 * (2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1) := calc
      _ = (y ^ 2 + s ^ 2 - (74 - 8 * r)) ^ 2 - (2 * y * s + q) ^ 2 := by
        dsimp only [a, b]
        ring
      _ = (y ^ 2 + (16 * r - 73)) ^ 2 - (2 * y * s + q) ^ 2 := by
        rw [hs_sq]
        ring
      _ = y ^ 4 + (2 * (16 * r - 73) - 4 * s ^ 2) * y ^ 2 -
          4 * y * (q * s) + ((16 * r - 73) ^ 2 - q ^ 2) := by ring
      _ = y ^ 4 - 150 * y ^ 2 - 232 * y + 4013 := by
        rw [hs_sq, hqs, hc]
        ring
      _ = _ := by
        dsimp only [y]
        ring
    have hother : (y + s) ^ 2 - b ≠ 0 := by
      intro h
      linarith only [h, hb, sq_nonneg (y + s)]
    have hiff : 2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 = 0 ↔ (y - s) ^ 2 = a := by
      constructor
      · intro hx
        have hz : ((y - s) ^ 2 - a) * ((y + s) ^ 2 - b) = 0 := by
          rw [hf, hx, mul_zero]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hother)
      · intro hx
        rw [hx, sub_self, zero_mul] at hf
        exact (mul_eq_zero.mp hf.symm).resolve_left (by norm_num)
    rw [hiff]
    constructor
    · intro hx
      have hprod : (y - s - Real.sqrt a) * (y - s + Real.sqrt a) = 0 := calc
        _ = (y - s) ^ 2 - (Real.sqrt a) ^ 2 := by ring
        _ = 0 := by rw [ht_sq, hx, sub_self]
      rcases mul_eq_zero.mp hprod with hp | hm
      · right
        change 8 * x - 5 - s - Real.sqrt a = 0 at hp
        linarith only [hp]
      · left
        change 8 * x - 5 - s + Real.sqrt a = 0 at hm
        linarith only [hm]
    · rintro (hx | hx)
      · have hy : y - s = -Real.sqrt a := by
          change 8 * x - 5 - s = -Real.sqrt a
          linarith only [hx]
        rw [hy, neg_sq, ht_sq]
      · have hy : y - s = Real.sqrt a := by
          change 8 * x - 5 - s = Real.sqrt a
          linarith only [hx]
        rw [hy, ht_sq]
