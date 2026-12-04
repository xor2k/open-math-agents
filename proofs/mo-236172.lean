import OMAStatements.S_mo_236172

open OMA.S_mo_236172

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  let k : ℝ := |C 1| + 2
  have hk1 : 1 < k := by
    dsimp only [k]
    linarith [abs_nonneg (C 1)]
  have hk : 0 < k := by linarith only [hk1]
  have hCk : C 1 < k := by
    dsimp only [k]
    linarith [le_abs_self (C 1)]
  let r : ℝ := 1 / k
  have hr : 0 < r := div_pos zero_lt_one hk
  have hr1 : r < 1 := by
    change 1 / k < 1
    rw [div_lt_iff₀ hk, one_mul]
    exact hk1
  let a : ℝ := r ^ 2
  have ha : 0 < a := pow_pos hr 2
  have ha1 : a < 1 := by
    change r ^ 2 < 1
    nlinarith only [hr1, mul_pos hr (sub_pos.mpr hr1)]
  have hrad : 0 < 1 - a ^ 2 := by
    nlinarith only [ha1, mul_pos ha (sub_pos.mpr ha1)]
  let b : ℝ := Real.sqrt (1 - a ^ 2)
  have hb : 0 < b := Real.sqrt_pos.2 hrad
  have hb1 : b ≤ 1 := by
    calc
      b ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith only [sq_nonneg a])
      _ = 1 := Real.sqrt_one
  have hdiag : a ^ 2 + b ^ 2 = 1 := by
    have hbsq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hrad.le
    linarith only [hbsq]
  have hsum : 1 ≤ a + b := by
    by_contra! h
    nlinarith only [h, hdiag, mul_pos ha hb,
      mul_pos (add_pos ha hb) (sub_pos.mpr h)]
  have hlower : 1 ≤ Real.sqrt (2 * (a + b)) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * (a + b)) := Real.sqrt_le_sqrt (by linarith only [hsum])
  have hs : Real.sqrt (a * b) ≤ r := by
    calc
      Real.sqrt (a * b) ≤ Real.sqrt (r ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 ha.le
      _ = r := Real.sqrt_sq hr.le
  have hupper : C 1 * Real.sqrt (a * b) < 1 := by
    calc
      C 1 * Real.sqrt (a * b) < k * Real.sqrt (a * b) :=
        mul_lt_mul_of_pos_right hCk (Real.sqrt_pos.2 (mul_pos ha hb))
      _ ≤ k * r := mul_le_mul_of_nonneg_left hs hk.le
      _ = 1 := by
        change k * (1 / k) = 1
        field_simp [ne_of_gt hk] <;> ring
  have htrace := hC a b ha hb
  rw [hdiag, Real.sqrt_one] at htrace
  exact (not_lt_of_ge (hlower.trans htrace)) hupper
