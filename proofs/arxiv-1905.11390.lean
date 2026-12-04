import OMAStatements.S_arxiv_1905_11390

open OMA.S_arxiv_1905_11390

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390.main := by
  intro q t γ hq ht hγ
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let x : ℝ := (q : ℝ) ^ t
  let y : ℝ := x ^ γ
  have hxq : (q : ℝ) ^ 2 ≤ x := by
    exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q) ht
  have hq_sq : (0 : ℝ) ≤ (q - 2) * q :=
    mul_nonneg (by linarith) (by linarith)
  have hx : 4 ≤ x := by nlinarith
  have hy_cube : x ^ 3 ≤ y := by
    exact pow_le_pow_right₀ (by linarith : 1 ≤ x) hγ
  have hy_bound : 4 * x ^ 2 ≤ y := by
    calc
      4 * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      _ = x ^ 3 := by ring
      _ ≤ y := hy_cube
  let a : ℝ := x - q - 1
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith
  have hxy : 4 * x ≤ y := by
    have hxx : 0 ≤ (x - 1) * x := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hy : 0 < y := by linarith
  have ha_bound : 2 * a ≤ y := by
    dsimp [a]
    linarith
  have hxx_bound : 2 * ((x + 1) * x) ≤ y := by
    calc
      2 * ((x + 1) * x) ≤ 2 * (2 * x * x) := by
        have h := mul_le_mul_of_nonneg_right (show x + 1 ≤ 2 * x by linarith)
          (show 0 ≤ x by linarith)
        linarith
      _ = 4 * x ^ 2 := by ring
      _ ≤ y := hy_bound
  have ha_sq : 4 * a ^ 2 ≤ y ^ 2 := by
    have h := mul_self_le_mul_self (show 0 ≤ 2 * a by linarith) ha_bound
    nlinarith only [h]
  have hprod : 2 * ((x + 1) * x) * y ≤ y ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hxx_bound hy.le
  have hsum : y ^ 2 ≤ (y + a) ^ 2 := by
    simpa [pow_two] using mul_self_le_mul_self hy.le (show y ≤ y + a by linarith)
  have hy_sq : 0 < y ^ 2 := pow_pos hy _
  have hpow : (q : ℝ) ^ (γ * t) = y := by
    rw [Nat.mul_comm γ t, pow_mul]
  rw [hpow, pow_add, hpow]
  change ¬ (a ^ 2 / 4 + (x + 1) * (y * x) / 4 ≥ 2 * (y + x - q - 1) ^ 2 / 9)
  have heq : y + x - q - 1 = y + a := by dsimp [a]; ring
  rw [heq]
  intro h
  nlinarith only [ha_sq, hprod, hsum, hy_sq, h]
