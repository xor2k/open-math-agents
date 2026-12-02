import OMAStatements.S_oeis_a320410

open OMA.S_oeis_a320410

private theorem complete_eq (x : ℝ) (n : ℕ) :
    complete x n = (quotientAt x n : ℝ) + (complete x (n + 1))⁻¹ := by
  rw [complete, inv_inv, quotientAt]
  ring

private theorem complete_bounds {x : ℝ} {n : ℕ} {a : ℤ} (h : quotientAt x n = a) :
    (a : ℝ) ≤ complete x n ∧ complete x n < (a : ℝ) + 1 := by
  change ⌊complete x n⌋ = a at h
  rw [← h]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320410.main) := by
  rintro ⟨t, hscale, -, hdefault⟩
  have hdigit (n : ℕ) (hn : n < 4) : quotientAt t n = 1 := by
    apply hdefault
    rintro ⟨k, -, hk⟩
    have hpow : 4 ≤ (2 : ℕ) ^ (k + 2) :=
      pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega : 2 ≤ k + 2)
    have hmod := Nat.mod_le n (2 ^ (k + 3))
    omega
  have hstep (n : ℕ) (hn : n < 4) :
      complete t n = 1 + (complete t (n + 1))⁻¹ := by
    simpa only [hdigit n hn, Int.cast_one] using complete_eq t n

  -- The prefix [1; 1, 1, 1] forces t > 8/5.
  have h3 := complete_bounds (hdigit 3 (by decide))
  norm_num at h3
  have hinv3 := inv_strictAnti₀ (zero_lt_one.trans_le h3.1) h3.2
  have h2 : 3 / 2 < complete t 2 := by
    rw [hstep 2 (by decide)]
    norm_num at hinv3
    linarith
  have hinv2 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3 / 2) h2
  have h1 : complete t 1 < 5 / 3 := by
    rw [hstep 1 (by decide)]
    norm_num at hinv2
    linarith
  have hle1 : (1 : ℝ) ≤ complete t 1 := by
    simpa using (complete_bounds (hdigit 1 (by decide))).1
  have hinv1 := inv_strictAnti₀ (zero_lt_one.trans_le hle1) h1
  have ht : 8 / 5 < t := by
    have h0 := hstep 0 (by decide)
    change t = 1 + (complete t 1)⁻¹ at h0
    norm_num at hinv1
    linarith

  -- The prefix [6; 6] forces 4t ≤ 6 + 1/6.
  have hscaled (n : ℕ) (hn : n < 4) : quotientAt (4 * t) n = 6 := by
    simpa [hdigit n hn] using hscale n
  have hs1 := (complete_bounds (hscaled 1 (by decide))).1
  norm_num at hs1
  have hsinv := inv_anti₀ (by norm_num : (0 : ℝ) < 6) hs1
  have hs0 := complete_eq (4 * t) 0
  rw [hscaled 0 (by decide)] at hs0
  change 4 * t = (6 : ℤ) + (complete (4 * t) 1)⁻¹ at hs0
  norm_num at hs0 hsinv
  linarith only [ht, hs0, hsinv]
