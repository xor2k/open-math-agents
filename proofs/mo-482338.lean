import OMAStatements.S_mo_482338

open Filter OMA.S_mo_482338

private lemma abs_sin_sub_int_mul_pi (y : ℝ) (a : ℤ) :
    |Real.sin (y - (a : ℝ) * Real.pi)| = |Real.sin y| := by
  rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
  simp

private lemma abs_mul_sub_int (x : ℝ) (n : ℕ) (hn : 0 < (n : ℝ)) (a : ℤ) :
    |(n : ℝ) * x - (a : ℝ)| = (n : ℝ) * |x - (a : ℝ) / n| := by
  calc
    _ = |(n : ℝ) * (x - (a : ℝ) / n)| := by
      congr 1
      field_simp
    _ = _ := by rw [abs_mul, abs_of_pos hn]

private lemma abs_term (x : ℝ) (n : ℕ) :
    |term x n| = 1 / ((n : ℝ) ^ 3 * |Real.sin (n * Real.pi * x)|) := by
  rw [term, abs_div, abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)]

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  constructor
  · rintro ⟨c, hc, happrox⟩
    have hsum : Summable (fun n : ℕ => (1 / (2 * c)) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hsum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    let a : ℤ := round ((n : ℝ) * x)
    have hround : |(n : ℝ) * x - (a : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have harg : (n : ℝ) * Real.pi * x - (a : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * x - (a : ℝ)) := by ring
    have hsmall : |(n : ℝ) * Real.pi * x - (a : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      rw [harg, abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hround Real.pi_pos.le]
    have hsin := Real.mul_abs_le_abs_sin hsmall
    rw [abs_sin_sub_int_mul_pi, harg, abs_mul, abs_of_pos Real.pi_pos,
      ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hsin
    have hc' : c ≤ (n : ℝ) * |(n : ℝ) * x - (a : ℝ)| := by
      rw [abs_mul_sub_int x n hn' a, ← mul_assoc, ← pow_two]
      exact happrox n hn a
    have hlower : (2 * c) * (n : ℝ) ^ 2 ≤
        (n : ℝ) ^ 3 * |Real.sin (n * Real.pi * x)| := calc
      _ = (n : ℝ) ^ 2 * (2 * c) := by ring
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * |Real.sin (n * Real.pi * x)|) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg (n : ℝ))
        calc
          2 * c ≤ 2 * ((n : ℝ) * |(n : ℝ) * x - (a : ℝ)|) :=
            mul_le_mul_of_nonneg_left hc' zero_le_two
          _ = (n : ℝ) * (2 * |(n : ℝ) * x - (a : ℝ)|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsin hn'.le
      _ = _ := by ring
    rw [abs_term]
    calc
      _ ≤ 1 / ((2 * c) * (n : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) hlower
      _ = _ := by rw [div_mul_div_comm, one_mul]
  · intro hx hsum
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero 1 zero_lt_one
    obtain ⟨n, ⟨a, _, ha⟩, hn⟩ :=
      ((hx.frequently_exists_num 5).and_eventually (eventually_ge_atTop (max N 4))).exists
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 4).trans hn
    have hn' : 0 < (n : ℝ) := by linarith
    have hsin : Real.sin ((n : ℝ) * Real.pi * x) ≠ 0 := by
      intro hz
      obtain ⟨b, hb⟩ := Real.sin_eq_zero_iff.mp hz
      apply hx.irrational.ne_rational b (n : ℤ)
      push_cast
      apply (eq_div_iff hn'.ne').mpr
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination -hb
    have harg : (n : ℝ) * Real.pi * x - (a : ℝ) * Real.pi =
        Real.pi * ((n : ℝ) * x - (a : ℝ)) := by ring
    have habs : |Real.sin (n * Real.pi * x)| ≤
        Real.pi * ((n : ℝ) * |x - (a : ℝ) / n|) := by
      have h := Real.abs_sin_le_abs (x := (n : ℝ) * Real.pi * x - (a : ℝ) * Real.pi)
      rwa [abs_sin_sub_int_mul_pi, harg, abs_mul, abs_of_pos Real.pi_pos,
        abs_mul_sub_int x n hn' a] at h
    have hden : (n : ℝ) ^ 3 * |Real.sin (n * Real.pi * x)| < 1 := calc
      _ ≤ (n : ℝ) ^ 3 * (Real.pi * ((n : ℝ) * |x - (a : ℝ) / n|)) := by gcongr
      _ = (Real.pi * (n : ℝ) ^ 4) * |x - (a : ℝ) / n| := by ring
      _ < (Real.pi * (n : ℝ) ^ 4) * (1 / (n : ℝ) ^ 5) := by gcongr
      _ = Real.pi / n := by field_simp
      _ < 1 := (div_lt_one hn').mpr (Real.pi_lt_four.trans_le hn4)
    have hlarge : 1 < |term x n| := by
      rw [abs_term]
      exact (lt_div_iff₀ (mul_pos (pow_pos hn' _) (abs_pos.mpr hsin))).mpr (by simpa using hden)
    have hlt : |term x n| < 1 := by
      simpa [Real.dist_eq] using hN n ((le_max_left N 4).trans hn)
    exact (hlarge.trans hlt).false
