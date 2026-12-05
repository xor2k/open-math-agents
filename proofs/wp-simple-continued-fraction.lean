import OMAStatements.S_wp_simple_continued_fraction

open OMA.S_wp_simple_continued_fraction

lemma wp_cf_pair (n : ℕ) :
    0 < (pair n).1 ∧ 0 < (pair n).2 ∧
      convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
      (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [pair, convergent]
  | succ n ih =>
      rcases ih with ⟨hp, hq, hc, he⟩
      have hpR : 0 < ((pair n).1 : ℝ) := by exact_mod_cast hp
      have hqR : 0 < ((pair n).2 : ℝ) := by exact_mod_cast hq
      have hsum : 0 < ((pair n).1 : ℝ) + ((pair n).2 : ℝ) := add_pos hpR hqR
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [pair]
        positivity
      · simp only [pair]
        exact add_pos hp hq
      · simp only [convergent, pair, hc, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        field_simp [ne_of_gt hqR, ne_of_gt hsum]
        ring
      · simp only [pair]
        rw [pow_succ (-1 : ℤ) (n + 1), ← he]
        ring

theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  dsimp only
  obtain ⟨hp, hq, hc, he⟩ := wp_cf_pair n
  refine ⟨hp, hq, hc, he, ?_⟩
  let p : ℝ := (pair n).1
  let q : ℝ := (pair n).2
  have hpR : 0 < p := by
    dsimp only [p]
    exact_mod_cast hp
  have hqR : 0 < q := by
    dsimp only [q]
    exact_mod_cast hq
  have heR : p ^ 2 - 2 * q ^ 2 = (-1 : ℝ) ^ (n + 1) := by
    dsimp only [p, q]
    exact_mod_cast he
  rw [hc]
  change |p / q - Real.sqrt 2| < 1 / q ^ 2
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hx : 0 < p / q := div_pos hpR hqR
  have hfactor :
      (p / q - Real.sqrt 2) * (p / q + Real.sqrt 2) =
        (p ^ 2 - 2 * q ^ 2) / q ^ 2 := by
    calc
      _ = (p / q) ^ 2 - (Real.sqrt 2) ^ 2 := by ring
      _ = _ := by
        rw [hs]
        field_simp [ne_of_gt hqR] <;> ring
  have habs : |p / q - Real.sqrt 2| * (p / q + Real.sqrt 2) = 1 / q ^ 2 := by
    rw [← abs_of_pos (add_pos hx (lt_trans zero_lt_one hs1)), ← abs_mul, hfactor,
      heR, abs_div, abs_of_pos (pow_pos hqR 2), abs_pow]
    norm_num
  by_contra! h
  have ha : 0 < |p / q - Real.sqrt 2| :=
    lt_of_lt_of_le (by positivity : 0 < 1 / q ^ 2) h
  have hm := mul_pos ha (show 0 < p / q + Real.sqrt 2 - 1 by linarith)
  nlinarith
