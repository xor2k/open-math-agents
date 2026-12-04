import OMAStatements.S_oeis_a185392
open OMA.S_oeis_a185392

lemma OMA.a185392_sin_ne_zero (n : ℕ) (hn : 0 < n) :
    Real.sin (n : ℝ) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hk0 : k ≠ 0 := by
    intro h
    subst k
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact hnR (by simpa using hk.symm)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  apply irrational_pi
  refine ⟨(n : ℚ) / (k : ℚ), ?_⟩
  push_cast
  apply (div_eq_iff hkR).2
  simpa [mul_comm] using hk.symm

lemma OMA.a185392_sin_double_ne_zero (n : ℕ) (hn : 0 < n) :
    Real.sin (2 * (n : ℝ)) ≠ 0 := by
  exact_mod_cast OMA.a185392_sin_ne_zero (2 * n) (by omega)

lemma OMA.a185392_abs_sin_lt_one (n : ℕ) (hn : 0 < n) :
    |Real.sin (n : ℝ)| < 1 := by
  have hle : |Real.sin (n : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  refine lt_of_le_of_ne hle ?_
  intro h
  have hs : Real.sin (n : ℝ) ^ 2 = 1 := by
    rw [← sq_abs, h, one_pow]
  have hc : Real.cos (n : ℝ) = 0 := by
    have hc2 : Real.cos (n : ℝ) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (n : ℝ)]
    rw [pow_two, mul_eq_zero] at hc2
    exact hc2.elim id id
  apply OMA.a185392_sin_double_ne_zero n hn
  rw [Real.sin_two_mul, hc, mul_zero]

lemma OMA.a185392_abs_cos_ne_abs_sin (n : ℕ) (hn : 0 < n) :
    |Real.cos (n : ℝ)| ≠ |Real.sin (n : ℝ)| := by
  intro h
  have hsq : Real.cos (n : ℝ) ^ 2 = Real.sin (n : ℝ) ^ 2 := by
    calc
      Real.cos (n : ℝ) ^ 2 = |Real.cos (n : ℝ)| ^ 2 := (sq_abs _).symm
      _ = |Real.sin (n : ℝ)| ^ 2 := by rw [h]
      _ = Real.sin (n : ℝ) ^ 2 := sq_abs _
  have hc : Real.cos (2 * (n : ℝ)) = 0 := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (n : ℝ)]
  apply OMA.a185392_sin_double_ne_zero (2 * n) (by omega)
  push_cast
  rw [Real.sin_two_mul, hc, mul_zero]

lemma OMA.a185392_cast_succ_le {a b : ℕ} (h : a < b) :
    (a : ℝ) + 1 ≤ (b : ℝ) := by
  exact_mod_cast (show a + 1 ≤ b by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a185392.main := by
  intro n hn
  classical
  have f_lo (a : ℕ) : (a : ℝ) ≤ f a := le_add_of_nonneg_right (abs_nonneg _)
  have f_hi (a : ℕ) : f a ≤ (a : ℝ) + 1 := by
    exact add_le_add (le_refl (a : ℝ))
      (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have g_lo (a : ℕ) (ha : 0 < a) : (a : ℝ) < g a :=
    lt_add_of_pos_right _ (abs_pos.mpr (OMA.a185392_sin_ne_zero a ha))
  have g_hi (a : ℕ) (ha : 0 < a) : g a < (a : ℝ) + 1 := by
    exact add_lt_add_of_le_of_lt (le_refl (a : ℝ)) (OMA.a185392_abs_sin_lt_one a ha)
  have fg_lt (a b : ℕ) (hab : a < b) (hb : 0 < b) : f a < g b :=
    lt_of_le_of_lt ((f_hi a).trans (OMA.a185392_cast_succ_le hab)) (g_lo b hb)
  have gf_lt (a b : ℕ) (hab : a < b) (ha : 0 < a) : g a < f b :=
    lt_of_lt_of_le (g_hi a ha) ((OMA.a185392_cast_succ_le hab).trans (f_lo b))
  have gg_lt (a b : ℕ) (hab : a < b) (ha : 0 < a) (hb : 0 < b) : g a < g b :=
    (g_hi a ha).trans ((OMA.a185392_cast_succ_le hab).trans_lt (g_lo b hb))
  have hf (j : ℕ) (hj : 0 < j) :
      f j < g n ↔ j < n ∨ (j = n ∧ |Real.cos (n : ℝ)| < |Real.sin (n : ℝ)|) := by
    rcases lt_trichotomy j n with h | rfl | h
    · simp [fg_lt j n h hn, h]
    · simp [f, g]
    · simp [not_lt_of_gt (gf_lt n j h hn), not_lt_of_gt h, ne_of_gt h]
  have hg (k : ℕ) (hk : 0 < k) : g k < g n ↔ k < n := by
    rcases lt_trichotomy k n with h | rfl | h
    · simp [gg_lt k n h hk hn, h]
    · simp
    · simp [not_lt_of_gt (gg_lt n k h hn hk), not_lt_of_gt h]
  have hne (j : ℕ) (hj : 0 < j) : f j ≠ g n := by
    rcases lt_trichotomy j n with h | rfl | h
    · exact ne_of_lt (fg_lt j n h hn)
    · simpa [f, g] using OMA.a185392_abs_cos_ne_abs_sin j hj
    · exact ne_of_gt (gf_lt n j h hn)
  refine ⟨hf, hg, hne, ?_⟩
  have hgs : ((Finset.Icc 1 n).filter (fun k => g k < g n)) = Finset.Icc 1 (n - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk, hkn⟩, h⟩
      have hlt := (hg k (by omega)).mp h
      omega
    · rintro ⟨hk, hkn⟩
      exact ⟨⟨hk, by omega⟩, (hg k (by omega)).mpr (by omega)⟩
  rw [hgs, Nat.card_Icc]
  by_cases h : |Real.cos (n : ℝ)| < |Real.sin (n : ℝ)|
  · have hfs : ((Finset.Icc 1 n).filter (fun j => f j < g n)) = Finset.Icc 1 n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · exact And.left
      · rintro ⟨hj, hjn⟩
        refine ⟨⟨hj, hjn⟩, (hf j (by omega)).mpr ?_⟩
        rcases lt_or_eq_of_le hjn with hlt | he
        · exact Or.inl hlt
        · exact Or.inr ⟨he, h⟩
    rw [hfs, Nat.card_Icc, if_pos h]
    omega
  · have hfs : ((Finset.Icc 1 n).filter (fun j => f j < g n)) = Finset.Icc 1 (n - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj, hjn⟩, hjf⟩
        have hlt := (hf j (by omega)).mp hjf
        simp only [h, and_false, or_false] at hlt
        omega
      · rintro ⟨hj, hjn⟩
        exact ⟨⟨hj, by omega⟩, (hf j (by omega)).mpr (Or.inl (by omega))⟩
    rw [hfs, Nat.card_Icc, if_neg h]
    omega
