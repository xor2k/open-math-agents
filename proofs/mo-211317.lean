import OMAStatements.S_mo_211317

theorem OMA.solution : type_of% @OMA.S_mo_211317.main := by
  constructor
  · intro m hm
    have hs : ∀ x : ℝ, |x| < 1 →
        HasSum (fun j : ℕ => (2 : ℝ) ^ m / 2 * ((-1) ^ j * (Nat.choose (2 * m - 1 + j) j : ℝ) * x ^ j))
          ((2 : ℝ) ^ m / 2 / (1 + x) ^ (2 * m)) := by
      intro x hx
      have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (2 * m - 1) (r := -x)
        (by simpa using hx)
      have h2 := h.mul_left ((2 : ℝ) ^ m / 2)
      have e1 : (1 : ℝ) - -x = 1 + x := by ring
      have e2 : 2 * m - 1 + 1 = 2 * m := by omega
      rw [e1, e2, mul_one_div] at h2
      refine h2.congr_fun (fun j => ?_)
      have e3 : Nat.choose (2 * m - 1 + j) j = Nat.choose (j + (2 * m - 1)) (2 * m - 1) := by
        rw [add_comm j]
        exact (Nat.choose_symm_add).symm
      rw [e3, neg_pow x j]
      ring
    refine ⟨hs, ?_⟩
    have hc : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ m / 2 / (1 + x) ^ (2 * m)) 1 := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact (continuousAt_const.add continuousAt_id).pow _
      · exact pow_ne_zero _ (by norm_num)
    have hv : (2 : ℝ) ^ m / 2 / (1 + 1) ^ (2 * m) = 1 / 2 ^ (m + 1) := by
      rw [one_add_one_eq_two, two_mul, pow_add, pow_succ]
      field_simp
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    rw [hv] at ht
    refine ht.congr' ?_
    have : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with x hx
    refine (hs x ?_).tsum_eq.symm
    rw [abs_of_pos hx.1]
    exact hx.2
  · intro k N s hs
    have key : ∀ (e : ℕ) (c : ℤ),
        (∃ z : ℤ, (N : ℚ) * (s / 2 ^ e) = (c : ℚ) * z) ↔ c * (2 : ℤ) ^ e ∣ N := by
      intro e c
      have h2 : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
      constructor
      · rintro ⟨z, hz⟩
        rcases hs with rfl | rfl
        · refine ⟨z, ?_⟩
          have : (N : ℚ) = c * 2 ^ e * z := by
            field_simp at hz
            linear_combination hz
          exact_mod_cast this
        · refine ⟨-z, ?_⟩
          have : (N : ℚ) = c * 2 ^ e * (-z) := by
            field_simp at hz
            linear_combination -hz
          exact_mod_cast this
      · rintro ⟨w, rfl⟩
        rcases hs with rfl | rfl
        · refine ⟨w, ?_⟩
          push_cast
          field_simp
        · refine ⟨-w, ?_⟩
          push_cast
          field_simp
    constructor
    · have := key (4 * k + 1) 1
      simpa using this
    · have := key (4 * k + 3) 2
      have e : (2 : ℤ) * 2 ^ (4 * k + 3) = 2 ^ (4 * k + 4) := by
        rw [pow_succ (2 : ℤ) (4 * k + 3), mul_comm]
      rw [e] at this
      simpa using this
