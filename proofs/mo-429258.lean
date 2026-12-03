import OMAStatements.S_mo_429258

private lemma exists_int_mul_pi_add_int_mem_Ioo (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < (a : ℝ) * Real.pi + b ∧ (a : ℝ) * Real.pi + b < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let f : ℕ → ℝ := fun k => Int.fract ((k : ℝ) * Real.pi)
  let g : ℕ → ℕ := fun k => ⌊f k * (N + 1 : ℕ)⌋₊
  have hg : ∀ k ∈ Finset.range (N + 2), g k ∈ Finset.range (N + 1) := by
    intro k _
    rw [Finset.mem_range]
    refine Nat.floor_lt (by positivity) |>.mpr ?_
    have hf : f k < 1 := Int.fract_lt_one _
    have hN1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    calc
      f k * (N + 1 : ℕ) < 1 * (N + 1 : ℕ) := mul_lt_mul_of_pos_right hf hN1
      _ = (N + 1 : ℕ) := one_mul _
  obtain ⟨k₁, _, k₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hg
  have hpi_ne : f k₁ ≠ f k₂ := by
    intro h
    simp only [f, Int.fract] at h
    have h1 : ((k₁ : ℝ) - (k₂ : ℝ)) * Real.pi =
        (⌊(k₁ : ℝ) * Real.pi⌋ : ℝ) - (⌊(k₂ : ℝ) * Real.pi⌋ : ℝ) := by
      linarith
    have h2 : (k₁ : ℝ) - (k₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hrat : Real.pi =
        (((⌊(k₁ : ℝ) * Real.pi⌋ - ⌊(k₂ : ℝ) * Real.pi⌋ : ℤ) / ((k₁ : ℤ) - (k₂ : ℤ)) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff h2]
      linarith [h1]
    exact irrational_pi.ne_rat _ hrat
  have hdiff_lt : |f k₁ - f k₂| < ε := by
    have hN1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    have h1 : (g k₁ : ℝ) ≤ f k₁ * (N + 1 : ℕ) := Nat.floor_le (by positivity)
    have h2 : f k₁ * (N + 1 : ℕ) < (g k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (g k₂ : ℝ) ≤ f k₂ * (N + 1 : ℕ) := Nat.floor_le (by positivity)
    have h4 : f k₂ * (N + 1 : ℕ) < (g k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at h1 h2
    have hlt : |f k₁ - f k₂| < 1 / ((N + 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hN1, ← abs_of_pos hN1, ← abs_mul, sub_mul, abs_lt]
      constructor <;> linarith
    exact lt_trans hlt (by simpa [Nat.cast_add] using hN)
  rcases lt_or_gt_of_ne hpi_ne with hlt | hgt
  · have hlin : (((k₂ : ℤ) - (k₁ : ℤ) : ℤ) : ℝ) * Real.pi +
        ((⌊(k₁ : ℝ) * Real.pi⌋ - ⌊(k₂ : ℝ) * Real.pi⌋ : ℤ) : ℝ) = f k₂ - f k₁ := by
      simp only [f, Int.fract]
      push_cast
      ring
    refine ⟨(k₂ : ℤ) - k₁, ⌊(k₁ : ℝ) * Real.pi⌋ - ⌊(k₂ : ℝ) * Real.pi⌋, ?_, ?_⟩
    · linarith
    · rw [hlin]
      have habs : f k₂ - f k₁ ≤ |f k₁ - f k₂| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
  · have hlin : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * Real.pi +
        ((⌊(k₂ : ℝ) * Real.pi⌋ - ⌊(k₁ : ℝ) * Real.pi⌋ : ℤ) : ℝ) = f k₁ - f k₂ := by
      simp only [f, Int.fract]
      push_cast
      ring
    refine ⟨(k₁ : ℤ) - k₂, ⌊(k₂ : ℝ) * Real.pi⌋ - ⌊(k₁ : ℝ) * Real.pi⌋, ?_, ?_⟩
    · linarith
    · rw [hlin]
      exact lt_of_le_of_lt (le_abs_self _) hdiff_lt

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have hirr : Irrational (1 : ℝ) := by
    apply h 1
    intro n
    have hpos : (0 : ℝ) < 1 / (n.factorial : ℝ) := by positivity
    obtain ⟨a, b, hab1, hab2⟩ := exists_int_mul_pi_add_int_mem_Ioo _ hpos
    refine ⟨a, b, ?_, ?_⟩
    · simpa using hab1
    · simpa [one_div] using hab2
  exact hirr.ne_rat 1 (by norm_num)
