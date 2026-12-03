import OMAStatements.S_arxiv_2512_02641

open OMA.S_arxiv_2512_02641

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641.main := by
  intro s t₁ t₂ hs hs' ht₁ ht₂
  have hs₀ : 0 < s := by linarith
  have hs₁ : 0 < 1 - s := sub_pos.mpr hs'
  let d : ℝ := s * t₁ + (1 - s) * t₂
  have hd : 0 < d := add_pos (mul_pos hs₀ ht₁) (mul_pos hs₁ ht₂)
  change IsLeast (possibleCoefficients s t₁ t₂) (min (s / t₂) (s ^ 2 / d))
  have hleft : s / t₂ ∈ possibleCoefficients s t₁ t₂ := by
    have hq : 0 ≤ 1 / t₂ := div_nonneg zero_le_one ht₂.le
    refine ⟨0, 1 / t₂, le_rfl, hq, ?_, ?_⟩
    · field_simp [ht₂.ne'] <;> ring
    · simp only [mul_zero, add_zero, max_eq_right (mul_nonneg hs₀.le hq)]
      simp [div_eq_mul_inv]
  have hcross : s ^ 2 / d ∈ possibleCoefficients s t₁ t₂ := by
    refine ⟨s / d, (1 - s) / d, div_nonneg hs₀.le hd.le,
      div_nonneg hs₁.le hd.le, ?_, ?_⟩
    · calc
        t₁ * (s / d) + t₂ * ((1 - s) / d) =
            (s * t₁ + (1 - s) * t₂) / d := by
          simp only [div_eq_mul_inv]
          ring
        _ = 1 := div_self hd.ne'
    · have hmeet : s * ((1 - s) / d) + (2 * s - 1) * (s / d) = s * (s / d) := by
        simp only [div_eq_mul_inv]
        ring
      rw [hmeet, max_self]
      simp only [div_eq_mul_inv]
      ring
  refine ⟨?_, ?_⟩
  · rcases le_total (s / t₂) (s ^ 2 / d) with h | h
    · simpa only [min_eq_left h] using hleft
    · simpa only [min_eq_right h] using hcross
  · intro a ha
    change ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ t₁ * b₁ + t₂ * b₂ = 1 ∧
      a = max (s * b₁) (s * b₂ + (2 * s - 1) * b₁) at ha
    rcases ha with ⟨b₁, b₂, hb₁, _, hsum, ha⟩
    have hfirst : s * b₁ ≤ a := by
      rw [ha]
      exact le_max_left _ _
    have hsecond : s * b₂ + (2 * s - 1) * b₁ ≤ a := by
      rw [ha]
      exact le_max_right _ _
    by_cases h : s * t₁ ≤ (2 * s - 1) * t₂
    · refine (min_le_left _ _).trans ((div_le_iff₀ ht₂).2 ?_)
      calc
        s = s * (t₁ * b₁ + t₂ * b₂) := by rw [hsum, mul_one]
        _ = (s * t₁) * b₁ + t₂ * (s * b₂) := by ring
        _ ≤ ((2 * s - 1) * t₂) * b₁ + t₂ * (s * b₂) :=
          add_le_add (mul_le_mul_of_nonneg_right h hb₁) le_rfl
        _ = (s * b₂ + (2 * s - 1) * b₁) * t₂ := by ring
        _ ≤ a * t₂ := mul_le_mul_of_nonneg_right hsecond ht₂.le
    · have hcoeff : 0 ≤ s * t₁ - (2 * s - 1) * t₂ :=
        sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
      refine (min_le_right _ _).trans ((div_le_iff₀ hd).2 ?_)
      calc
        s ^ 2 = s ^ 2 * (t₁ * b₁ + t₂ * b₂) := by rw [hsum, mul_one]
        _ = (s * t₁ - (2 * s - 1) * t₂) * (s * b₁) +
            (s * t₂) * (s * b₂ + (2 * s - 1) * b₁) := by ring
        _ ≤ (s * t₁ - (2 * s - 1) * t₂) * a + (s * t₂) * a :=
          add_le_add (mul_le_mul_of_nonneg_left hfirst hcoeff)
            (mul_le_mul_of_nonneg_left hsecond (mul_nonneg hs₀.le ht₂.le))
        _ = a * d := by
          change _ = a * (s * t₁ + (1 - s) * t₂)
          ring
