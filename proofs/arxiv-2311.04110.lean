import OMAStatements.S_arxiv_2311_04110

open OMA.S_arxiv_2311_04110

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04110.main := by
  intro ζ hζ
  dsimp only
  have hpow : ζ ^ 7 = 1 := hζ.pow_eq_one
  have hzero : ζ ≠ 0 := by
    intro h
    norm_num [h] at hpow
  have hone : ζ ≠ 1 := by
    intro h
    have hd : 7 ∣ (1 : ℕ) := hζ.dvd_of_pow_eq_one 1 (by simpa using h)
    norm_num at hd
  have hsum : ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hone)
    calc
      (ζ - 1) * (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) =
          ζ ^ 7 - 1 := by ring
      _ = 0 := by rw [hpow, sub_self]
  calc
    (ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1 =
        (ζ ^ 6 + ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) / ζ ^ 3 := by
      field_simp [hzero]
      ring
    _ = 0 := by rw [hsum, zero_div]
