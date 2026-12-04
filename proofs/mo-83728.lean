import OMAStatements.S_mo_83728
open OMA.S_mo_83728

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have hm (I J : FractionalIdeal (nonZeroDivisors R) K) :
      FractionalIdeal.absNorm (I * J) =
        FractionalIdeal.absNorm I * FractionalIdeal.absNorm J :=
    map_mul _ _ _
  have hone :
      FractionalIdeal.absNorm (1 : FractionalIdeal (nonZeroDivisors R) K) = 1 :=
    map_one _
  have hprod :
      (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
        (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
        (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) =
      (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) *
        FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by
    simp only [hm, Units.val_mul, Int.cast_mul]
    ring
  rw [hprod]
  constructor
  · rintro ⟨hI, hN⟩
    have hs : s₁ * s₂ * s₃ = 1 := by
      rcases Int.units_eq_one_or (s₁ * s₂ * s₃) with hs | hs
      · exact hs
      · have hn := FractionalIdeal.absNorm_nonneg (I₁ * I₂ * I₃)
        norm_num [hs] at hN
        rw [hm, hm] at hn
        exfalso
        linarith only [hn, hN]
    refine ⟨?_, hs⟩
    obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hI
    rw [← hJ, FractionalIdeal.coeIdeal_absNorm] at hN
    have hn : (Ideal.absNorm J : ℚ) = 1 := by
      simpa [hs] using hN
    have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (by exact_mod_cast hn)
    rw [← hJ, htop]
    simp
  · rintro ⟨hI, hs⟩
    exact ⟨hI.le, by simp [hI, hs, hone]⟩
