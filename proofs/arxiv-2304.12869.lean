import OMAStatements.S_arxiv_2304_12869

open OMA.S_arxiv_2304_12869

lemma OMA.cyclotomic_le_of_dvd_2304_12869 {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    cyclotomic a ≤ cyclotomic b := by
  obtain ⟨k, rfl⟩ := hab
  have hk : k ≠ 0 := by
    intro h
    simp [h] at hb
  have hkC : (k : ℂ) ≠ 0 := by
    exact_mod_cast hk
  let c : ℂ := 2 * Real.pi * Complex.I
  have he : c / (a : ℂ) = (k : ℂ) * (c / ((a * k : ℕ) : ℂ)) := by
    rw [Nat.cast_mul, ← div_div, mul_comm (k : ℂ), div_mul_cancel₀ _ hkC]
  have hpow : Complex.exp (c / (a : ℂ)) =
      Complex.exp (c / ((a * k : ℕ) : ℂ)) ^ k := by
    rw [he, ← nsmul_eq_mul, Complex.exp_nsmul]
  have hz : Complex.exp (c / ((a * k : ℕ) : ℂ)) ∈ cyclotomic (a * k) :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  change IntermediateField.adjoin ℚ {Complex.exp (c / (a : ℂ))} ≤ cyclotomic (a * k)
  apply IntermediateField.adjoin_simple_le_iff.mpr
  rw [hpow]
  exact pow_mem hz k

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12869.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ ρ σ p n m hp _ hm _ hnm h
  have hle : cyclotomic (p * n) ≤ cyclotomic (p * m) :=
    OMA.cyclotomic_le_of_dvd_2304_12869 (mul_pos hp.pos hm) (Nat.mul_dvd_mul_left p hnm)
  have heq := congrArg (fun K : IntermediateField ℚ ℂ => cyclotomic (p * m) ⊔ K) h
  simpa only [← sup_assoc, sup_eq_left.mpr hle] using heq
