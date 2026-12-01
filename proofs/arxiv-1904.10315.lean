import OMAStatements.S_arxiv_1904_10315

open PowerSeries OMA.S_arxiv_1904_10315

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10315.main := by
  intro α β hα _hβ L
  let q : PowerSeries ℂ := 4 * X
  let S := rescale (4 * (β ^ 2 - 1)) (PowerSeries.binomialSeries ℂ (1 / 2 : ℂ))
  change (constantCoeff L = α ∧ L ^ 2 - 1 = q * (L + C β) ^ 2) ↔
    L = rootFormula α β
  have hS₀ : constantCoeff S = 1 := by
    dsimp only [S]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, binomialSeries_constantCoeff]
  have hbinom : PowerSeries.binomialSeries ℂ (1 / 2 : ℂ) ^ 2 = 1 + X := by
    rw [pow_two, ← binomialSeries_add,
      show (1 / 2 : ℂ) + 1 / 2 = ((1 : ℕ) : ℂ) by norm_num,
      binomialSeries_nat, pow_one]
  have hS₂ : S ^ 2 = 1 + q * ((C β) ^ 2 - 1) := by
    dsimp only [S, q]
    rw [← map_pow, hbinom, map_add, map_one, rescale_X, map_mul, map_sub, map_pow,
      map_one, map_ofNat]
    ring
  have hαC : (C α) ^ 2 = 1 := by rw [← map_pow, hα, map_one]
  have hB : (C α * S) ^ 2 = 1 + q * ((C β) ^ 2 - 1) := by
    rw [mul_pow, hαC, one_mul, hS₂]
  have hD₀ : constantCoeff (1 - q) ≠ 0 := by simp [q]
  have hroot :
      L = rootFormula α β ↔ (1 - q) * L - q * C β = C α * S := by
    have hnum : C (4 * β) * X = q * C β := by
      dsimp only [q]
      rw [map_mul, map_ofNat]
      ring
    rw [rootFormula, hnum]
    change (L = (q * C β + C α * S) * (1 - q)⁻¹) ↔ _
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hD₀, mul_comm L, sub_eq_iff_eq_add,
      add_comm (C α * S)]
  have hshift : constantCoeff ((1 - q) * L - q * C β) = constantCoeff L := by
    simp [q]
  have hbranch : constantCoeff (C α * S) = α := by simp [hS₀]
  have hcomplete :
      ((1 - q) * L - q * C β) ^ 2 = (C α * S) ^ 2 ↔
        L ^ 2 - 1 = q * (L + C β) ^ 2 := by
    rw [hB]
    constructor
    · intro h
      have hD : 1 - q ≠ 0 := fun hz => hD₀ (by simp [hz])
      apply mul_left_cancel₀ hD
      linear_combination h
    · intro h
      linear_combination (1 - q) * h
  rw [hroot, ← hcomplete]
  constructor
  · rintro ⟨h₀, hs⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
    · exact he
    · have hneg : α = -α := by
        simpa [hshift, hbranch, h₀] using congrArg (constantCoeff (R := ℂ)) he
      exfalso
      have hzero : α = 0 := by linear_combination (1 / 2 : ℂ) * hneg
      simp [hzero] at hα
  · intro h
    exact ⟨hshift.symm.trans ((congrArg constantCoeff h).trans hbranch),
      congrArg (fun T => T ^ 2) h⟩
