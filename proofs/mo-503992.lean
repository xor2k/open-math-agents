import OMAStatements.S_mo_503992
import Mathlib

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  obtain ⟨p, q, hf, hd⟩ := h 1 2 (X 1 ^ 2 + 1) 1 ![HahnSeries.C Complex.I, HahnSeries.C (-Complex.I)]
    one_pos one_ne_zero (by
      simp only [OMA.S_mo_503992.atInfinity, map_add, map_pow, map_one, aeval_X, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Polynomial.C_1, one_mul]
      have : (HahnSeries.C Complex.I : HahnSeries ℤ ℂ) * HahnSeries.C Complex.I = -1 := by
        rw [← map_mul, hI, map_neg, map_one]
      have h2 : (Polynomial.C (HahnSeries.C Complex.I) : Polynomial (HahnSeries ℤ ℂ)) *
          Polynomial.C (HahnSeries.C Complex.I) = -1 := by
        rw [← map_mul, this, map_neg, map_one]
      rw [map_neg, map_neg, show ∀ u v : Polynomial (HahnSeries ℤ ℂ), (u - v) * (u - -v) = u ^ 2 - v * v by intros; ring, h2]; ring)
    (by
      intro i j hj
      fin_cases i <;> simp [HahnSeries.C_apply, HahnSeries.coeff_single] <;> omega)
    (by
      intro i
      have : {k : Fin 2 | ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          (![HahnSeries.C Complex.I, HahnSeries.C (-Complex.I)] i : HahnSeries ℤ ℂ).coeff (-(j : ℤ)) =
          (![HahnSeries.C Complex.I, HahnSeries.C (-Complex.I)] k : HahnSeries ℤ ℂ).coeff (-(j : ℤ))} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro j hj _
        have : (-(j:ℤ)) ≠ 0 := by omega
        fin_cases i <;> fin_cases k <;> simp [HahnSeries.C_apply, HahnSeries.coeff_single, this]
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact even_two)
  have hq : q = 0 := by
    by_contra hq0
    have hle : weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) (X 1 ^ 2 + 1 : OMA.S_mo_503992.Bivariate) ≤ (2 : ℕ) := by
      unfold weightedTotalDegree'
      apply Finset.sup_le
      intro s hs
      rw [mem_support_iff, coeff_add, coeff_X_pow, coeff_one] at hs
      by_cases h1 : Finsupp.single 1 2 = s
      · subst h1; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
      · by_cases h0 : (0 : Fin 2 →₀ ℕ) = s
        · subst h0; simp
        · simp [h1, h0] at hs
    have hb := (MvPolynomial.weightedTotalDegree'_eq_bot_iff (![2, 1] : Fin 2 → ℕ) q).not.mpr hq0
    obtain ⟨d, hd'⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [← hd'] at hd
    have := hd.trans hle
    have h4 : d + max (2 * 1) (2 * 2) ≤ 2 := WithBot.coe_le_coe.mp (by rw [WithBot.coe_add]; exact this)
    omega
  subst hq
  rw [add_zero] at hf
  have e1 := congrArg (MvPolynomial.eval ![0, Complex.I]) hf
  have e2 := congrArg (fun g => MvPolynomial.eval ![0, Complex.I] (pderiv 1 g)) hf
  simp at e1 e2
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e1.symm
  rw [this, zero_mul] at e2
  exact Complex.I_ne_zero e2
