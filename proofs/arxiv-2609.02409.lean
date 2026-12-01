import OMAStatements.S_arxiv_2609_02409

open OMA.S_arxiv_2609_02409
open PowerSeries

private theorem exp_subst_add {f g : PowerSeries Coeff}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (exp Coeff).subst f * (exp Coeff).subst g = (exp Coeff).subst (f + g) := by
  let a : Fin 2 → PowerSeries Coeff := ![f, g]
  have ha : MvPowerSeries.HasSubst a :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      change constantCoeff (a i) = 0
      fin_cases i
      · simpa [a] using hf
      · simpa [a] using hg
  let X₀ := MvPowerSeries.X (R := Coeff) (0 : Fin 2)
  let X₁ := MvPowerSeries.X (R := Coeff) (1 : Fin 2)
  have h :
      (exp Coeff).subst X₀ * (exp Coeff).subst X₁ = (exp Coeff).subst (X₀ + X₁) := by
    ext1 e
    rw [coeff_subst_X_zero_subst_mul_X_one, coeff_subst_X_zero_add_X_one]
    simp only [coeff_exp, ← map_natCast (algebraMap ℚ Coeff), ← map_mul]
    congr 1
    have hfac : (↑((e 0 + e 1).choose (e 0)) : ℚ) *
        (e 0).factorial * (e 1).factorial = (e 0 + e 1).factorial := by
      rw [Nat.choose_symm_add]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (e 0) (e 1)
    field_simp
    simpa [mul_assoc, mul_comm, mul_left_comm] using hfac.symm
  have hsubst (t : MvPowerSeries (Fin 2) Coeff) (ht : PowerSeries.HasSubst t) :
      MvPowerSeries.subst a ((exp Coeff).subst t) =
        (exp Coeff).subst (MvPowerSeries.subst a t) :=
    MvPowerSeries.subst_comp_subst_apply ht.const ha (exp Coeff)
  have hx₀ : PowerSeries.HasSubst X₀ := .X _
  have hx₁ : PowerSeries.HasSubst X₁ := .X _
  have eq := congrArg (MvPowerSeries.subst a) h
  rw [MvPowerSeries.subst_mul ha, hsubst _ hx₀, hsubst _ hx₁, hsubst _ (hx₀.add hx₁),
    MvPowerSeries.subst_add ha] at eq
  simpa [X₀, X₁, a, MvPowerSeries.subst_X ha] using eq

private theorem constantCoeff_exp_subst {f : PowerSeries Coeff} (hf : constantCoeff f = 0) :
    constantCoeff ((exp Coeff).subst f) = 1 := by
  change MvPowerSeries.constantCoeff ((exp Coeff).subst f) = 1
  rw [constantCoeff_subst (.of_constantCoeff_zero' hf), finsum_eq_single _ 0]
  · simp
  · intro n hn
    change _ • constantCoeff (f ^ n) = _
    simp [hf, zero_pow hn]

private theorem gammaLog_constant (x : Coeff) : constantCoeff (gammaLog x) = 0 := by
  simp [gammaLog]

private theorem sLog_constant (x : Coeff) : constantCoeff (sLog x) = 0 := by
  simp [sLog]

private theorem gammaLog_reflection (x : Coeff) : gammaLog (-x) = -gammaLog (x + 1) := by
  ext1 n
  simp only [gammaLog, map_neg, coeff_mk]
  split_ifs with hn
  · have ho : Odd (n + 1) := ⟨n / 2, by omega⟩
    have hb : Polynomial.aeval (-x) (Polynomial.bernoulli (n + 1)) =
        -Polynomial.aeval (x + 1) (Polynomial.bernoulli (n + 1)) := by
      simpa [Polynomial.aeval_comp, ho.neg_one_pow, add_comm] using
        congrArg (Polynomial.aeval (x + 1)) (Polynomial.bernoulli_comp_one_sub_X (n + 1))
    rw [hb, smul_neg]
  · simp

private theorem gammaLog_shift (x : Coeff) : gammaLog (x + 1) = gammaLog x + sLog x := by
  ext1 n
  simp only [gammaLog, sLog, map_add, coeff_mk]
  split_ifs with hn
  · have hb : Polynomial.aeval (x + 1) (Polynomial.bernoulli (n + 1)) =
        Polynomial.aeval x (Polynomial.bernoulli (n + 1)) + (n + 1) • x ^ n := by
      simpa [Polynomial.aeval_comp, add_comm] using
        congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X (n + 1))
    rw [hb, smul_add, ← Nat.cast_smul_eq_nsmul ℚ (n + 1), smul_smul]
    congr 2
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  · simp

private theorem gamma_reflection_product (x : Coeff) : gamma (-x) * gamma (x + 1) = 1 := by
  rw [gamma, gamma, exp_subst_add (gammaLog_constant _) (gammaLog_constant _),
    gammaLog_reflection, neg_add_cancel, subst_zero_eq_C_constantCoeff]
  simp

private theorem gamma_shift (x : Coeff) : gamma (x + 1) = gamma x * seriesS x := by
  rw [gamma, gamma, seriesS, gammaLog_shift, exp_subst_add (gammaLog_constant _) (sLog_constant _)]

private theorem gamma_shift_range (x : Coeff) (n : ℕ) :
    gamma x * (∏ k ∈ Finset.range n, seriesS (x + k)) = gamma (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.cast_succ, ← add_assoc, gamma_shift]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d _
  constructor
  · exact left_inv_eq_right_inv (gamma_reflection_product x)
      (mul_invOfUnit _ 1 (constantCoeff_exp_subst (gammaLog_constant _)))
  · apply left_inv_eq_right_inv (a := ∏ k ∈ Finset.range (d + 1), seriesS (x + k))
    · calc
        _ = gamma (-x - d) * (gamma x * ∏ k ∈ Finset.range (d + 1), seriesS (x + k)) := by
          ac_rfl
        _ = 1 := by
          rw [gamma_shift_range, Nat.cast_succ, ← add_assoc, sub_eq_add_neg, ← neg_add]
          exact gamma_reflection_product (x + d)
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ =>
        mul_invOfUnit _ 1 (constantCoeff_exp_subst (sLog_constant _))
