import OMAStatements.S_mo_140773

open Polynomial

private noncomputable def salemQuartic : Polynomial ℤ := X ^ 4 - X ^ 3 - X ^ 2 - X + 1

private noncomputable def counterexample : Polynomial ℤ := -X ^ 3 + C 2 * X ^ 2 - X - 1

private lemma counterexample_degree : counterexample.natDegree = 3 := by
  unfold counterexample
  compute_degree!

private lemma counterexample_identity :
    (1 - X) * salemQuartic = X ^ 2 * counterexample - counterexample.reverse := by
  have hrev : counterexample.reverse = -X ^ 3 - X ^ 2 + C 2 * X - 1 := by
    ext k
    rw [coeff_reverse, counterexample_degree]
    by_cases hk : k ≤ 3
    · rw [revAt_le hk]
      interval_cases k <;> norm_num [counterexample, coeff_X_pow, coeff_X, coeff_one]
    · have hne : 3 < k := by omega
      rw [revAt_eq_self_of_lt hne, coeff_eq_zero_of_natDegree_lt (counterexample_degree ▸ hne)]
      simp [coeff_X_pow, coeff_X, coeff_one, show k ≠ 3 by omega, show k ≠ 2 by omega,
        show 1 ≠ k by omega, show k ≠ 0 by omega]
  rw [hrev]
  unfold counterexample salemQuartic
  rw [show C (2 : ℤ) = 2 from map_ofNat C 2]
  ring

private lemma salemQuartic_monic : salemQuartic.Monic := by
  unfold salemQuartic
  monicity!

private lemma salemQuartic_irreducible : Irreducible salemQuartic := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmap : salemQuartic.map (Int.castRingHom (ZMod 2)) = cyclotomic 5 (ZMod 2) := by
    rw [cyclotomic_prime]
    have hneg (f : Polynomial (ZMod 2)) : -f = f := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul, show (2 : Polynomial (ZMod 2)) = 0 from CharP.cast_eq_zero _ 2, zero_mul]
    simp only [salemQuartic, Polynomial.map_add, Polynomial.map_pow,
      map_X, Polynomial.map_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero,
      pow_one, zero_add, sub_eq_add_neg, Polynomial.map_neg, hneg]
    ring
  have hord (h : Nat.Coprime 2 5) : orderOf (ZMod.unitOfCoprime 2 h) = 4 := by
    have hfour : (ZMod.unitOfCoprime 2 h) ^ 4 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
      decide
    have htwo : (ZMod.unitOfCoprime 2 h) ^ 2 ≠ 1 := by
      intro heq
      have heq' := congrArg (fun x : (ZMod 5)ˣ => (x : ZMod 5)) heq
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at heq'
      exact (by decide : (2 : ZMod 5) ^ 2 ≠ 1) heq'
    exact orderOf_eq_prime_pow (p := 2) (n := 1) htwo hfour
  refine salemQuartic_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ ?_
  rw [hmap]
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (by decide : ¬ 2 ∣ 5) dvd_rfl
  rw [hord, natDegree_cyclotomic]
  decide

private lemma salemQuartic_eval {K : Type*} [CommRing K] (z : K) :
    salemQuartic.eval₂ (Int.castRingHom K) z = z ^ 4 - z ^ 3 - z ^ 2 - z + 1 := by
  simp only [salemQuartic, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]

-- The substitution t = z + z⁻¹ reduces the quartic to t² - t - 3.
private lemma salemQuartic_factor {z a b c d u v : ℂ}
    (hab_add : a + b = u) (hab_mul : a * b = 1)
    (hcd_add : c + d = v) (hcd_mul : c * d = 1)
    (huv_add : u + v = 1) (huv_mul : u * v = -3) :
    salemQuartic.eval₂ (Int.castRingHom ℂ) z = ((z - a) * (z - b)) * ((z - c) * (z - d)) := by
  have h₁ : (z - a) * (z - b) = z ^ 2 - u * z + 1 := by
    linear_combination -z * hab_add + hab_mul
  have h₂ : (z - c) * (z - d) = z ^ 2 - v * z + 1 := by
    linear_combination -z * hcd_add + hcd_mul
  rw [salemQuartic_eval, h₁, h₂]
  linear_combination (z ^ 3 + z) * huv_add - z ^ 2 * huv_mul

private lemma trace_values : ∃ u v : ℝ, 2 < u ∧ -2 < v ∧ v < 2 ∧ u + v = 1 ∧ u * v = -3 := by
  let s := Real.sqrt 13
  have hs : s ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs3 : 3 < s := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs4 : s < 4 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  let u := (1 + s) / 2
  let v := (1 - s) / 2
  have hu : 2 < u := by dsimp [u]; linarith only [hs3]
  have hvlo : -2 < v := by dsimp [v]; linarith only [hs4]
  have hvhi : v < 2 := by dsimp [v]; linarith only [hs3]
  have huv_add : u + v = 1 := by dsimp [u, v]; ring
  have huv_mul : u * v = -3 := by dsimp [u, v]; nlinarith only [hs]
  exact ⟨u, v, hu, hvlo, hvhi, huv_add, huv_mul⟩

private lemma real_pair (u : ℝ) (hu : 2 < u) :
    ∃ a b : ℝ, 1 < a ∧ a + b = u ∧ a * b = 1 := by
  let r := Real.sqrt (u ^ 2 - 4)
  have hr : r ^ 2 = u ^ 2 - 4 := Real.sq_sqrt (by nlinarith only [hu, sq_nonneg (u - 2)])
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  let a := (u + r) / 2
  let b := (u - r) / 2
  have ha : 1 < a := by dsimp [a]; linarith only [hu, hr0]
  have hab_add : a + b = u := by dsimp [a, b]; ring
  have hab_mul : a * b = 1 := by dsimp [a, b]; nlinarith only [hr]
  exact ⟨a, b, ha, hab_add, hab_mul⟩

open scoped ComplexConjugate in
private lemma unit_pair (v : ℝ) (hvlo : -2 < v) (hvhi : v < 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c + conj c = (v : ℂ) ∧ c * conj c = 1 := by
  let w := Real.sqrt (4 - v ^ 2)
  have hw : w ^ 2 = 4 - v ^ 2 := Real.sq_sqrt (by
    nlinarith only [mul_pos (show 0 < 2 + v by linarith only [hvlo]) (sub_pos.mpr hvhi)])
  let c : ℂ := ⟨v / 2, w / 2⟩
  have hc_sq : Complex.normSq c = 1 := by
    rw [Complex.normSq_apply]
    change v / 2 * (v / 2) + w / 2 * (w / 2) = 1
    nlinarith only [hw]
  have hc : ‖c‖ = 1 := by rw [Complex.norm_def, hc_sq, Real.sqrt_one]
  have hcd_add : c + conj c = (v : ℂ) := by
    rw [Complex.add_conj]
    exact congrArg Complex.ofReal (by change 2 * (v / 2) = v; ring)
  have hcd_mul : c * conj c = 1 := by rw [Complex.mul_conj, hc_sq, Complex.ofReal_one]
  exact ⟨c, hc, hcd_add, hcd_mul⟩

open scoped ComplexConjugate in
private lemma salemQuartic_root_factor :
    ∃ a b : ℝ, ∃ c : ℂ, 1 < a ∧ a * b = 1 ∧ ‖c‖ = 1 ∧
      ∀ z : ℂ, salemQuartic.eval₂ (Int.castRingHom ℂ) z =
        ((z - a) * (z - b)) * ((z - c) * (z - conj c)) := by
  obtain ⟨u, v, hu, hvlo, hvhi, huv_add, huv_mul⟩ := trace_values
  obtain ⟨a, b, ha, hab_add, hab_mul⟩ := real_pair u hu
  obtain ⟨c, hc, hcd_add, hcd_mul⟩ := unit_pair v hvlo hvhi
  refine ⟨a, b, c, ha, hab_mul, hc, fun z => ?_⟩
  exact salemQuartic_factor (u := (u : ℂ)) (v := (v : ℂ))
    (by exact_mod_cast hab_add) (by exact_mod_cast hab_mul) hcd_add hcd_mul
    (by exact_mod_cast huv_add) (by exact_mod_cast huv_mul)

private lemma salemQuartic_aeval {a : ℝ}
    (hz : salemQuartic.eval₂ (Int.castRingHom ℂ) (a : ℂ) = 0) :
    aeval a salemQuartic = 0 := by
  rw [aeval_def, algebraMap_int_eq]
  rw [salemQuartic_eval] at hz ⊢
  exact_mod_cast hz

private lemma norm_of_reciprocal {a b : ℝ} (ha : 1 < a) (hab : a * b = 1) : ‖(b : ℂ)‖ ≤ 1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb : b = a⁻¹ := by
    calc
      b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
      _ = a⁻¹ := by rw [hab, mul_one]
  simpa only [hb, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha0.le)] using
    inv_le_one_of_one_le₀ ha.le

open scoped ComplexConjugate in
private lemma salemQuartic_roots :
    ∃ a : ℝ, 1 < a ∧ IsIntegral ℤ a ∧ salemQuartic = minpoly ℤ a ∧
      (∀ z : ℂ, salemQuartic.eval₂ (Int.castRingHom ℂ) z = 0 →
        z ≠ (a : ℂ) → ‖z‖ ≤ 1) ∧
      (∃ z : ℂ, salemQuartic.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ = 1) := by
  obtain ⟨a, b, c, ha, hab, hc, factor⟩ := salemQuartic_root_factor
  have hroot : aeval a salemQuartic = 0 := salemQuartic_aeval (a := a) <|
    (factor (a : ℂ)).trans (by simp only [sub_self, zero_mul])
  have hIntegral : IsIntegral ℤ a := ⟨salemQuartic, salemQuartic_monic, hroot⟩
  have hmin : salemQuartic = minpoly ℤ a := by
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hIntegral hroot
    have hqUnit := (salemQuartic_irreducible.isUnit_or_isUnit hq).resolve_left
      (minpoly.not_isUnit ℤ a)
    have hqMonic := (minpoly.monic hIntegral).of_mul_monic_left (hq ▸ salemQuartic_monic)
    rw [hq, hqMonic.eq_one_of_isUnit hqUnit, mul_one]
  refine ⟨a, ha, hIntegral, hmin, ?_, ?_⟩
  · intro z hz hza
    rcases mul_eq_zero.mp ((factor z).symm.trans hz) with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact (hza (sub_eq_zero.mp h)).elim
      · exact (sub_eq_zero.mp h).symm ▸ norm_of_reciprocal ha hab
    · rcases mul_eq_zero.mp h with h | h
      · exact le_of_eq ((congrArg norm (sub_eq_zero.mp h)).trans hc)
      · exact le_of_eq ((congrArg norm (sub_eq_zero.mp h)).trans ((Complex.norm_conj c).trans hc))
  · exact ⟨c, (factor c).trans (by simp only [sub_self, zero_mul, mul_zero]), hc⟩

theorem OMA.solution : type_of% @OMA.S_mo_140773.main := by
  intro h
  obtain ⟨b, _, hb, heq, _⟩ := h counterexample salemQuartic 2 counterexample_identity salemQuartic_roots
  have hm : counterexample.Monic := heq ▸ minpoly.monic hb
  rw [Monic, leadingCoeff, counterexample_degree] at hm
  norm_num [counterexample, coeff_X_pow, coeff_X, coeff_one] at hm
