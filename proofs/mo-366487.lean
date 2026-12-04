import OMAStatements.S_mo_366487
open OMA.S_mo_366487
open Polynomial

lemma oma_cyclotomic_sixteen (R : Type) [CommRing R] :
    cyclotomic 16 R = X ^ 8 + 1 := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := R) (n := 3) Nat.prime_two
  rw [add_comm]
  simpa [Finset.sum_range_succ] using h

lemma oma_mahler_sixteen : (cyclotomic 16 ℂ).mahlerMeasure = 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Monic.def.mp (cyclotomic.monic 16 ℂ)]
  simp only [norm_one, one_mul]
  apply Multiset.prod_eq_one
  intro u hu
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hu
  have hroot := (mem_roots (cyclotomic.monic 16 ℂ).ne_zero).mp hz
  have hpow : z ^ 8 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa [IsRoot, oma_cyclotomic_sixteen] using hroot
  have hn : ‖z‖ ^ 8 = 1 := by
    rw [← norm_pow, hpow, norm_neg, norm_one]
  rw [max_eq_left]
  by_contra! h
  have hlarge := one_lt_pow₀ h (n := 8) (by decide)
  linarith

lemma oma_exp_root (t : ℝ) (ht : 8 * t = Real.pi ∨ 8 * t = -Real.pi) :
    (cyclotomic 16 ℂ).IsRoot (Complex.exp ((t : ℂ) * Complex.I)) := by
  have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h : Complex.exp ((t : ℂ) * Complex.I) ^ 8 = -1 := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [← mul_assoc]
    rcases ht with ht | ht
    · have htc : 8 * (t : ℂ) = (Real.pi : ℂ) := by exact_mod_cast ht
      simpa only [htc] using Complex.exp_pi_mul_I
    · have htc : 8 * (t : ℂ) = -(Real.pi : ℂ) := by exact_mod_cast ht
      simpa only [htc] using hpi
  simp [IsRoot, oma_cyclotomic_sixteen, h]

lemma oma_exp_gap (t : ℝ) (ht : 0 < t) (htp : t < Real.pi) :
    ‖Complex.exp ((t : ℂ) * Complex.I) -
      Complex.exp ((-t : ℝ) * Complex.I)‖ = 2 * Real.sin t := by
  have h : Complex.exp ((t : ℂ) * Complex.I) -
      Complex.exp ((-t : ℝ) * Complex.I) =
      (2 : ℂ) * (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht htp)]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := by
  intro h
  let t : ℝ := Real.pi / 8
  let a : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  let b : ℂ := Complex.exp ((-t : ℝ) * Complex.I)
  have ht : 0 < t := by dsimp [t]; positivity
  have htp : t < Real.pi := by dsimp [t]; linarith [Real.pi_pos]
  have hgap : ‖a - b‖ = 2 * Real.sin t := oma_exp_gap t ht htp
  have hab : a ≠ b := by
    intro he
    rw [he, sub_self, norm_zero] at hgap
    linarith [Real.sin_pos_of_pos_of_lt_pi ht htp]
  have hd : 2 ≤ (cyclotomic 16 ℤ).natDegree := by
    rw [oma_cyclotomic_sixteen, ← C_1, natDegree_X_pow_add_C]
    decide
  have ha : ((cyclotomic 16 ℤ).map (Int.castRingHom ℂ)).IsRoot a := by
    rw [map_cyclotomic]
    apply oma_exp_root
    left
    dsimp [t]
    ring
  have hb : ((cyclotomic 16 ℤ).map (Int.castRingHom ℂ)).IsRoot b := by
    rw [map_cyclotomic]
    apply oma_exp_root
    right
    dsimp [t]
    ring
  have hirr : Irreducible ((cyclotomic 16 ℤ).map (Int.castRingHom ℚ)) := by
    rw [map_cyclotomic]
    exact cyclotomic.irreducible_rat (by decide)
  have hbound := h (cyclotomic 16 ℤ) a b (cyclotomic.monic 16 ℤ).isPrimitive hirr hd ha hb hab
  rw [map_cyclotomic, oma_mahler_sixteen, Real.one_rpow, one_pow, div_one, hgap] at hbound
  have hs := Real.sin_lt ht
  dsimp [t] at hs
  linarith [Real.pi_lt_four]
