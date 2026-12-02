import OMAStatements.S_mo_279592
import Mathlib

open Polynomial

noncomputable section

namespace OMA.Mo279592

private abbrev K := ZMod 2
private abbrev P := K[X]

private def base : P := X ^ 2 + X + 1
private def inverted : P := X + base * (X + 1)

private lemma base_degree : base.natDegree = 2 := by
  unfold base
  compute_degree!

private lemma inverted_degree : inverted.natDegree = 3 := by
  unfold inverted base
  compute_degree!

private lemma zero_or_one (t : K) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma base_eval (t : K) : base.eval t = 1 := by
  rcases zero_or_one t with rfl | rfl
  · simp [base]
  · simp [base, CharTwo.add_self_eq_zero]

private lemma inverted_eval (t : K) : inverted.eval t = 1 := by
  rcases zero_or_one t with rfl | rfl <;>
    simp [inverted, base_eval, CharTwo.add_self_eq_zero]

private lemma base_irreducible : Irreducible base := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [base_degree]
  · intro t
    simp [IsRoot, base_eval]

private lemma inverted_irreducible : Irreducible inverted := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [inverted_degree]
  · intro t
    simp [IsRoot, inverted_eval]

private abbrev R := Localization.Away inverted
private def loc : P →+* R := algebraMap P R
private abbrev B : R := loc base

private local instance : IsDomain R := Localization.Away.isDomain inverted_irreducible.ne_zero

private lemma loc_injective : Function.Injective loc :=
  IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors inverted_irreducible.ne_zero)

private lemma inverted_unit : IsUnit (loc inverted) :=
  IsLocalization.Away.algebraMap_isUnit inverted

/-- Divisibility by a polynomial coprime to the inverted polynomial descends to the polynomial ring. -/
private lemma dvd_of_loc_dvd {p q : P} (hp : ¬inverted ∣ p) (h : loc p ∣ loc q) : p ∣ q := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (S := R) inverted z
  have he : q * inverted ^ n = p * w := by
    apply loc_injective
    rw [loc.map_mul, loc.map_mul, loc.map_pow, hz, mul_assoc]
    exact congrArg (loc p * ·) hw
  exact (inverted_irreducible.coprime_pow_of_not_dvd n hp).dvd_of_dvd_mul_right
    ⟨w, he⟩

private lemma base_coprime : ¬inverted ∣ base := by
  intro h
  have := natDegree_le_of_dvd h base_irreducible.ne_zero
  rw [base_degree, inverted_degree] at this
  omega

private lemma B_ne_zero : B ≠ 0 :=
  fun h => base_irreducible.ne_zero (loc_injective (h.trans loc.map_zero.symm))

private lemma B_nonunit : ¬IsUnit B := by
  intro h
  have hd : loc base ∣ loc 1 := by simpa only [map_one] using (h.dvd : B ∣ (1 : R))
  exact base_irreducible.not_isUnit (isUnit_iff_dvd_one.mpr (dvd_of_loc_dvd base_coprime hd))

private lemma exists_reduced (x : R) :
    ∃ p : P, Associated (loc p) x ∧ (x ≠ 0 → ¬inverted ∣ p) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp, by simp⟩
  obtain ⟨p, n, hp, hn⟩ :=
    exists_reduced_fraction' inverted R hx inverted_irreducible
  have hu : IsUnit (selfZPow inverted R n) :=
    isUnit_iff_dvd_one.mpr ⟨_, (selfZPow_mul_neg inverted R n).symm⟩
  exact ⟨p, hn ▸ (associated_unit_mul_left _ _ hu).symm, fun _ => hp⟩

private def poly (x : R) : P := (exists_reduced x).choose

private lemma poly_associated (x : R) : Associated (loc (poly x)) x :=
  (exists_reduced x).choose_spec.1

private lemma poly_coprime {x : R} (hx : x ≠ 0) : ¬inverted ∣ poly x :=
  (exists_reduced x).choose_spec.2 hx

private lemma poly_ne_zero {x : R} (hx : x ≠ 0) : poly x ≠ 0 := by
  intro hp
  have h := (poly_associated x).symm
  rw [hp, map_zero, associated_zero_iff_eq_zero] at h
  exact hx h

private lemma poly_dvd {x : R} {p : P} (hx : x ≠ 0) (h : x ∣ loc p) :
    poly x ∣ p :=
  dvd_of_loc_dvd (poly_coprime hx) ((poly_associated x).dvd.trans h)

private lemma poly_degree_le {x : R} {p : P} (hx : x ≠ 0) (hp : p ≠ 0)
    (h : x ∣ loc p) : (poly x).natDegree ≤ p.natDegree :=
  natDegree_le_of_dvd (poly_dvd hx h) hp

/-- The base and its associates have degree two. Other nonzero nonunits use the
ordinary degree after removing factors of the inverted polynomial, shifted by two. -/
private def radixDegree (x : R) : ℕ := by
  classical
  exact if x = 0 then 0 else if IsUnit x then 1 else
    if Associated x B then 2 else (poly x).natDegree + 2

private lemma radixDegree_pos {x : R} (hx : x ≠ 0) : 0 < radixDegree x := by
  unfold radixDegree
  rw [if_neg hx]
  split_ifs <;> omega

private lemma radixDegree_unit {x : R} (hx : IsUnit x) : radixDegree x = 1 := by
  simp [radixDegree, hx, hx.ne_zero]

private lemma radixDegree_base : radixDegree B = 2 := by
  simp [radixDegree, B_ne_zero, B_nonunit]

private lemma radixDegree_lt_two {x : R} : radixDegree x < 2 ↔ x = 0 ∨ IsUnit x := by
  unfold radixDegree
  split_ifs <;> simp_all

private lemma radixDegree_le_of_dvd {x y : R} (hy : y ≠ 0) (h : x ∣ y) :
    radixDegree x ≤ radixDegree y := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hy (zero_dvd_iff.mp h)
  by_cases hu : IsUnit y
  · rw [radixDegree_unit hu, radixDegree_unit (isUnit_of_dvd_unit h hu)]
  by_cases hxu : IsUnit x
  · rw [radixDegree_unit hxu]
    exact radixDegree_pos hy
  by_cases hb : Associated y B
  · have hd : poly x ∣ base := poly_dvd hx (h.trans hb.dvd)
    have hxb : Associated x B := by
      rcases base_irreducible.dvd_iff.mp hd with hp | hp
      · exact (hxu ((poly_associated x).isUnit (hp.map loc))).elim
      · exact (poly_associated x).symm.trans (hp.symm.map loc)
    simp [radixDegree, hx, hy, hu, hxu, hb, hxb]
  by_cases hxb : Associated x B
  · simp [radixDegree, hx, hy, hu, hxu, hb, hxb]
  simp only [radixDegree, if_neg hx, if_neg hy, if_neg hxu, if_neg hu, if_neg hb, if_neg hxb]
  exact Nat.add_le_add_right
    (poly_degree_le hx (poly_ne_zero hy) (h.trans (poly_associated y).symm.dvd)) _

private lemma radixDegree_le_poly (p : P) : radixDegree (loc p) ≤ p.natDegree + 2 := by
  by_cases hp : loc p = 0
  · simp [radixDegree, hp]
  by_cases hu : IsUnit (loc p)
  · rw [radixDegree_unit hu]
    omega
  by_cases hb : Associated (loc p) B
  · simp [radixDegree, hp, hu, hb]
  simp only [radixDegree, if_neg hp, if_neg hu, if_neg hb]
  have hp0 : p ≠ 0 := fun h => hp (by rw [h, loc.map_zero])
  exact Nat.add_le_add_right (poly_degree_le hp hp0 dvd_rfl) _

/-- Modulo the base, the square of the inverted polynomial represents X + 1. -/
private lemma inverted_sq :
    inverted ^ 2 = X + 1 + base * (1 + base * (X + 1) ^ 2) := by
  have hx : (X : P) ^ 2 = X + 1 + base := calc
    (X : P) ^ 2 = (X + 1) + (X + 1) + X ^ 2 := by
      rw [CharTwo.add_self_eq_zero, zero_add]
    _ = X + 1 + base := by unfold base; ring
  calc
    inverted ^ 2 = X ^ 2 + (base * (X + 1)) ^ 2 := CharTwo.add_sq _ _
    _ = _ := by rw [hx]; ring

private lemma divide_linear (c d : K) :
    ∃ q r : P, base * q + r = C c * X + C d ∧ (r = 0 ∨ IsUnit (loc r)) := by
  rcases zero_or_one c with rfl | rfl <;> rcases zero_or_one d with rfl | rfl
  · exact ⟨0, 0, by simp, Or.inl rfl⟩
  · exact ⟨0, 1, by simp, Or.inr (by simp)⟩
  · refine ⟨-(X + 1), inverted, ?_, Or.inr inverted_unit⟩
    simp [inverted]
    ring
  · refine ⟨-(1 + base * (X + 1) ^ 2), inverted ^ 2, ?_, Or.inr ?_⟩
    · simp [inverted_sq]
      ring
    · rw [map_pow]
      exact inverted_unit.pow _

private lemma divide_base (p : P) :
    ∃ q r : P, base * q + r = p ∧ (r = 0 ∨ IsUnit (loc r)) := by
  have hdeg : (p % base).natDegree ≤ 1 := by
    have h := natDegree_mod_lt p (q := base) (by simp [base_degree])
    rw [base_degree] at h
    omega
  obtain ⟨c, d, hcd⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  obtain ⟨q, r, hqr, hr⟩ := divide_linear c d
  refine ⟨p / base + q, r, ?_, hr⟩
  calc
    base * (p / base + q) + r = base * (p / base) + (base * q + r) := by ring
    _ = base * (p / base) + p % base := by rw [hqr, ← hcd]
    _ = p := EuclideanDomain.div_add_mod p base

private lemma polynomial_divisor {y : R} (hy : y ≠ 0) :
    ∃ d : P, Associated (loc d) y ∧
      ∀ p : P, ∃ q r : P, d * q + r = p ∧ radixDegree (loc r) < radixDegree y := by
  by_cases hu : IsUnit y
  · have h : Associated (loc 1) y := by
      rw [loc.map_one, Associated.comm, associated_one_iff_isUnit]
      exact hu
    exact ⟨1, h, fun p => ⟨p, 0, by simp, by simp [radixDegree, hy, hu]⟩⟩
  by_cases hb : Associated y B
  · refine ⟨base, hb.symm, fun p => ?_⟩
    obtain ⟨q, r, hqr, hr⟩ := divide_base p
    have hdeg : radixDegree y = 2 := by simp [radixDegree, hy, hu, hb]
    refine ⟨q, r, hqr, ?_⟩
    rw [hdeg, radixDegree_lt_two]
    rcases hr with rfl | hr
    · exact Or.inl loc.map_zero
    · exact Or.inr hr
  have hpdeg : (poly y).natDegree ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact poly_ne_zero hy (by simpa using hc.symm)
    have hcu : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc0).map C
    exact hu ((poly_associated y).isUnit (hc ▸ hcu.map loc))
  refine ⟨poly y, poly_associated y, fun p => ⟨p / poly y, p % poly y, ?_, ?_⟩⟩
  · exact EuclideanDomain.div_add_mod p (poly y)
  · simp only [radixDegree, if_neg hy, if_neg hu, if_neg hb]
    exact (radixDegree_le_poly _).trans_lt (Nat.add_lt_add_right (natDegree_mod_lt p hpdeg) _)

private lemma exists_division (x : R) {y : R} (hy : y ≠ 0) :
    ∃ q r : R, y * q + r = x ∧ radixDegree r < radixDegree y := by
  obtain ⟨d, ⟨v, hv⟩, hdiv⟩ := polynomial_divisor hy
  obtain ⟨u, hu⟩ := poly_associated x
  obtain ⟨q, r, hqr, hr⟩ := hdiv (poly x)
  refine ⟨(↑v⁻¹ : R) * (loc q * (u : R)), loc r * (u : R), ?_, ?_⟩
  · calc
      y * ((↑v⁻¹ : R) * (loc q * (u : R))) + loc r * (u : R) =
          loc d * ((v : R) * (↑v⁻¹ : R)) * (loc q * (u : R)) + loc r * (u : R) := by
            rw [← hv]
            simp only [mul_assoc]
      _ = (loc d * loc q + loc r) * (u : R) := by
        rw [Units.mul_inv, mul_one, add_mul, mul_assoc]
      _ = x := by rw [← loc.map_mul, ← loc.map_add, hqr, hu]
  · have hle : radixDegree (loc r * (u : R)) ≤ radixDegree (loc r) := by
      by_cases h : loc r = 0
      · simp [h]
      · exact radixDegree_le_of_dvd h (associated_mul_unit_left _ _ u.isUnit).dvd
    exact hle.trans_lt hr

private def division (x y : R) : R × R := by
  classical
  exact if hy : y = 0 then (0, x) else
    ((exists_division x hy).choose, (exists_division x hy).choose_spec.choose)

private lemma division_spec (x y : R) (hy : y ≠ 0) :
    y * (division x y).1 + (division x y).2 = x ∧
      radixDegree (division x y).2 < radixDegree y := by
  simpa only [division, dif_neg hy] using (exists_division x hy).choose_spec.choose_spec

private abbrev euclidean : EuclideanDomain R where
  toCommRing := inferInstance
  toNontrivial := inferInstance
  quotient x y := (division x y).1
  quotient_zero x := by simp [division]
  remainder x y := (division x y).2
  quotient_mul_add_remainder_eq x y := by
    by_cases hy : y = 0
    · simp [hy, division]
    · exact (division_spec x y hy).1
  r x y := radixDegree x < radixDegree y
  r_wellFounded := (measure radixDegree).wf
  remainder_lt x y hy := (division_spec x y hy).2
  mul_left_not_lt x y hy := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (radixDegree_le_of_dvd (mul_ne_zero hx hy) (dvd_mul_right x y)).not_gt

private def evaluate (t : K) : R →+* K :=
  IsLocalization.Away.lift (g := evalRingHom t) inverted (by
    change IsUnit (inverted.eval t)
    rw [inverted_eval]
    exact isUnit_one)

private lemma evaluate_loc (t : K) (p : P) : evaluate t (loc p) = p.eval t := by
  simp [evaluate, loc]

private lemma evaluate_unit (t : K) {x : R} (hx : IsUnit x) : evaluate t x = 1 :=
  (zero_or_one _).resolve_left (hx.map (evaluate t)).ne_zero

end OMA.Mo279592

open OMA.Mo279592 in
theorem OMA.solution : type_of% @OMA.S_mo_279592.main := by
  let a := loc X
  have ha0 : evaluate 0 a = 0 := by simp [a, evaluate_loc]
  have ha1 : evaluate 1 a = 1 := by simp [a, evaluate_loc]
  refine ⟨R, euclidean, radixDegree, fun _ _ => Iff.rfl, a, B, ?_, ?_, B_ne_zero, B_nonunit, ?_⟩
  · intro h
    exact one_ne_zero (ha1.symm.trans ((congrArg (evaluate 1) h).trans (map_zero _)))
  · intro h
    exact zero_ne_one (ha0.symm.trans (evaluate_unit 0 h))
  rintro ⟨n, digits, hdeg, ha⟩
  have hdigit (i : Fin (n + 1)) : evaluate 0 (digits i) = evaluate 1 (digits i) := by
    have h := hdeg i
    rw [radixDegree_base] at h
    rcases radixDegree_lt_two.mp h with h | h
    · simp [h]
    · rw [evaluate_unit 0 h, evaluate_unit 1 h]
  have hbase : evaluate 0 B = evaluate 1 B := by rw [evaluate_loc, evaluate_loc, base_eval, base_eval]
  have he : evaluate 0 a = evaluate 1 a := by
    rw [ha, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change evaluate 0 (digits i * B ^ (i : ℕ)) = evaluate 1 (digits i * B ^ (i : ℕ))
    simp only [map_mul, map_pow, hdigit i, hbase]
  exact zero_ne_one (ha0.symm.trans (he.trans ha1))
