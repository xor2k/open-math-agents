import OMAStatements.S_mo_143589

open Set Filter Polynomial ProbabilityTheory MeasureTheory
open scoped Topology BigOperators

namespace OMA.Mo143589

open OMA.S_mo_143589

private noncomputable def binPoly (n r : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (r + 1), bernsteinPolynomial ℝ n i

private lemma bin_eval (n r : ℕ) (p : ℝ) :
    (binPoly n r).eval p = binomialCDF n r p := by
  simp [binPoly, binomialCDF, bernsteinPolynomial, eval_finsetSum]

private lemma bin_derivative (n r : ℕ) :
    (binPoly n r).derivative = -(n : ℝ[X]) * bernsteinPolynomial ℝ (n - 1) r := by
  induction r with
  | zero => simpa [binPoly] using bernsteinPolynomial.derivative_zero (R := ℝ) n
  | succ r ih =>
    rw [show binPoly n (r + 1) = binPoly n r + bernsteinPolynomial ℝ n (r + 1) by
      exact Finset.sum_range_succ _ _, Polynomial.derivative_add, ih,
      bernsteinPolynomial.derivative_succ]
    ring

private lemma bin_cont (n r : ℕ) : Continuous (binomialCDF n r) := by
  simpa only [bin_eval] using (binPoly n r).continuous

private lemma bin_strict {n r : ℕ} (h : r < n) :
    StrictAntiOn (binomialCDF n r) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) (bin_cont _ _).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  have hd := (binPoly n r).hasDerivAt p
  simp only [bin_derivative, eval_mul, eval_neg, eval_natCast, bernsteinPolynomial,
    eval_pow, eval_X, eval_sub, eval_one] at hd
  rw [show binomialCDF n r = fun x => (binPoly n r).eval x by
    funext; rw [bin_eval], hd.deriv]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < (n - 1).choose r := by
    exact_mod_cast Nat.choose_pos (show r ≤ n - 1 by omega)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hn)
    (mul_pos (mul_pos hc (pow_pos hp.1 _)) (pow_pos (sub_pos.mpr hp.2) _))

private lemma bin_self (n : ℕ) (p : ℝ) : binomialCDF n n p = 1 := by
  rw [← bin_eval, binPoly, bernsteinPolynomial.sum, eval_one]

private lemma pois_lt_one {a : ℝ} (ha : 0 < a) (r : ℕ) : poissonCDF a r < 1 := by
  have hs : ∑ j ∈ Finset.range (r + 1), a ^ j / (j.factorial : ℝ) < Real.exp a := by
    have H := (Real.summable_pow_div_factorial a).sum_le_tsum (Finset.range (r + 2))
      (fun j _ => by positivity)
    rw [show (∑' j : ℕ, a ^ j / (j.factorial : ℝ)) = Real.exp a by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], Finset.sum_range_succ] at H
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) H
  unfold poissonCDF
  calc
    _ < Real.exp (-a) * Real.exp a := mul_lt_mul_of_pos_left hs (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

private noncomputable def binLeft (a d : ℝ) (n : ℕ) : ℝ :=
  a / ((n : ℝ) + d)

private noncomputable def binRight (a d : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)

private lemma bin_interval {a d p : ℝ} {n : ℕ} (ha : 0 < a) :
    (p ∈ Ioo (0 : ℝ) 1 ∧ ⌈a / p - d⌉ = (n : ℤ)) ↔
      a < (n : ℝ) + d ∧ p ∈ Ico (binLeft a d n) (binRight a d n) := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rintro ⟨⟨hp0, hp1⟩, hlo, hhi⟩
    have hpa : a < a / p := (lt_div_iff₀ hp0).2 (by nlinarith)
    have hden : 0 < (n : ℝ) + d := by linarith
    refine ⟨by linarith, (div_le_iff₀ hden).2 ?_, ?_⟩
    · have h := (div_le_iff₀ hp0).1 (show a / p ≤ (n : ℝ) + d by linarith)
      linarith
    · unfold binRight
      split_ifs with h
      · exact hp1
      · have hd : 0 < (n : ℝ) + d - 1 := by linarith
        apply (lt_div_iff₀ hd).2
        have h := (lt_div_iff₀ hp0).1 (show (n : ℝ) + d - 1 < a / p by linarith)
        linarith
  · rintro ⟨hn, hleft, hright⟩
    have hd : 0 < (n : ℝ) + d := ha.trans hn
    have hp0 : 0 < p := (div_pos ha hd).trans_le hleft
    have hp1 : p < 1 := by
      apply lt_of_lt_of_le hright
      unfold binRight
      split_ifs with h
      · exact le_rfl
      · exact (div_le_iff₀ (by linarith)).2 (by linarith)
    refine ⟨⟨hp0, hp1⟩, ?_, ?_⟩
    · have H : (n : ℝ) + d - 1 < a / p := by
        unfold binRight at hright
        split_ifs at hright with h
        · exact h.trans_lt ((lt_div_iff₀ hp0).2 (by nlinarith))
        · have hh := (lt_div_iff₀ (show 0 < (n : ℝ) + d - 1 by linarith)).1 hright
          exact (lt_div_iff₀ hp0).2 (by linarith)
      linarith
    · have H := (div_le_iff₀ hd).1 hleft
      have := (div_le_iff₀ hp0).2 (show a ≤ ((n : ℝ) + d) * p by linarith)
      linarith

private lemma bin_endpoints {a d : ℝ} {n : ℕ} (ha : 0 < a) (hn : a < (n : ℝ) + d) :
    0 < binLeft a d n ∧ binLeft a d n < binRight a d n ∧ binRight a d n ≤ 1 := by
  have hd : 0 < (n : ℝ) + d := ha.trans hn
  refine ⟨div_pos ha hd, ?_, ?_⟩
  · unfold binLeft binRight
    split_ifs with h
    · exact (div_lt_one hd).2 hn
    · exact div_lt_div_of_pos_left ha (by linarith) (by linarith)
  · unfold binRight
    split_ifs with h
    · exact le_rfl
    · exact (div_le_one (by linarith)).2 (by linarith)

private lemma bin_comparisons (r : ℕ) (a d : ℝ) (ha : 0 < a) :
    ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) →
        binomialCDF n r p < poissonCDF a r) ↔
      ∀ n ≥ r, a < (n : ℝ) + d → binomialCDF n r (binLeft a d n) < poissonCDF a r) ∧
    ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) →
        poissonCDF a r < binomialCDF n r p) ↔
      ∀ n ≥ r, a < (n : ℝ) + d → poissonCDF a r ≤ binomialCDF n r (binRight a d n)) := by
  constructor
  · constructor
    · intro h n hnr hn
      obtain ⟨_, hlr, _⟩ := bin_endpoints ha hn
      obtain ⟨hp, hc⟩ := (bin_interval ha).2 ⟨hn, le_rfl, hlr⟩
      exact h n hnr _ hp hc
    · intro h n hnr p hp hc
      obtain ⟨hn, hleft, hright⟩ := (bin_interval ha).1 ⟨hp, hc⟩
      obtain ⟨hl, hlr, hr⟩ := bin_endpoints ha hn
      apply lt_of_le_of_lt _ (h n hnr hn)
      rcases eq_or_lt_of_le hnr with heq | hlt
      · subst n
        simp only [bin_self, le_refl]
      · exact (bin_strict hlt).antitoneOn ⟨hl.le, hlr.le.trans hr⟩ ⟨hp.1.le, hp.2.le⟩ hleft
  · constructor
    · intro h n hnr hn
      obtain ⟨_, hlr, _⟩ := bin_endpoints ha hn
      apply (isClosed_le continuous_const (bin_cont n r)).closure_subset_iff.mpr ?_
        (show binRight a d n ∈ closure (Ico (binLeft a d n) (binRight a d n)) by
          rw [closure_Ico hlr.ne]; exact ⟨hlr.le, le_rfl⟩)
      intro p hp
      obtain ⟨hp', hc⟩ := (bin_interval ha).2 ⟨hn, hp⟩
      exact (h n hnr p hp' hc).le
    · intro h n hnr p hp hc
      obtain ⟨hn, _, hright⟩ := (bin_interval ha).1 ⟨hp, hc⟩
      obtain ⟨hl, hlr, hr⟩ := bin_endpoints ha hn
      rcases eq_or_lt_of_le hnr with heq | hlt
      · subst n
        rw [bin_self]
        exact pois_lt_one ha r
      · exact (h n hnr hn).trans_lt ((bin_strict hlt) ⟨hp.1.le, hp.2.le⟩
          ⟨(hl.trans hlr).le, hr⟩ hright)

private noncomputable def rise (v : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (v + i)

private noncomputable def betaCoef (v : ℝ) (k : ℕ) : ℝ :=
  rise v k / (k.factorial : ℝ)

private lemma rise_succ (v : ℝ) (k : ℕ) :
    rise v (k + 1) = rise v k * (v + k) :=
  Finset.prod_range_succ _ _

private lemma beta_coef_succ (v : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * betaCoef v (k + 1) = (v + k) * betaCoef v k := by
  rw [betaCoef, rise_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, betaCoef]
  have hk : (0 : ℝ) < k.factorial := by positivity
  have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  field_simp

private lemma gamma_rise {v : ℝ} (hv : 0 < v) (k : ℕ) :
    Real.Gamma (v + (k : ℝ)) = rise v k * Real.Gamma v := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, rise_succ]
    ring

private lemma beta_normalization {v : ℝ} (hv : 0 < v) (k : ℕ) :
    1 / beta ((k : ℝ) + 1) v = (v + k) * betaCoef v k := by
  rw [beta, Real.Gamma_nat_eq_factorial, show (k : ℝ) + 1 + v = v + ((k + 1 : ℕ) : ℝ) by
    push_cast; ring, gamma_rise hv (k + 1), rise_succ, betaCoef]
  have hg := Real.Gamma_pos_of_pos hv
  have hk : (0 : ℝ) < k.factorial := by positivity
  have h : Real.Gamma (v + ((k + 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [gamma_rise hv (k + 1), rise_succ] at h
  field_simp

private noncomputable def betaTail (k : ℕ) (v x : ℝ) : ℝ :=
  (1 - x) ^ v * ∑ j ∈ Finset.range (k + 1), betaCoef v j * x ^ j

private lemma beta_tail_zero (k : ℕ) (v : ℝ) : betaTail k v 0 = 1 := by
  simp [betaTail, betaCoef, rise, zero_pow_eq]

private lemma beta_tail_deriv (k : ℕ) (v : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (betaTail k v) (-((v + k) * betaCoef v k * x ^ k * (1 - x) ^ (v - 1))) x := by
  have hw : HasDerivAt (fun y : ℝ => (1 - y) ^ v)
      (-(v * (1 - x) ^ (v - 1))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := v) (Or.inl (sub_pos.mpr hx).ne')).comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
  induction k with
  | zero =>
    have he : betaTail 0 v = fun y => (1 - y) ^ v := by funext y; simp [betaTail, betaCoef, rise]
    rw [he]
    simpa [betaCoef, rise] using hw
  | succ k ih =>
    have hp := ((hasDerivAt_pow (k + 1) x).const_mul (betaCoef v (k + 1)))
    rw [show betaTail (k + 1) v = fun y =>
      betaTail k v y + (1 - y) ^ v * (betaCoef v (k + 1) * y ^ (k + 1)) by
      funext y
      simp only [betaTail, Finset.sum_range_succ (n := k + 1), mul_add]]
    refine (ih.add (hw.mul hp)).congr_deriv ?_
    have he : (1 - x) ^ v = (1 - x) ^ (v - 1) * (1 - x) := by
      conv_lhs => rw [show v = v - 1 + 1 by ring]
      rw [Real.rpow_add (sub_pos.mpr hx), Real.rpow_one]
    dsimp
    push_cast
    rw [he, pow_succ]
    have hc := beta_coef_succ v k
    linear_combination ((1 - x) ^ (v - 1) * x ^ k) * hc

private lemma beta_integral (k : ℕ) {v p : ℝ} (hv : 0 < v) (hp : 0 < p) (hp1 : p < 1) :
    (∫ x in 0..p, betaPDFReal ((k + 1 : ℕ) : ℝ) v x) = 1 - betaTail k v p := by
  let f : ℝ → ℝ := fun x => (v + k) * betaCoef v k * x ^ k * (1 - x) ^ (v - 1)
  have he : (∫ x in 0..p, betaPDFReal ((k + 1 : ℕ) : ℝ) v x) = ∫ x in 0..p, f x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hp.le
    intro x hx
    rw [betaPDFReal, if_pos ⟨hx.1, hx.2.trans hp1⟩, Nat.cast_succ, beta_normalization hv,
      add_sub_cancel_right, Real.rpow_natCast]
  rw [he]
  have hint : IntervalIntegrable f volume 0 p := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.le]
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hconst : ContinuousAt (fun _ : ℝ => (v + (k : ℝ)) * betaCoef v k) x := continuousAt_const
    apply (hconst.mul (continuous_id.pow k).continuousAt).mul
    exact (continuous_const.sub continuous_id).continuousAt.rpow_const
      (Or.inl (sub_pos.mpr (hx.2.trans_lt hp1)).ne')
  have HH : ∀ x ∈ uIcc 0 p, HasDerivAt (fun y => -betaTail k v y) (f x) x := by
    rw [uIcc_of_le hp.le]
    intro x hx
    simpa [f, Pi.neg_def] using (beta_tail_deriv k v (hx.2.trans_lt hp1)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HH hint, beta_tail_zero]
  ring

private lemma pois_zero (k : ℕ) : poissonCDF 0 k = 1 := by
  unfold poissonCDF
  rw [neg_zero, Real.exp_zero, one_mul, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma pois_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun a => poissonCDF a k) (-(Real.exp (-x) * (x ^ k / (k.factorial : ℝ)))) x := by
  have hw : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg' x).exp
  induction k with
  | zero => simpa [poissonCDF] using hw
  | succ k ih =>
    have hp := (hasDerivAt_pow (k + 1) x).div_const (((k + 1).factorial : ℕ) : ℝ)
    rw [show (fun a => poissonCDF a (k + 1)) = fun y =>
      poissonCDF y k + Real.exp (-y) * (y ^ (k + 1) / ((k + 1).factorial : ℝ)) by
      funext y
      simp only [poissonCDF, Finset.sum_range_succ (n := k + 1), mul_add]]
    refine (ih.add (hw.mul hp)).congr_deriv ?_
    have hk : (0 : ℝ) < k.factorial := by positivity
    have hc : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
    field_simp
    ring

private lemma gamma_integral (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ x in 0..a, gammaPDFReal ((k + 1 : ℕ) : ℝ) 1 x) = 1 - poissonCDF a k := by
  let f : ℝ → ℝ := fun x => Real.exp (-x) * (x ^ k / (k.factorial : ℝ))
  have he : (∫ x in 0..a, gammaPDFReal ((k + 1 : ℕ) : ℝ) 1 x) = ∫ x in 0..a, f x := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    intro x hx
    rw [gammaPDFReal, if_pos hx.1.le, Nat.cast_succ, Real.Gamma_nat_eq_factorial,
      add_sub_cancel_right, Real.rpow_natCast, Real.one_rpow, one_mul]
    dsimp [f]
    ring
  rw [he]
  have hint : IntervalIntegrable f volume 0 a :=
    (show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _
  have HH : ∀ x ∈ uIcc 0 a, HasDerivAt (fun y => -poissonCDF y k) (f x) x := by
    intro x _
    simpa [f, Pi.neg_def] using (pois_deriv k x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HH hint, pois_zero]
  ring

private noncomputable def tail (r : ℕ) (a b p : ℝ) : ℝ :=
  (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p

private noncomputable def tailLimit (r : ℕ) (a b : ℝ) : ℝ :=
  Real.exp (-a) * (tailPoly r a b).eval 0

private noncomputable def upper (a b : ℝ) : ℝ := min 1 (a / b)

private lemma upper_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < upper a b :=
  lt_min zero_lt_one (div_pos ha hb)

private lemma domain_lt_one {a b p : ℝ} (hp : p ∈ Ioo 0 (upper a b)) : p < 1 :=
  hp.2.trans_le (min_le_left _ _)

private lemma domain_shape_pos {a b p : ℝ} (hb : 0 < b) (hp : p ∈ Ioo 0 (upper a b)) :
    0 < a / p - b := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hp.1).2
  have H := (lt_div_iff₀ hb).1 (hp.2.trans_le (min_le_right _ _))
  linarith

private lemma tail_eval (r : ℕ) (a b p : ℝ) :
    (tailPoly r a b).eval p =
      ∑ j ∈ Finset.range r, (1 / (j.factorial : ℝ)) *
        ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) := by
  simp [tailPoly, eval_finsetSum, eval_prod]

private lemma tail_eval_zero (r : ℕ) (a b : ℝ) :
    (tailPoly r a b).eval 0 = ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  simp [tail_eval, div_eq_mul_inv, mul_comm]

private lemma tail_eval_shape (r : ℕ) (a b : ℝ) {p : ℝ} (hp : p ≠ 0) :
    (tailPoly r a b).eval p =
      ∑ j ∈ Finset.range r, betaCoef (a / p - b) j * p ^ j := by
  rw [tail_eval]
  apply Finset.sum_congr rfl
  intro j _
  unfold betaCoef rise
  have H : ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) =
      (∏ i ∈ Finset.range j, (a / p - b + i)) * p ^ j := by
    have hc : (∏ _i ∈ Finset.range j, p) = p ^ j := by simp
    rw [← hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp
    ring
  rw [H]
  ring

private lemma tail_poly_pos {r : ℕ} (hr : 0 < r) {a b p : ℝ}
    (hb : 0 < b) (hp : p ∈ Ioo 0 (upper a b)) : 0 < (tailPoly r a b).eval p := by
  rw [tail_eval_shape _ _ _ hp.1.ne']
  have hv := domain_shape_pos hb hp
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg _ (pow_nonneg hp.1.le _)
    unfold betaCoef rise
    exact div_nonneg (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
  · refine ⟨0, Finset.mem_range.mpr hr, ?_⟩
    simp [betaCoef, rise]

private lemma tailLimit_bounds {r : ℕ} (hr : 0 < r) {a b : ℝ} (ha : 0 < a) :
    0 < tailLimit r a b ∧ tailLimit r a b < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [tailLimit, tail_eval_zero, ← poissonCDF]
  refine ⟨mul_pos (Real.exp_pos _) ?_, pois_lt_one ha k⟩
  apply Finset.sum_pos'
  · intro j _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

private lemma difference_eq {r : ℕ} (hr : 0 < r) {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Ioo 0 (upper a b)) :
    integralDifference r a b p = tailLimit r a b - tail r a b p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [integralDifference, beta_integral k (domain_shape_pos hb hp) hp.1 (domain_lt_one hp),
    gamma_integral k ha, tail, tail_eval_shape _ _ _ hp.1.ne', tailLimit, tail_eval_zero]
  unfold betaTail poissonCDF
  ring

private lemma eval_boundary {r : ℕ} (hr : 0 < r) {a b p : ℝ} (hab : a = b * p) :
    (tailPoly r a b).eval p = 1 := by
  rw [tail_eval, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hj0))
      (show a + (((0 : ℕ) : ℝ) - b) * p = 0 by push_cast; rw [hab]; ring), mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr hr)).elim

private lemma log_one_sub_deriv {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun p : ℝ => Real.log (1 - p)) (-(1 - x)⁻¹) x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_log (sub_pos.mpr hx).ne').comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))

private lemma tail_zero_tendsto (r : ℕ) (a b : ℝ) :
    Tendsto (tail r a b) (𝓝[>] 0) (𝓝 (tailLimit r a b)) := by
  have hd : HasDerivAt (fun p : ℝ => Real.log (1 - p)) (-1) 0 := by
    simpa using log_one_sub_deriv (x := 0) zero_lt_one
  have hs : Tendsto (fun p : ℝ => Real.log (1 - p) / p) (𝓝[>] 0) (𝓝 (-1)) := by
    have H := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have he : slope (fun p : ℝ => Real.log (1 - p)) 0 = fun p => Real.log (1 - p) / p := by
      funext p
      rw [slope_def_field]
      simp
    rwa [he] at H
  have hl : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using hd.continuousAt.continuousWithinAt (s := Ioi 0)
  have ht := (hs.const_mul a).sub (hl.const_mul b)
  unfold tail tailLimit
  apply Tendsto.mul _ (tailPoly r a b).continuous.continuousWithinAt
  simp only [mul_neg, mul_one, mul_zero, sub_zero] at ht
  apply ht.rexp.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  rw [Real.rpow_def_of_pos (sub_pos.mpr hp.2)]
  ring

private lemma tail_lower_upper_tendsto {r : ℕ} (hr : 0 < r) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (tail r a b) (𝓝[<] (upper a b)) (𝓝 (if b < a then 0 else 1)) := by
  unfold tail
  have hbaseC : Continuous (fun p : ℝ => 1 - p) := by fun_prop
  by_cases hab : b < a
  · have hu : upper a b = 1 := min_eq_left ((le_div_iff₀ hb).2 (by linarith))
    rw [if_pos hab, hu]
    have hbase : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝 0) := by
      simpa [ContinuousWithinAt] using hbaseC.continuousWithinAt (x := 1) (s := Iio 1)
    have hpower : Tendsto (fun p : ℝ => a / p - b) (𝓝[<] 1) (𝓝 (a - b)) := by
      have hh : ContinuousAt (fun p : ℝ => a / p - b) 1 :=
        (continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_const
      simpa [ContinuousWithinAt] using hh.continuousWithinAt (s := Iio 1)
    have H := (hbase.rpow hpower (Or.inr (sub_pos.mpr hab))).mul
      ((tailPoly r a b).continuous.continuousWithinAt (x := 1) (s := Iio 1))
    simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using H
  · rw [if_neg hab]
    rcases (le_of_not_gt hab).lt_or_eq with hlt | heq
    · have hq : a / b < 1 := (div_lt_one hb).2 hlt
      have hp : 0 < a / b := div_pos ha hb
      rw [show upper a b = a / b from min_eq_right hq.le]
      have hbase : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (a / b)) (𝓝 (1 - a / b)) :=
        (continuous_const.sub continuous_id).continuousWithinAt
      have hh : ContinuousAt (fun p : ℝ => a / p - b) (a / b) :=
        (continuousAt_const.div continuousAt_id hp.ne').sub continuousAt_const
      have hpower : Tendsto (fun p : ℝ => a / p - b) (𝓝[<] (a / b)) (𝓝 0) := by
        have h : a / (a / b) - b = 0 := by field_simp; ring
        rw [← h]
        exact hh.continuousWithinAt
      have H := (hbase.rpow hpower (Or.inl (sub_pos.mpr hq).ne')).mul
        ((tailPoly r a b).continuous.continuousWithinAt (x := a / b) (s := Iio (a / b)))
      have he : a = b * (a / b) := by field_simp
      simpa [eval_boundary hr he] using H
    · subst b
      rw [show upper a a = 1 by simp [upper, ha.ne']]
      have hbase : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.2
        refine ⟨?_, ?_⟩
        · simpa [ContinuousWithinAt] using hbaseC.continuousWithinAt (x := 1) (s := Iio 1)
        · exact eventually_mem_nhdsWithin.mono fun p hp =>
          (show 0 < 1 - p from sub_pos.mpr hp)
      have hl := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hbase
      have hh : Tendsto (fun p : ℝ => a / p) (𝓝[<] 1) (𝓝 a) := by
        have H : ContinuousAt (fun p : ℝ => a / p) 1 :=
          continuousAt_const.div continuousAt_id one_ne_zero
        simpa [ContinuousWithinAt] using H.continuousWithinAt (s := Iio 1)
      have ht : Tendsto (fun p : ℝ => (1 - p) ^ (a / p - a)) (𝓝[<] 1) (𝓝 1) := by
        have H := (hh.mul hl).rexp
        simp only [mul_zero, Real.exp_zero] at H
        apply H.congr'
        filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with p hp
        rw [Real.rpow_def_of_pos (sub_pos.mpr hp.2)]
        simp only [Function.comp_apply, Real.rpow_one]
        congr 1
        field_simp [hp.1.ne']
      have H := ht.mul ((tailPoly r a a).continuous.continuousWithinAt (x := 1) (s := Iio 1))
      simpa [eval_boundary hr (show a = a * 1 by ring)] using H

private noncomputable def criticalExpr (Q : ℝ[X]) (a b p : ℝ) : ℝ :=
  p ^ 2 * Q.derivative.eval p / Q.eval p - a * Real.log (1 - p) +
    (b * p ^ 2 - a * p) / (1 - p)

private lemma tail_deriv {r : ℕ} (hr : 0 < r) {a b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Ioo 0 (upper a b)) :
    HasDerivAt (tail r a b)
      (tail r a b p / p ^ 2 * criticalExpr (tailPoly r a b) a b p) p := by
  have hp1 := domain_lt_one hp
  have hbase := sub_pos.mpr hp1
  have hq := tail_poly_pos hr hb hp
  have hx : HasDerivAt (fun x : ℝ => a / x - b) (-(a / p ^ 2)) p := by
    simpa [div_eq_mul_inv, mul_neg] using
      ((hasDerivAt_inv hp.1.ne').const_mul a).sub_const b
  have hw := (hx.mul (log_one_sub_deriv hp1)).exp
  have H := hw.mul ((tailPoly r a b).hasDerivAt p)
  apply (H.congr_of_eventuallyEq ?_).congr_deriv
  · unfold tail criticalExpr
    rw [Real.rpow_def_of_pos hbase]
    simp only [Pi.mul_apply]
    rw [mul_comm (Real.log (1 - p)) (a / p - b)]
    field_simp [hq.ne', hp.1.ne', hbase.ne']
    <;> ring
  · filter_upwards [gt_mem_nhds hp1] with x hx
    simp [tail, Real.rpow_def_of_pos (sub_pos.mpr hx), mul_comm]

private lemma tail_deriv_zero {r : ℕ} (hr : 0 < r) {a b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Ioo 0 (upper a b)) :
    deriv (tail r a b) p = 0 ↔ p ∈ criticalPoints (tailPoly r a b) a b := by
  rw [(tail_deriv hr hb hp).deriv]
  have ht : 0 < tail r a b p :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr (domain_lt_one hp)) _) (tail_poly_pos hr hb hp)
  constructor
  · intro h
    exact ⟨hp, (mul_eq_zero.mp h).resolve_left (div_pos ht (pow_pos hp.1 _)).ne'⟩
  · rintro ⟨_, h⟩
    change criticalExpr _ _ _ _ = 0 at h
    rw [h, mul_zero]

private lemma strict_below_of_stationary {u l v : ℝ} {f : ℝ → ℝ}
    (hu : 0 < u) (hf : DifferentiableOn ℝ f (Ioo 0 u))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 l)) (h1 : Tendsto f (𝓝[<] u) (𝓝 v))
    (hv : v < l) (hc : ∀ x ∈ Ioo 0 u, deriv f x = 0 → f x < l) :
    ∀ x ∈ Ioo 0 u, f x < l := by
  let g := extendFrom (Ioo 0 u) f
  have hg : ContinuousOn g (Icc 0 u) :=
    continuousOn_Icc_extendFrom_Ioo hf.continuousOn h0 h1
  have he : ∀ x ∈ Ioo 0 u, g x = f x := extendFrom_extends hf.continuousOn
  have hg0 : g 0 = l := by
    apply extendFrom_eq
    · rw [closure_Ioo hu.ne]
      exact ⟨le_rfl, hu.le⟩
    · rwa [nhdsWithin_Ioo_eq_nhdsGT hu]
  have hg1 : g u = v := by
    apply extendFrom_eq
    · rw [closure_Ioo hu.ne]
      exact ⟨hu.le, le_rfl⟩
    · rwa [nhdsWithin_Ioo_eq_nhdsLT hu]
  intro x hx
  by_contra! hbad
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, ⟨hx.1.le, hx.2.le⟩⟩ hg
  have hyx : f x ≤ g y := by simpa only [he x hx] using
    (show g x ≤ g y from hmax ⟨hx.1.le, hx.2.le⟩)
  have hyu : y ≠ u := by
    intro hyu
    rw [hyu, hg1] at hyx
    exact (not_lt_of_ge (hbad.trans hyx)) hv
  have hyn : ∃ t ∈ Ioo 0 u, IsMaxOn g (Icc 0 u) t := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with h | h | h
    · subst y
      have hyx' : g 0 ≤ g x := by rw [he x hx, hg0]; exact hbad
      exact ⟨x, hx, fun z hz => (hmax hz).trans hyx'⟩
    · exact (hyu h).elim
    · exact ⟨y, h, hmax⟩
  obtain ⟨t, ht, hm⟩ := hyn
  have hfg : f =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz using (he z hz).symm
  have hlocal := hm.isLocalMax (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have hdt : HasDerivAt g (deriv f t) t :=
    ((hf.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt).congr_of_eventuallyEq hfg.symm
  have hct := hc t ht (hlocal.hasDerivAt_eq_zero hdt)
  have htx : f x ≤ f t := by simpa only [he x hx, he t ht] using
    (show g x ≤ g t from hm ⟨hx.1.le, hx.2.le⟩)
  exact (not_lt_of_ge (hbad.trans htx)) hct

private lemma beta_comparisons {r : ℕ} (hr : 0 < r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((∀ p ∈ Ioo 0 (upper a b), 0 < integralDifference r a b p) ↔
      b < a ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b, tail r a b p < tailLimit r a b) ∧
    ((∀ p ∈ Ioo 0 (upper a b), integralDifference r a b p < 0) ↔
      a ≤ b ∧ ∀ p ∈ criticalPoints (tailPoly r a b) a b, tailLimit r a b < tail r a b p) := by
  let u := upper a b
  let f := tail r a b
  let l := tailLimit r a b
  let v : ℝ := if b < a then 0 else 1
  have hu : 0 < u := upper_pos ha hb
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 l) := tail_zero_tendsto r a b
  have h1 : Tendsto f (𝓝[<] u) (𝓝 v) := tail_lower_upper_tendsto hr ha hb
  have h1' : Tendsto f (𝓝[Ioo 0 u] u) (𝓝 v) := by rwa [nhdsWithin_Ioo_eq_nhdsLT hu]
  have hbnd : 0 < l ∧ l < 1 := tailLimit_bounds hr ha
  have hf : DifferentiableOn ℝ f (Ioo 0 u) :=
    fun p hp => (tail_deriv hr hb hp).differentiableAt.differentiableWithinAt
  have ht (p : ℝ) (hp : p ∈ Ioo 0 u) : integralDifference r a b p = l - f p :=
    difference_eq hr ha hb hp
  have hc (p : ℝ) (hp : p ∈ Ioo 0 u) :
      deriv f p = 0 ↔ p ∈ criticalPoints (tailPoly r a b) a b := tail_deriv_zero hr hb hp
  have := right_nhdsWithin_Ioo_neBot hu
  constructor
  · constructor
    · intro h
      have hl (p : ℝ) (hp : p ∈ Ioo 0 u) : f p < l := by
        have hh := h p hp
        rw [ht p hp] at hh
        exact sub_pos.mp hh
      refine ⟨?_, fun p hp => hl p hp.1⟩
      by_contra hn
      have hv : v ≤ l := le_of_tendsto h1' (eventually_mem_nhdsWithin.mono fun p hp => (hl p hp).le)
      exact (not_le_of_gt hbnd.2) (by simpa [v, hn] using hv)
    · rintro ⟨hab, h⟩ p hp
      rw [ht p hp, sub_pos]
      have hv : v < l := by simpa [v, hab] using hbnd.1
      exact strict_below_of_stationary hu hf h0 h1 hv (fun q hq hq' => h q ((hc q hq).1 hq')) p hp
  · constructor
    · intro h
      have hl (p : ℝ) (hp : p ∈ Ioo 0 u) : l < f p := by
        have hh := h p hp
        rw [ht p hp] at hh
        exact sub_neg.mp hh
      refine ⟨?_, fun p hp => hl p hp.1⟩
      apply le_of_not_gt
      intro hn
      have hv : l ≤ v := ge_of_tendsto h1' (eventually_mem_nhdsWithin.mono fun p hp => (hl p hp).le)
      exact (not_le_of_gt hbnd.1) (by simpa [v, hn] using hv)
    · rintro ⟨hab, h⟩ p hp
      rw [ht p hp, sub_neg]
      have hv : l < v := by simpa [v, not_lt_of_ge hab] using hbnd.2
      have hs := strict_below_of_stationary hu hf.neg h0.neg h1.neg (neg_lt_neg hv)
        (fun q hq hq' => by
          have hh := (hc q hq).1 (by simpa [deriv.neg] using hq')
          exact neg_lt_neg (h q hh)) p hp
      exact neg_lt_neg_iff.mp hs

/-- If two zeros enclose a root of a fixed nonzero polynomial, the zeros are
distinguished by the subset of polynomial roots to their left. -/
private lemma finite_of_interleaved {S : Set ℝ} (P : ℝ[X]) (hP : P ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ z ∈ Ioo x y, P.eval z = 0) : S.Finite := by
  classical
  let roots := P.roots.toFinset
  let leftRoots (x : ℝ) := roots.filter (· < x)
  have hfinite : (leftRoots '' S).Finite :=
    roots.powerset.finite_toSet.subset (by
      rintro s ⟨x, _, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  apply hfinite.of_finite_image
  intro x hx y hy he
  have H (s t : ℝ) (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) (heq : leftRoots s = leftRoots t) :
      False := by
    obtain ⟨z, hz, hz0⟩ := h s hs t ht hst
    have hzR : z ∈ roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).2 hz0)
    have hzt : z ∈ leftRoots t := Finset.mem_filter.mpr ⟨hzR, hz.2⟩
    rw [← heq] at hzt
    exact (not_lt_of_gt hz.1) (Finset.mem_filter.mp hzt).2
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact (H x y hx hy hxy he).elim
  · exact hxy
  · exact (H y x hy hx hxy he.symm).elim

private lemma log_deriv_factor (R : ℝ[X]) (m : ℕ) {x : ℝ} (hx : x < 1)
    (hR : R.eval x ≠ 0) :
    let Q := (X - C 1) ^ m * R
    Q.derivative.eval x / Q.eval x = (m : ℝ) / (x - 1) + R.derivative.eval x / R.eval x := by
  dsimp
  have hx' : x - 1 ≠ 0 := (sub_neg.mpr hx).ne
  have he (y : ℝ) : (((X - C 1) ^ m : ℝ[X]) * R).eval y = (y - 1) ^ m * R.eval y := by
    simp
  have hd : HasDerivAt (fun y : ℝ => y - 1) 1 x :=
    (hasDerivAt_id x).sub_const 1
  have hl : logDeriv (fun y : ℝ => y - 1) x = 1 / (x - 1) := by
    rw [logDeriv_apply, hd.deriv]
  calc
    _ = logDeriv (fun y => (((X - C 1) ^ m : ℝ[X]) * R).eval y) x := by
      rw [logDeriv_apply, Polynomial.deriv]
    _ = _ := by
      simp_rw [he]
      rw [logDeriv_mul (f := fun y : ℝ => (y - 1) ^ m) (g := fun y => R.eval y)
        x (pow_ne_zero m hx') hR (hd.differentiableAt.pow m) R.differentiableAt,
        logDeriv_fun_pow (f := fun y : ℝ => y - 1) hd.differentiableAt, hl, mul_one_div,
        logDeriv_apply, Polynomial.deriv]

private lemma critical_finite (Q : ℝ[X]) {a b : ℝ} (ha : 0 < a) (hQ : Q ≠ 0)
    (hq : ∀ x ∈ Ioo 0 (upper a b), Q.eval x ≠ 0) :
    (criticalPoints Q a b).Finite := by
  classical
  obtain ⟨R, hQR, hR1⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 1
  let m := Q.rootMultiplicity 1
  have hfac : Q = (X - C 1) ^ m * R := hQR
  have hRne : R.eval 1 ≠ 0 := by
    intro h
    exact hR1 (dvd_iff_isRoot.mpr h)
  have hR (x : ℝ) (hx : x ∈ Ioo 0 (upper a b)) : R.eval x ≠ 0 := by
    intro he
    apply hq x hx
    rw [hfac, eval_mul, he, mul_zero]
  let c : ℝ := b - (m : ℝ)
  let k : ℝ := c - a
  let P : ℝ[X] := X ^ 2 * R.derivative
  let A : ℝ[X] := P.derivative * R - P * R.derivative - C c * R ^ 2
  let N : ℝ[X] := A * (1 - X) ^ 2 + C k * R ^ 2 + C a * (1 - X) * R ^ 2
  let G (x : ℝ) := P.eval x / R.eval x + (k / (1 - x) + a - c * (x + 1)) -
    a * Real.log (1 - x)
  have he (x : ℝ) (hx : x ∈ Ioo 0 (upper a b)) :
      criticalExpr Q a b x = G x := by
    have hx1 := domain_lt_one hx
    have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    have h2 : x - 1 ≠ 0 := (sub_neg.mpr hx1).ne
    unfold criticalExpr G
    rw [mul_div_assoc, show Q.derivative.eval x / Q.eval x =
      (m : ℝ) / (x - 1) + R.derivative.eval x / R.eval x by
      rw [hfac]
      exact log_deriv_factor R m hx1 (hR x hx)]
    simp only [P, eval_mul, eval_pow, eval_X, c, k]
    field_simp [h1, h2, hR x hx]
    ring
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (upper a b)) :
      HasDerivAt G (N.eval x / ((R.eval x) ^ 2 * (1 - x) ^ 2)) x := by
    have hx1 := domain_lt_one hx
    have hbase : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    have hh := (P.hasDerivAt x).div (R.hasDerivAt x) (hR x hx)
    have hb' : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hk := ((hasDerivAt_const x k).div hb' hbase).add_const a
    have hc := (((hasDerivAt_id x).add_const 1).const_mul c)
    have hl := (log_one_sub_deriv hx1).const_mul a
    refine (hh.add (hk.sub hc) |>.sub hl).congr_deriv ?_
    simp only [N, A, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C]
    field_simp [hbase, hR x hx]
    ring
  have hN : N ≠ 0 := by
    intro hZ
    by_cases hk : k = 0
    · have hD : N.derivative.eval 1 = -a * R.eval 1 ^ 2 := by
        simp [N, hk, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sq,
          Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_one,
          Polynomial.derivative_X, eval_add, eval_sub, eval_mul, eval_pow]
      rw [hZ, Polynomial.derivative_zero, eval_zero] at hD
      have hh := mul_ne_zero (neg_ne_zero.mpr ha.ne') (pow_ne_zero 2 hRne)
      exact hh hD.symm
    · have hE : N.eval 1 = k * R.eval 1 ^ 2 := by simp [N, eval_add, eval_mul, eval_pow, eval_sub]
      rw [hZ, eval_zero] at hE
      exact (mul_ne_zero hk (pow_ne_zero 2 hRne)) hE.symm
  apply finite_of_interleaved N hN
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Ioo 0 (upper a b) := fun z hz =>
    ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩
  have hG : ContinuousOn G (Icc x y) :=
    fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
  have hx0 : G x = 0 := (he x hx.1).symm.trans hx.2
  have hy0 : G y = 0 := (he y hy.1).symm.trans hy.2
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero hxy hG (hx0.trans hy0.symm)
  refine ⟨z, hz, ?_⟩
  have hzD := hsub (Ioo_subset_Icc_self hz)
  rw [(hd z hzD).deriv] at hz'
  exact (div_eq_zero_iff.mp hz').resolve_right (mul_ne_zero (pow_ne_zero _ (hR z hzD))
    (pow_ne_zero _ (sub_pos.mpr (domain_lt_one hzD)).ne'))

end OMA.Mo143589

theorem OMA.solution : type_of% @OMA.S_mo_143589.main := by
  constructor
  · intro r a b hr ha hb
    open OMA.Mo143589 in
      have hq : ∀ x ∈ Ioo 0 (upper a b), (OMA.S_mo_143589.tailPoly r a b).eval x ≠ 0 :=
        fun x hx => (tail_poly_pos hr hb hx).ne'
      have hn : OMA.S_mo_143589.tailPoly r a b ≠ 0 := by
        intro he
        have hu := upper_pos ha hb
        have hmid : upper a b / 2 ∈ Ioo 0 (upper a b) := ⟨by linarith, by linarith⟩
        exact hq _ hmid (by rw [he, eval_zero])
      exact ⟨critical_finite _ ha hn hq, beta_comparisons hr ha hb⟩
  · exact OMA.Mo143589.bin_comparisons
