import OMAStatements.S_mo_295608

namespace OMA.Mo295608

open MeasureTheory Set Real Filter OMA.S_mo_295608
open scoped BigOperators ENNReal

noncomputable section

private def ratio (t : ℝ) : ℝ := t / (exp t - 1)
private def logarithm (t : ℝ) : ℝ := log ((exp t - 1) / t)
private def kernel (q t : ℝ) : ℝ := exp (-(q * t))

private lemma exp_sub_pos {t : ℝ} (ht : 0 < t) : 0 < exp t - 1 := by
  linarith [Real.add_one_le_exp t]

private lemma ratio_bounds {t : ℝ} (ht : 0 < t) : 0 < ratio t ∧ ratio t ≤ 1 :=
  ⟨div_pos ht (exp_sub_pos ht),
    (div_le_iff₀ (exp_sub_pos ht)).2 (by linarith [Real.add_one_le_exp t])⟩

private lemma log_bounds {t : ℝ} (ht : 0 < t) : 0 ≤ logarithm t ∧ logarithm t ≤ t := by
  have ha : 1 ≤ (exp t - 1) / t := (le_div_iff₀ ht).2 (by linarith [Real.add_one_le_exp t])
  have hb : (exp t - 1) / t ≤ exp t := by
    apply (div_le_iff₀ ht).2
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (exp_nonneg t)
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  exact ⟨log_nonneg ha, by
    simpa only [logarithm, log_exp] using log_le_log (zero_lt_one.trans_le ha) hb⟩

private lemma integrable_gamma {q a : ℝ} (hq : 0 < q) (ha : -1 < a) :
    IntegrableOn (fun t => t ^ a * kernel q t) (Ioi 0) := by
  simpa [kernel, mul_comm, mul_left_comm] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha zero_lt_one hq)

private lemma integral_gamma {q a : ℝ} (hq : 0 < q) (ha : -1 < a) :
    (∫ t : ℝ in Ioi 0, t ^ a * kernel q t) = Gamma (a + 1) / q ^ (a + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := a + 1) (by linarith) hq
  rwa [add_sub_cancel_right, one_div, inv_rpow hq.le, ← div_eq_inv_mul] at h

private lemma integral_moment {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ n * kernel q t) = (n.factorial : ℝ) / q ^ (n + 1) := by
  have hn : (-1 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have he : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_cast
  have h := integral_gamma hq hn
  rw [Gamma_nat_eq_factorial] at h
  simpa only [he, rpow_natCast] using h

private lemma integrable_log {q : ℝ} (hq : 0 < q) (n : ℕ) :
    IntegrableOn (fun t => logarithm t ^ n * kernel q t) (Ioi 0) := by
  have h := integrable_gamma hq (show (-1 : ℝ) < (n : ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [rpow_natCast] at h
  refine h.mono' (by unfold logarithm kernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hb := log_bounds ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hb.1 n) (show 0 ≤ kernel q t from exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 _) (exp_nonneg _)

private lemma laplace_bound {q : ℝ} (hq : 0 < q) (n : ℕ) :
    0 ≤ laplacePower n q ∧ laplacePower n q ≤ (q⁻¹) ^ n := by
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hi := integrable_log hq n
  have hg := integrable_gamma hq (show (-1 : ℝ) < (n : ℝ) from lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simp only [rpow_natCast] at hg
  have hb (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      0 ≤ logarithm t ^ n * kernel q t ∧ logarithm t ^ n * kernel q t ≤ t ^ n * kernel q t :=
    ⟨mul_nonneg (pow_nonneg (log_bounds ht).1 _) (exp_nonneg _),
     mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_bounds ht).1 (log_bounds ht).2 _)
       (exp_nonneg _)⟩
  have h₀ : 0 ≤ ∫ t : ℝ in Ioi 0, logarithm t ^ n * kernel q t := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hb t ht).1)
  have hc := integral_mono_ae hi hg (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact (hb t ht).2)
  rw [integral_moment hq n] at hc
  have he : laplacePower n q =
      q / n.factorial * (∫ t : ℝ in Ioi 0, logarithm t ^ n * kernel q t) := by
    change q / n.factorial * (∫ t : ℝ in Ioi 0, kernel q t * logarithm t ^ n) = _
    simp_rw [mul_comm (kernel q _)]
  rw [he]
  have hqf : 0 ≤ q / (n.factorial : ℝ) := by positivity
  refine ⟨mul_nonneg hqf h₀, (mul_le_mul_of_nonneg_left hc hqf).trans_eq ?_⟩
  rw [pow_succ, inv_pow]
  field_simp [hq.ne', hn.ne']

private lemma integrateSeries {ι : Type*} [Countable ι]
    {f bound : ι → ℝ → ℝ} {F B : ℝ → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (f i) (volume.restrict (Ioi 0)))
    (hi : IntegrableOn B (Ioi 0))
    (hb : ∀ t > 0, HasSum (fun i => bound i t) (B t))
    (hf : ∀ t > 0, HasSum (fun i => f i t) (F t))
    (hn : ∀ i t, 0 < t → ‖f i t‖ ≤ bound i t) :
    HasSum (fun i => ∫ t : ℝ in Ioi 0, f i t) (∫ t : ℝ in Ioi 0, F t) := by
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  refine hasSum_integral_of_dominated_convergence bound hm ?_ ?_ ?_ ?_
  · intro i
    filter_upwards [hae] with t ht using hn i t ht
  · filter_upwards [hae] with t ht using (hb t ht).summable
  · apply hi.congr
    filter_upwards [hae] with t ht using (hb t ht).tsum_eq.symm
  · filter_upwards [hae] with t ht using hf t ht

private lemma integratePositive {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ} {F : ℝ → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (f i) (volume.restrict (Ioi 0)))
    (hi : IntegrableOn F (Ioi 0))
    (hf : ∀ t > 0, HasSum (fun i => f i t) (F t))
    (hn : ∀ i t, 0 < t → 0 ≤ f i t) :
    HasSum (fun i => ∫ t : ℝ in Ioi 0, f i t) (∫ t : ℝ in Ioi 0, F t) :=
  integrateSeries hm hi hf hf (fun i t ht => by rw [Real.norm_eq_abs, abs_of_nonneg (hn i t ht)])

private lemma hasSum_fin_power {a : ℕ → ℝ} {A : ℝ} (ha : HasSum a A) (hn : ∀ i, 0 ≤ a i)
    (n : ℕ) : HasSum (fun m : Fin n → ℕ => ∏ i, a (m i)) (A ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℕ) 0
    apply e.hasSum_iff.mp
    have hpos (m : Fin n → ℕ) : 0 ≤ ∏ i, a (m i) := Finset.prod_nonneg (fun _ _ => hn _)
    have hs := ha.summable.mul_of_nonneg ih.summable hn hpos
    have he := hs.tsum_prod' (fun k => (ih.mul_left (a k)).summable)
    have hv (k : ℕ) : (∑' m : Fin n → ℕ, a k * ∏ i, a (m i)) = a k * A ^ n :=
      (ih.mul_left (a k)).tsum_eq
    simp_rw [hv] at he
    rw [(ha.mul_right (A ^ n)).tsum_eq, ← pow_succ'] at he
    refine (hs.hasSum_iff.mpr he).congr_fun ?_
    intro p
    simp [e, Fin.prod_univ_succ]

private lemma kernel_integrable {q : ℝ} (hq : 0 < q) :
    IntegrableOn (kernel q) (Ioi 0) := by
  simpa only [rpow_zero, one_mul] using integrable_gamma hq (a := 0) (by norm_num)

private lemma integrable_bounded {f : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ t > 0, 0 ≤ f t ∧ f t ≤ kernel q t) :
    IntegrableOn f (Ioi 0) := by
  refine (kernel_integrable hq).mono' hf ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hb t ht).1] using (hb t ht).2

private lemma exp_sub_mul_exp_neg (t : ℝ) :
    (exp t - 1) * exp (-t) = 1 - exp (-t) := by
  rw [sub_mul, ← exp_add, add_neg_cancel, exp_zero, one_mul]

private lemma exp_neg_lt_one {t : ℝ} (ht : 0 < t) : exp (-t) < 1 := by
  rw [← exp_zero]
  exact exp_lt_exp.mpr (neg_lt_zero.mpr ht)

private lemma ratio_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => t * exp (-(((m : ℝ) + 1) * t))) (ratio t) := by
  have he := hasSum_geometric_of_norm_lt_one (show ‖exp (-t)‖ < 1 by
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using exp_neg_lt_one ht)
  have heq : t * exp (-t) * (1 - exp (-t))⁻¹ = ratio t := by
    rw [← exp_sub_mul_exp_neg, ratio]
    field_simp [exp_ne_zero, (exp_sub_pos ht).ne']
  rw [← heq]
  refine (he.mul_left (t * exp (-t))).congr_fun fun m => ?_
  rw [← Real.exp_nat_mul, mul_assoc, ← exp_add]
  congr 2
  ring

private lemma ratio_moment_integrable {q : ℝ} (hq : 0 < q) (k : ℕ) :
    IntegrableOn (fun t => ratio t ^ k * kernel q t) (Ioi 0) :=
    integrable_bounded hq (by unfold ratio kernel; fun_prop) fun t ht => by
      have h := ratio_bounds ht
      exact ⟨mul_nonneg (pow_nonneg h.1.le _) (exp_nonneg _),
        mul_le_of_le_one_left (exp_nonneg _) (pow_le_one₀ h.1.le h.2)⟩

private lemma barnes_series {q : ℝ} (hq : 0 < q) (k : ℕ) :
    HasSum (barnesTerm q k) (∫ t : ℝ in Ioi 0, ratio t ^ k * kernel q t) := by
  let a (m : Fin k → ℕ) : ℝ := q + k + ∑ i, (m i : ℝ)
  let f (m : Fin k → ℕ) (t : ℝ) := t ^ k * kernel (a m) t
  have hpos (m : Fin k → ℕ) : 0 < a m := by
    dsimp [a]
    positivity
  have hi : IntegrableOn (fun t => ratio t ^ k * kernel q t) (Ioi 0) :=
    ratio_moment_integrable hq k
  have hs : HasSum (fun m => ∫ t : ℝ in Ioi 0, f m t)
      (∫ t : ℝ in Ioi 0, ratio t ^ k * kernel q t) := by
    refine integratePositive (fun m => by unfold f kernel; fun_prop) hi ?_ ?_
    · intro t ht
      have h := hasSum_fin_power (ratio_series ht)
        (fun m => mul_nonneg ht.le (exp_nonneg _)) k
      refine (h.mul_right (kernel q t)).congr_fun fun m => ?_
      dsimp [f, a, kernel]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, mul_assoc, ← exp_add]
      congr 2
      simp only [Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro m t ht
      exact mul_nonneg (pow_nonneg ht.le _) (exp_nonneg _)
  exact hs.congr_fun fun m => (integral_moment (hpos m) k).symm

private lemma difference_integral {q : ℝ} (hq : 0 < q) (j : ℕ) :
    difference q j = ∫ t : ℝ in Ioi 0, (1 - ratio t) ^ j * kernel q t := by
  have hbin (t : ℝ) : (1 - ratio t) ^ j =
      ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * j.choose k * ratio t ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp only [one_pow, mul_one, neg_eq_neg_one_mul (ratio t), mul_pow]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold difference barnesMoment
  simp_rw [(barnes_series hq _).tsum_eq, ← integral_const_mul]
  rw [← integral_finsetSum]
  · simp_rw [hbin, Finset.sum_mul, mul_assoc]
  · intro k _
    exact (ratio_moment_integrable hq k).const_mul _

private lemma logarithm_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1)⁻¹ * (1 - ratio t) ^ (m + 1)) (logarithm t) := by
  have h := ratio_bounds ht
  have habs : |1 - ratio t| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]
  have hs := hasSum_pow_div_log_of_abs_lt_one habs
  have he : -log (1 - (1 - ratio t)) = logarithm t := by
    rw [show 1 - (1 - ratio t) = ratio t by ring, ← log_inv, ratio, inv_div]
    rfl
  rw [he] at hs
  simpa only [div_eq_inv_mul] using hs

private lemma answer_series {q : ℝ} (hq : 0 < q) (n : ℕ) :
    HasSum (answerTerm n q) (laplacePower n q) := by
  let f (m : Fin n → ℕ) (t : ℝ) :=
    (q / n.factorial * ∏ i, ((m i : ℝ) + 1)⁻¹) *
      ((1 - ratio t) ^ (∑ i, (m i + 1)) * kernel q t)
  let G (t : ℝ) := q / n.factorial * (logarithm t ^ n * kernel q t)
  have hs : HasSum (fun m => ∫ t : ℝ in Ioi 0, f m t) (∫ t : ℝ in Ioi 0, G t) := by
    refine integratePositive (fun m => by unfold f ratio kernel; fun_prop)
      ((integrable_log hq n).const_mul _) ?_ ?_
    · intro t ht
      have hr := ratio_bounds ht
      have h := hasSum_fin_power (logarithm_series ht)
        (fun m => mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hr.2) _)) n
      refine ((h.mul_right (kernel q t)).mul_left (q / n.factorial : ℝ)).congr_fun fun m => ?_
      simp only [f, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
    · intro m t ht
      exact mul_nonneg (by positivity) (mul_nonneg
        (pow_nonneg (sub_nonneg.mpr (ratio_bounds ht).2) _) (exp_nonneg _))
  have he : (∫ t : ℝ in Ioi 0, G t) = laplacePower n q := by
    unfold G laplacePower logarithm kernel
    rw [integral_const_mul]
    simp_rw [mul_comm (log _ ^ n)]
  rw [he] at hs
  refine hs.congr_fun fun m => ?_
  simp only [f, integral_const_mul, answerTerm, difference_integral hq]

private def coefficient (b : ℝ) (k : ℕ) : ℝ := Ring.choose (b + k - 1) k

private lemma coefficient_nonneg {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : 0 ≤ coefficient b k := by
  have hp (n : ℕ) : 0 ≤ (ascPochhammer ℕ n).smeval b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
        Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C]
      exact mul_nonneg ih (by simpa using add_nonneg hb (Nat.cast_nonneg n))
  unfold coefficient
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer]
  rw [show b + (k : ℝ) - 1 - k + 1 = b by ring, smul_eq_mul]
  exact mul_nonneg (by positivity) (hp k)

private lemma ratio_rpow {b t : ℝ} (ht : 0 < t) :
    ratio t ^ b = exp (-b * logarithm t) := by
  have hlog : log (ratio t) = -logarithm t := by
    rw [logarithm, ← log_inv, ratio, inv_div]
  rw [rpow_def_of_pos (ratio_bounds ht).1, hlog]
  congr 1
  ring

private lemma lerch_pointwise (q b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => coefficient b k * (t ^ b * kernel (q + b + k) t))
      (kernel q t * exp (-b * logarithm t)) := by
  have ht' : exp (-t) ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, abs_of_pos (exp_pos _)] using exp_neg_lt_one ht
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero b).hasSum ht'
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  have hv : t ^ b * kernel (q + b) t * (1 / (1 - exp (-t)) ^ b) =
      kernel q t * exp (-b * logarithm t) := by
    have hexp : kernel b t = exp (-t) ^ b := by
      rw [rpow_def_of_pos (exp_pos _), log_exp, kernel]
      congr 1
      ring
    have hr : (t * exp (-t)) / (1 - exp (-t)) = ratio t := by
      rw [← exp_sub_mul_exp_neg, ratio]
      field_simp [exp_ne_zero, (exp_sub_pos ht).ne']
    have hk : kernel (q + b) t = kernel q t * kernel b t := by
      simp only [kernel, ← exp_add]
      congr 1
      ring
    rw [hk, hexp, ← ratio_rpow ht, ← hr, div_rpow (mul_nonneg ht.le (exp_nonneg _))
      (sub_nonneg.mpr (exp_neg_lt_one ht).le), mul_rpow ht.le (exp_nonneg _)]
    ring
  rw [← hv]
  refine (h.mul_left (t ^ b * kernel (q + b) t)).congr_fun fun k => ?_
  unfold coefficient kernel
  rw [← Real.exp_nat_mul]
  have hk : exp (-((q + b + k) * t)) = exp (-((q + b) * t)) * exp ((k : ℝ) * -t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hk]
  ring

private lemma lerch_integral {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    Summable (lerchTerm q b) ∧ generator q b =
      q * ∫ t : ℝ in Ioi 0, kernel q t * exp (-b * logarithm t) := by
  have hGamma : 0 < Gamma (b + 1) := Gamma_pos_of_pos (by linarith)
  have hi : IntegrableOn (fun t => kernel q t * exp (-b * logarithm t)) (Ioi 0) :=
    integrable_bounded hq (by unfold kernel logarithm; fun_prop) fun t ht =>
      ⟨mul_nonneg (exp_nonneg _) (exp_nonneg _),
        mul_le_of_le_one_right (exp_nonneg _)
          (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (log_bounds ht).1))⟩
  have hs := integratePositive
    (f := fun k t => coefficient b k * (t ^ b * kernel (q + b + k) t))
    (fun k => by unfold kernel; fun_prop) hi (fun _ ht => lerch_pointwise q b ht)
    (fun k t ht => mul_nonneg (coefficient_nonneg hb k)
      (mul_nonneg (rpow_nonneg ht.le _) (exp_nonneg _)))
  have he (k : ℕ) :
      (∫ t : ℝ in Ioi 0, coefficient b k * (t ^ b * kernel (q + b + k) t)) =
        Gamma (b + 1) * lerchTerm q b k := by
    rw [integral_const_mul, integral_gamma (by positivity) (by linarith)]
    unfold coefficient lerchTerm
    ring
  simp_rw [he] at hs
  have hm := hs.mul_left ((Gamma (b + 1))⁻¹)
  simp_rw [← mul_assoc, inv_mul_cancel₀ hGamma.ne', one_mul] at hm
  refine ⟨hm.summable, ?_⟩
  rw [generator, hm.tsum_eq]
  rw [mul_assoc, ← mul_assoc (Gamma (b + 1)), mul_inv_cancel₀ hGamma.ne', one_mul]

private lemma exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma exponential_integral {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hbq : b < q) :
    HasSum (fun n => (-b) ^ n * laplacePower n q) (generator q b) := by
  let f (z : ℝ) (n : ℕ) (t : ℝ) := q * kernel q t * ((z * logarithm t) ^ n / n.factorial)
  let G (z : ℝ) (t : ℝ) := q * (kernel q t * exp (z * logarithm t))
  have hi : IntegrableOn (G b) (Ioi 0) := by
    apply ((kernel_integrable (q := q - b) (sub_pos.mpr hbq)).const_mul q).mono'
    · unfold G kernel logarithm
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h := mul_le_mul_of_nonneg_left (log_bounds ht).2 hb
      unfold G kernel
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h])) hq.le
  have hsum (z t : ℝ) : HasSum (fun n => f z n t) (G z t) := by
    simpa only [f, G, mul_assoc] using (exp_series (z * logarithm t)).mul_left (q * kernel q t)
  have hs := integrateSeries (f := f (-b)) (bound := f b)
    (fun n => by unfold f kernel logarithm; fun_prop) hi
    (fun t _ => hsum b t) (fun t _ => hsum (-b) t) (fun n t ht => by
      have hL := (log_bounds ht).1
      simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_nonneg hq.le, abs_of_nonneg hb, abs_of_nonneg hL,
        abs_of_nonneg (show 0 ≤ kernel q t from exp_nonneg _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), le_refl])
  have he (n : ℕ) : (∫ t : ℝ in Ioi 0, f (-b) n t) =
      (-b) ^ n * laplacePower n q := by
    have hw (t : ℝ) : f (-b) n t =
        ((-b) ^ n * (q / n.factorial)) * (kernel q t * logarithm t ^ n) := by
      dsimp [f]
      rw [mul_pow]
      ring
    simp_rw [hw, integral_const_mul]
    rw [laplacePower, mul_assoc]
    rfl
  simp_rw [he, G, integral_const_mul] at hs
  simpa only [(lerch_integral hq hb).2] using hs

private lemma analytic_generator {q : ℝ} (hq : 0 < q) :
    AnalyticWithinAt ℝ (generator q) (Ico 0 q) 0 ∧
    ∀ n : ℕ, iteratedDerivWithin n (generator q) (Ico 0 q) 0 =
      (-1 : ℝ) ^ n * n.factorial * laplacePower n q := by
  let c (n : ℕ) := (-1 : ℝ) ^ n * laplacePower n q
  let p := FormalMultilinearSeries.ofScalars ℝ c
  let r : NNReal := ⟨q / 2, by positivity⟩
  have hr : (0 : ℝ≥0∞) < r := by
    apply ENNReal.coe_pos.mpr
    change (0 : ℝ) < q / 2
    positivity
  have hradius : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    apply Summable.of_nonneg_of_le (f := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    · intro n
      positivity
    · intro n
      have h := laplace_bound hq n
      have hnorm : ‖p n‖ = laplacePower n q := by
        simp [p, c, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg h.1]
      rw [hnorm]
      change laplacePower n q * (q / 2) ^ n ≤ _
      calc
        _ ≤ q⁻¹ ^ n * (q / 2) ^ n := mul_le_mul_of_nonneg_right h.2 (by positivity)
        _ = _ := by
          rw [← mul_pow, show q⁻¹ * (q / 2) = 1 / 2 by field_simp [hq.ne']]
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hp := p.hasFPowerSeriesOnBall (hr.trans_le hradius)
  have he : EqOn (generator q) p.sum (Ico 0 q) := by
    intro b hb
    symm
    change (∑' n, p n (fun _ => b)) = _
    apply HasSum.tsum_eq
    refine (exponential_integral hq hb.1 hb.2).congr_fun fun n => ?_
    simp only [p, c, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [show -b = (-1 : ℝ) * b by ring, mul_pow]
    ring
  have hz : (0 : ℝ) ∈ Ico 0 q := ⟨le_rfl, hq⟩
  constructor
  · have hw : HasFPowerSeriesWithinOnBall p.sum p (Ico 0 q) 0 p.radius :=
      hp.hasFPowerSeriesWithinOnBall
    refine (hw.congr' ?_).analyticWithinAt
    intro x hx
    exact he (by simpa [hz] using hx.1)
  · intro n
    rw [iteratedDerivWithin_congr he hz,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico 0 q) hp.analyticAt.contDiffAt hz]
    have h := hp.factorial_smul (1 : ℝ) n
    rw [iteratedDeriv_eq_iteratedFDeriv]
    rw [← h]
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      nsmul_eq_mul, c]
    ring

end
end OMA.Mo295608

open OMA.S_mo_295608 OMA.Mo295608

theorem OMA.solution : type_of% @OMA.S_mo_295608.main := by
  intro q hq
  obtain ⟨ha, hd⟩ := analytic_generator hq
  refine ⟨fun k => (barnes_series hq k).summable, fun n => answer_series hq n,
    fun b hb hbq => ⟨(lerch_integral hq hb).1, exponential_integral hq hb hbq⟩, ha, hd, ?_, ?_⟩
  · have h : (-1 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hd 2, h]
    ring
  · have h : (-1 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) = -6 := by norm_num [Nat.factorial]
    rw [hd 3, h]
    ring
