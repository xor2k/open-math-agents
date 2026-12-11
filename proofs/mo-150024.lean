import OMAStatements.S_mo_150024

open MeasureTheory Set OMA.S_mo_150024
open scoped BigOperators

namespace OMA.Mo150024Helper

private lemma weight_pos (x t : ℝ) : 0 < weight x t :=
  Real.exp_pos _

private lemma weight_zero (x : ℝ) : weight x 0 = 1 := by
  simp [weight]

private lemma weight_le_one (x t : ℝ) (hx : 0 ≤ x) : weight x t ≤ 1 := by
  unfold weight
  rw [Real.exp_le_one_iff]
  have hsq : 0 ≤ Real.sinh (t / 2) ^ 2 := sq_nonneg _
  nlinarith

private lemma weight_antitone {x s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hst : s ≤ t) :
    weight x t ≤ weight x s := by
  unfold weight
  apply Real.exp_le_exp.mpr
  have hs0 : 0 ≤ Real.sinh (s / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsh : Real.sinh (s / 2) ≤ Real.sinh (t / 2) := Real.sinh_le_sinh.mpr (by linarith)
  have hsq : Real.sinh (s / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 :=
    sq_le_sq' (by linarith) hsh
  nlinarith

private lemma exp_neg_cosh_eq (x t : ℝ) :
    Real.exp (-x * Real.cosh t) = Real.exp (-x) * weight x t := by
  have hcosh : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    have h1 : Real.cosh t = Real.cosh (2 * (t / 2)) := by ring_nf
    rw [h1, Real.cosh_two_mul, ← Real.cosh_sq_sub_sinh_sq (t / 2)]
    ring
  have hexp : -x * Real.cosh t = -x + -(2 * x) * Real.sinh (t / 2) ^ 2 := by
    linear_combination -x * hcosh
  rw [hexp, Real.exp_add]
  rfl

private lemma weight_le_tail {x R t : ℝ} (hx : 0 < x) (hR : 0 ≤ R) (hRt : R ≤ t) :
    weight x t ≤ (weight (x / 2) R * Real.exp (1 / 4)) * Real.exp (-(Real.sqrt x / 2) * t) := by
  have ht : 0 ≤ t := hR.trans hRt
  have hsh_nonneg : 0 ≤ Real.sinh (R / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsh_mono : Real.sinh (R / 2) ≤ Real.sinh (t / 2) := Real.sinh_le_sinh.mpr (by linarith)
  have hsq_mono : Real.sinh (R / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 :=
    sq_le_sq' (by linarith) hsh_mono
  have hquad : 0 ≤ (Real.sqrt x * Real.sinh (t / 2) - 1 / 2) ^ 2 := sq_nonneg _
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hlin : t / 2 ≤ Real.sinh (t / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmul : Real.sqrt x * (t / 2) ≤ Real.sqrt x * Real.sinh (t / 2) :=
    mul_le_mul_of_nonneg_left hlin hsqrt_nonneg
  have h1 : x * Real.sinh (t / 2) ^ 2 = (Real.sqrt x * Real.sinh (t / 2)) ^ 2 := by
    rw [mul_pow, hsqx]
  have hbound : -x * Real.sinh (t / 2) ^ 2 ≤ 1 / 4 + -(Real.sqrt x / 2) * t := by
    nlinarith [hquad, h1, hmul]
  have harg : -(2 * x) * Real.sinh (t / 2) ^ 2 ≤
      (-(2 * (x / 2)) * Real.sinh (R / 2) ^ 2 + 1 / 4) + -(Real.sqrt x / 2) * t := by
    nlinarith [hsq_mono, hbound]
  calc
    weight x t = Real.exp (-(2 * x) * Real.sinh (t / 2) ^ 2) := rfl
    _ ≤ Real.exp ((-(2 * (x / 2)) * Real.sinh (R / 2) ^ 2 + 1 / 4) + -(Real.sqrt x / 2) * t) :=
      Real.exp_le_exp.mpr harg
    _ = (weight (x / 2) R * Real.exp (1 / 4)) * Real.exp (-(Real.sqrt x / 2) * t) := by
      simp only [weight, Real.exp_add]

private lemma integrableOn_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-c * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := c)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos hc
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, Real.rpow_one]

private lemma integral_pow_mul_exp_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-c * t) = (k.factorial : ℝ) / c ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := c) (by positivity) hc
  have hsub : (k : ℝ) + 1 - 1 = k := by ring
  have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
  rw [hsub, Real.Gamma_nat_eq_factorial] at h
  simp only [hcast, Real.rpow_natCast, one_div, inv_pow] at h
  simpa only [div_eq_mul_inv, mul_comm, neg_mul, mul_neg] using h

private lemma integrableOn_pow_mul_weight {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioi 0) := by
  have hc : 0 < Real.sqrt x / 2 := by positivity
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (1 / 4) * (t ^ k * Real.exp (-(Real.sqrt x / 2) * t))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg hc k).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul (Continuous.comp Real.continuous_exp
      (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hw : weight x t ≤ Real.exp (1 / 4) * Real.exp (-(Real.sqrt x / 2) * t) := by
      simpa [weight_zero] using weight_le_tail hx le_rfl ht0
    have hnn : 0 ≤ t ^ k * weight x t := mul_nonneg (pow_nonneg ht0 k) (weight_pos x t).le
    rw [Real.norm_of_nonneg hnn]
    calc
      t ^ k * weight x t ≤ t ^ k * (Real.exp (1 / 4) * Real.exp (-(Real.sqrt x / 2) * t)) :=
        mul_le_mul_of_nonneg_left hw (pow_nonneg ht0 k)
      _ = Real.exp (1 / 4) * (t ^ k * Real.exp (-(Real.sqrt x / 2) * t)) := by ring

private lemma besselRatio_eq (x : ℝ) :
    besselRatio x =
      (∫ t in Ioi (0 : ℝ), t ^ 2 * weight x t) / (∫ t in Ioi (0 : ℝ), weight x t) := by
  unfold besselRatio
  have h1 : (fun t : ℝ => t ^ 2 * Real.exp (-x * Real.cosh t)) =
      fun t : ℝ => Real.exp (-x) * (t ^ 2 * weight x t) := by
    ext t
    rw [exp_neg_cosh_eq]
    ring
  have h0 : (fun t : ℝ => Real.exp (-x * Real.cosh t)) =
      fun t : ℝ => Real.exp (-x) * weight x t := by
    ext t
    exact exp_neg_cosh_eq x t
  rw [h1, h0, integral_const_mul, integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_ne_zero (-x))]

private lemma tail_integral_le {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) (k : ℕ) :
    ∫ t in Ioi R, t ^ k * weight x t ≤ tailBound k x R := by
  have hc : 0 < Real.sqrt x / 2 := by positivity
  set C := weight (x / 2) R * Real.exp (1 / 4)
  have hC : 0 ≤ C := mul_nonneg (weight_pos _ _).le (Real.exp_pos _).le
  have hint_w : IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioi R) :=
    (integrableOn_pow_mul_weight hx k).mono_set (Ioi_subset_Ioi hR)
  have hint_e : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(Real.sqrt x / 2) * t)) (Ioi R) :=
    (integrableOn_pow_mul_exp_neg hc k).mono_set (Ioi_subset_Ioi hR)
  have hle1 : ∫ t in Ioi R, t ^ k * weight x t ≤
      ∫ t in Ioi R, C * (t ^ k * Real.exp (-(Real.sqrt x / 2) * t)) := by
    refine setIntegral_mono_on hint_w (hint_e.const_mul C) measurableSet_Ioi fun t ht => ?_
    have hRt : R ≤ t := le_of_lt ht
    have ht0 : 0 ≤ t := hR.trans hRt
    calc
      t ^ k * weight x t ≤ t ^ k * (C * Real.exp (-(Real.sqrt x / 2) * t)) :=
        mul_le_mul_of_nonneg_left (weight_le_tail hx hR hRt) (pow_nonneg ht0 k)
      _ = C * (t ^ k * Real.exp (-(Real.sqrt x / 2) * t)) := by ring
  have hle2 : ∫ t in Ioi R, t ^ k * Real.exp (-(Real.sqrt x / 2) * t) ≤
      ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(Real.sqrt x / 2) * t) := by
    refine setIntegral_mono_set (integrableOn_pow_mul_exp_neg hc k) ?_
      (Filter.Eventually.of_forall (Ioi_subset_Ioi hR))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) k) (Real.exp_pos _).le
  calc
    ∫ t in Ioi R, t ^ k * weight x t
        ≤ ∫ t in Ioi R, C * (t ^ k * Real.exp (-(Real.sqrt x / 2) * t)) := hle1
    _ = C * ∫ t in Ioi R, t ^ k * Real.exp (-(Real.sqrt x / 2) * t) := integral_const_mul _ _
    _ ≤ C * ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(Real.sqrt x / 2) * t) :=
        mul_le_mul_of_nonneg_left hle2 hC
    _ = tailBound k x R := by
        rw [integral_pow_mul_exp_neg hc k]
        rfl

private lemma integral_Ioi_split {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * weight x t =
      (∫ t in (0 : ℝ)..R, t ^ k * weight x t) + ∫ t in Ioi R, t ^ k * weight x t := by
  have hint := integrableOn_pow_mul_weight hx k
  have h1 : IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioc 0 R) :=
    hint.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn (fun t : ℝ => t ^ k * weight x t) (Ioi R) :=
    hint.mono_set (Ioi_subset_Ioi hR)
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2
  rw [Ioc_union_Ioi_eq_Ioi hR] at hu
  rw [hu, intervalIntegral.integral_of_le hR]

private lemma meshMoment0_pos {x h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    0 < meshMoment 0 x h n := by
  unfold meshMoment
  apply mul_pos hh
  apply Finset.sum_pos
  · intro j _
    simp [weight_pos]
  · exact Finset.nonempty_range_iff.mpr hn.ne'

private lemma meshMoment2_div_le {x h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    0 ≤ meshMoment 2 x h n / meshMoment 0 x h n ∧
      meshMoment 2 x h n / meshMoment 0 x h n ≤ (h * (n : ℝ)) ^ 2 := by
  have hD : 0 < meshMoment 0 x h n := meshMoment0_pos hh hn
  have hN0 : 0 ≤ meshMoment 2 x h n := by
    unfold meshMoment
    apply mul_nonneg hh.le
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (sq_nonneg _) (weight_pos _ _).le
  have hNR : meshMoment 2 x h n ≤ (h * (n : ℝ)) ^ 2 * meshMoment 0 x h n := by
    unfold meshMoment
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjn : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hle : (h * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (h * (n : ℝ)) ^ 2 := by
      have h0 : 0 ≤ h * ((j + 1 : ℕ) : ℝ) := by positivity
      have hle := mul_le_mul_of_nonneg_left hjn hh.le
      exact sq_le_sq' ((neg_nonpos.mpr (h0.trans hle)).trans h0) hle
    simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hle (weight_pos _ _).le
  exact ⟨div_nonneg hN0 hD.le, (div_le_iff₀ hD).mpr hNR⟩

private lemma meshMoment0_bound {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (n : ℕ) :
    0 ≤ (∫ t in (0 : ℝ)..(h * (n : ℝ)), weight x t) - meshMoment 0 x h n ∧
      (∫ t in (0 : ℝ)..(h * (n : ℝ)), weight x t) - meshMoment 0 x h n ≤ h := by
  let a : ℕ → ℝ := fun j => h * (j : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = h * (n : ℝ) := rfl
  have hcont : Continuous (fun t : ℝ => weight x t) :=
    Continuous.comp Real.continuous_exp (by fun_prop)
  have hsplit : ∫ t in (0 : ℝ)..(h * (n : ℝ)), weight x t =
      ∑ j ∈ Finset.range n, ∫ t in (a j)..(a (j + 1)), weight x t := by
    rw [← ha0, ← han, intervalIntegral.sum_integral_adjacent_intervals]
    intro j _
    exact hcont.intervalIntegrable _ _
  have hsub : ∀ j, a j ≤ a (j + 1) ∧ a (j + 1) - a j = h := fun j => by
    have : a (j + 1) = a j + h := by simp [a]; ring
    exact ⟨by linarith, by linarith⟩
  have hcell : ∀ j,
      h * weight x (a (j + 1)) ≤ ∫ t in (a j)..(a (j + 1)), weight x t ∧
        ∫ t in (a j)..(a (j + 1)), weight x t ≤ h * weight x (a j) := by
    intro j
    obtain ⟨hle, hdiff⟩ := hsub j
    have ha_nn : 0 ≤ a j := by simp [a]; positivity
    have hlow : ∫ t in (a j)..(a (j + 1)), weight x (a (j + 1)) ≤
        ∫ t in (a j)..(a (j + 1)), weight x t := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (hcont.intervalIntegrable _ _) fun t ht => ?_
      exact weight_antitone hx.le (ha_nn.trans ht.1) ht.2
    have hhigh : ∫ t in (a j)..(a (j + 1)), weight x t ≤
        ∫ t in (a j)..(a (j + 1)), weight x (a j) := by
      refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => ?_
      exact weight_antitone hx.le ha_nn ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  have hmesh : meshMoment 0 x h n = ∑ j ∈ Finset.range n, h * weight x (a (j + 1)) := by
    unfold meshMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a]
  rw [hsplit, hmesh, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro j _
    linarith [(hcell j).1]
  · calc
      ∑ j ∈ Finset.range n, ((∫ t in (a j)..(a (j + 1)), weight x t) - h * weight x (a (j + 1)))
          ≤ ∑ j ∈ Finset.range n, (h * weight x (a j) - h * weight x (a (j + 1))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            linarith [(hcell j).2]
      _ = h * weight x (a 0) - h * weight x (a n) := by
            rw [Finset.sum_range_sub' (fun j => h * weight x (a j))]
      _ = h * (1 - weight x (a n)) := by rw [ha0, weight_zero]; ring
      _ ≤ h := by
            have hw : 0 < weight x (a n) := weight_pos _ _
            nlinarith

private lemma meshMoment2_bound {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (n : ℕ) :
    |meshMoment 2 x h n - ∫ t in (0 : ℝ)..(h * (n : ℝ)), t ^ 2 * weight x t| ≤
      h * (h * (n : ℝ)) ^ 2 := by
  let a : ℕ → ℝ := fun j => h * (j : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = h * (n : ℝ) := rfl
  have hcont : Continuous (fun t : ℝ => t ^ 2 * weight x t) :=
    (continuous_pow 2).mul (Continuous.comp Real.continuous_exp (by fun_prop))
  have hsplit : ∫ t in (0 : ℝ)..(h * (n : ℝ)), t ^ 2 * weight x t =
      ∑ j ∈ Finset.range n, ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t := by
    rw [← ha0, ← han, intervalIntegral.sum_integral_adjacent_intervals]
    intro j _
    exact hcont.intervalIntegrable _ _
  have hmesh : meshMoment 2 x h n =
      ∑ j ∈ Finset.range n, h * (a (j + 1)) ^ 2 * weight x (a (j + 1)) := by
    unfold meshMoment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a, mul_assoc]
  have hcell : ∀ j ∈ Finset.range n,
      h * (a (j + 1)) ^ 2 * weight x (a (j + 1)) - ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t ≤
        h * ((a (j + 1)) ^ 2 - (a j) ^ 2) ∧
      -h * (a n) ^ 2 * (weight x (a j) - weight x (a (j + 1))) ≤
        h * (a (j + 1)) ^ 2 * weight x (a (j + 1)) - ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t := by
    intro j hj
    have hjn : j + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have ha_nn : 0 ≤ a j := by simp [a]; positivity
    have hdiff : a (j + 1) - a j = h := by simp [a]; ring
    have hle : a j ≤ a (j + 1) := by linarith
    have han_le : a (j + 1) ≤ a n := by
      simp only [a]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjn) hh.le
    have hlow : ∫ t in (a j)..(a (j + 1)), (a j) ^ 2 * weight x (a (j + 1)) ≤
        ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (hcont.intervalIntegrable _ _) fun t ht => ?_
      have ht_nn : 0 ≤ t := ha_nn.trans ht.1
      have ht_sq : (a j) ^ 2 ≤ t ^ 2 := sq_le_sq' ((neg_nonpos.mpr ht_nn).trans ha_nn) ht.1
      have hw : weight x (a (j + 1)) ≤ weight x t :=
        weight_antitone hx.le (ha_nn.trans ht.1) ht.2
      exact mul_le_mul ht_sq hw (weight_pos _ _).le (sq_nonneg _)
    have hhigh : ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t ≤
        ∫ t in (a j)..(a (j + 1)), (a (j + 1)) ^ 2 * weight x (a j) := by
      refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => ?_
      have ht_nn : 0 ≤ t := ha_nn.trans ht.1
      have ht_sq : t ^ 2 ≤ (a (j + 1)) ^ 2 :=
        sq_le_sq' ((neg_nonpos.mpr (ht_nn.trans ht.2)).trans ht_nn) ht.2
      have hw : weight x t ≤ weight x (a j) := weight_antitone hx.le ha_nn ht.1
      exact mul_le_mul ht_sq hw (weight_pos _ _).le (sq_nonneg _)
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff] at hlow hhigh
    have hw_le1 : weight x (a (j + 1)) ≤ 1 := weight_le_one _ _ hx.le
    have hsq_diff : 0 ≤ (a (j + 1)) ^ 2 - (a j) ^ 2 := by
      have : (a j) ^ 2 ≤ (a (j + 1)) ^ 2 := sq_le_sq' (by linarith) hle
      linarith
    have hw_diff : 0 ≤ weight x (a j) - weight x (a (j + 1)) := by
      linarith [weight_antitone hx.le ha_nn hle]
    have hsq_n : (a (j + 1)) ^ 2 ≤ (a n) ^ 2 := sq_le_sq' (by linarith) han_le
    constructor
    · have hprod := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_le1 hsq_diff) hh.le
      linarith only [hlow, hprod]
    · have hprod := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_n hh.le) hw_diff
      linarith only [hhigh, hprod]
  rw [hmesh, hsplit, ← Finset.sum_sub_distrib, abs_le]
  constructor
  · calc
      -(h * (h * (n : ℝ)) ^ 2)
          ≤ -h * (a n) ^ 2 * (1 - weight x (a n)) := by
            change -(h * (a n) ^ 2) ≤ _
            have hprod := mul_nonneg (mul_nonneg hh.le (sq_nonneg (a n))) (weight_pos x (a n)).le
            linarith only [hprod]
      _ = ∑ j ∈ Finset.range n, (-h * (a n) ^ 2 * (weight x (a j) - weight x (a (j + 1)))) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => weight x (a j)), ha0, weight_zero]
      _ ≤ ∑ j ∈ Finset.range n,
            (h * (a (j + 1)) ^ 2 * weight x (a (j + 1)) - ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).2
  · calc
      ∑ j ∈ Finset.range n,
          (h * (a (j + 1)) ^ 2 * weight x (a (j + 1)) - ∫ t in (a j)..(a (j + 1)), t ^ 2 * weight x t)
          ≤ ∑ j ∈ Finset.range n, (h * ((a (j + 1)) ^ 2 - (a j) ^ 2)) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).1
      _ = h * ((a n) ^ 2 - (a 0) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => (a j) ^ 2)]
      _ = h * (h * (n : ℝ)) ^ 2 := by rw [ha0, han]; ring

end OMA.Mo150024Helper

open OMA.Mo150024Helper

theorem OMA.solution : type_of% @OMA.S_mo_150024.main := by
  intro x h n hx hh hn
  dsimp only
  set R := h * (n : ℝ)
  set D := meshMoment 0 x h n
  set N := meshMoment 2 x h n
  have hD_pos : 0 < D := meshMoment0_pos hh hn
  refine ⟨hD_pos, ?_⟩
  have hR_nn : 0 ≤ R := by positivity
  set I0 := ∫ t in Ioi (0 : ℝ), weight x t
  set I2 := ∫ t in Ioi (0 : ℝ), t ^ 2 * weight x t
  have hbr : besselRatio x = I2 / I0 := besselRatio_eq x
  have hI0_split : I0 = (∫ t in (0 : ℝ)..R, weight x t) + ∫ t in Ioi R, weight x t := by
    simpa [I0] using integral_Ioi_split hx hR_nn 0
  have hI2_split : I2 = (∫ t in (0 : ℝ)..R, t ^ 2 * weight x t) +
      ∫ t in Ioi R, t ^ 2 * weight x t :=
    integral_Ioi_split hx hR_nn 2
  obtain ⟨hD_le_int, hint_sub_D⟩ := meshMoment0_bound hx hh n
  have htail0_nn : 0 ≤ ∫ t in Ioi R, weight x t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => (weight_pos x t).le
  have htail2_nn : 0 ≤ ∫ t in Ioi R, t ^ 2 * weight x t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg t) (weight_pos x t).le
  have htail0_le : ∫ t in Ioi R, weight x t ≤ tailBound 0 x R := by
    simpa using tail_integral_le hx hR_nn 0
  have htail2_le : ∫ t in Ioi R, t ^ 2 * weight x t ≤ tailBound 2 x R :=
    tail_integral_le hx hR_nn 2
  change 0 ≤ (∫ t in (0 : ℝ)..R, weight x t) - D at hD_le_int
  change (∫ t in (0 : ℝ)..R, weight x t) - D ≤ h at hint_sub_D
  have hI0_ge_D : D ≤ I0 := by linarith
  have hI0_pos : 0 < I0 := lt_of_lt_of_le hD_pos hI0_ge_D
  have hI0_sub_D : |I0 - D| ≤ h + tailBound 0 x R := by
    rw [abs_of_nonneg (sub_nonneg.mpr hI0_ge_D)]
    linarith
  have hN_err0 : |N - ∫ t in (0 : ℝ)..R, t ^ 2 * weight x t| ≤ h * R ^ 2 :=
    meshMoment2_bound hx hh n
  have hN_sub_I2 : |N - I2| ≤ h * R ^ 2 + tailBound 2 x R := by
    have heq : N - I2 = (N - ∫ t in (0 : ℝ)..R, t ^ 2 * weight x t) -
        ∫ t in Ioi R, t ^ 2 * weight x t := by
      linarith only [hI2_split]
    rw [heq]
    calc
      |(N - ∫ t in (0 : ℝ)..R, t ^ 2 * weight x t) - ∫ t in Ioi R, t ^ 2 * weight x t|
          ≤ |N - ∫ t in (0 : ℝ)..R, t ^ 2 * weight x t| +
            |∫ t in Ioi R, t ^ 2 * weight x t| := abs_sub _ _
      _ ≤ h * R ^ 2 + tailBound 2 x R := by
            rw [abs_of_nonneg htail2_nn]
            exact add_le_add hN_err0 htail2_le
  obtain ⟨hND_nn, hND_le⟩ := meshMoment2_div_le (x := x) hh hn
  have h_id : N / D - I2 / I0 = ((N - I2) + (N / D) * (I0 - D)) / I0 := by
    field_simp [hD_pos.ne', hI0_pos.ne']
    ring
  have h_num : |(N - I2) + (N / D) * (I0 - D)| ≤
      2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R := by
    calc
      |(N - I2) + (N / D) * (I0 - D)|
          ≤ |N - I2| + |(N / D) * (I0 - D)| := abs_add_le _ _
      _ = |N - I2| + (N / D) * |I0 - D| := by
            rw [abs_mul, abs_of_nonneg hND_nn]
      _ ≤ (h * R ^ 2 + tailBound 2 x R) + R ^ 2 * (h + tailBound 0 x R) :=
            add_le_add hN_sub_I2 (mul_le_mul hND_le hI0_sub_D (abs_nonneg _) (sq_nonneg R))
      _ = 2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R := by ring
  rw [hbr, h_id, abs_div, abs_of_pos hI0_pos]
  calc
    |(N - I2) + (N / D) * (I0 - D)| / I0
        ≤ (2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R) / I0 :=
          div_le_div_of_nonneg_right h_num hI0_pos.le
    _ ≤ (2 * h * R ^ 2 + tailBound 2 x R + R ^ 2 * tailBound 0 x R) / D :=
          div_le_div_of_nonneg_left (le_trans (abs_nonneg _) h_num) hD_pos hI0_ge_D
