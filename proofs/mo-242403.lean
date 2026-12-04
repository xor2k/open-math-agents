import OMAStatements.S_mo_242403

open OMA.S_mo_242403
open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

set_option maxHeartbeats 1500000 in
lemma mo_cert {a b M q : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hq' : q < 1) {F : ℝ → ℝ} {T : ℕ → ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b)) (hT : ∀ n, ContinuousOn (T n) (Icc a b))
    (hs : ∀ x ∈ Icc a b, HasSum (fun n => T n x) (F x))
    (hbound : ∀ n x, x ∈ Icc a b → |T n x| ≤ M * q^n) :
    CertifiedSeries a b M q (∫ x in a..b, F x) (fun n => ∫ x in a..b, T n x) := by
  have hgeom : HasSum (fun n : ℕ => q^n) (1-q)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg hq])
  have hi (n : ℕ) : IntervalIntegrable (T n) volume a b :=
    (hT n).intervalIntegrable_of_Icc hab
  have hFi : IntervalIntegrable F volume a b := hF.intervalIntegrable_of_Icc hab
  have hb (N : ℕ) : |(∫ x in a..b, F x) - ∑ n ∈ Finset.range N, ∫ x in a..b, T n x|
      ≤ (b-a)*M*q^N/(1-q) := by
    have e := intervalIntegral.integral_finsetSum
      (a := a) (b := b) (s := Finset.range N) (fun i _ => hi i)
    have hsi (K : ℕ) : IntervalIntegrable (fun x => ∑ n ∈ Finset.range K, T n x) volume a b := by
      induction K with
      | zero => simp
      | succ K ih =>
        simpa only [Finset.sum_range_succ] using ih.add (hi K)
    rw [← e, ← intervalIntegral.integral_sub hFi (hsi N),
      ← Real.norm_eq_abs]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := M*q^N/(1-q)) (f := fun x => F x - ∑ n ∈ Finset.range N, T n x) (by
        intro x hx
        have hx' : x ∈ Icc a b := by
          rw [uIoc_of_le hab] at hx
          exact Ioc_subset_Icc_self hx
        have ht : HasSum (fun n => T (n+N) x) (F x - ∑ n ∈ Finset.range N, T n x) :=
          (hasSum_nat_add_iff (f := fun n => T n x)
            (g := F x - ∑ n ∈ Finset.range N, T n x) N).2 (by
              rw [sub_add_cancel]
              exact hs x hx')
        have hg := hgeom.mul_left (M*q^N)
        have hle (n : ℕ) : ‖T (n+N) x‖ ≤ (M*q^N)*q^n := by
          rw [Real.norm_eq_abs]
          convert hbound (n+N) x hx' using 1
          rw [pow_add]
          ring
        have hsn := hg.summable.of_nonneg_of_le (fun n => norm_nonneg (T (n+N) x)) hle
        rw [← ht.tsum_eq, div_eq_mul_inv, ← hg.tsum_eq]
        exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hg.summable))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hn
    convert hn using 1 <;> ring
  refine ⟨?_, hb⟩
  have hss : Summable (fun n => ∫ x in a..b, T n x) := by
    apply Summable.of_norm_bounded ((hgeom.mul_left ((b-a)*M)).summable)
    intro n
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := M*q^n) (f := T n) (by
        intro x hx
        rw [uIoc_of_le hab] at hx
        simpa [Real.norm_eq_abs] using hbound n x (Ioc_subset_Icc_self hx))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hn
    convert hn using 1 <;> ring
  apply hss.hasSum_iff.mpr
  apply tendsto_nhds_unique hss.hasSum.tendsto_sum_nat
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have htend : Tendsto (fun n : ℕ => (b-a)*M*q^n/(1-q)) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul ((b-a)*M)
    simpa using hh.div_const (1-q)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) htend
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hb n

lemma mo_geom (u v : ℝ) (hv : |v| < 1) :
    HasSum (fun n : ℕ => u * v^n) (u/(1-v)) := by
  simpa [div_eq_mul_inv] using
    (hasSum_geometric_of_norm_lt_one (show ‖v‖ < 1 by simpa [Real.norm_eq_abs] using hv)).mul_left u

lemma mo_bound (u v M q A : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ q) (hA : |A| ≤ 1) (n : ℕ) :
    |u*(A*v^n)| ≤ M*q^n := by
  rw [abs_mul, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hA (pow_nonneg (abs_nonneg v) n)).trans
      (by simpa using pow_le_pow_left₀ (abs_nonneg v) hv n)) (abs_nonneg u)).trans
    (mul_le_mul_of_nonneg_right hu (pow_nonneg ((abs_nonneg v).trans hv) n))

lemma mo_exp_low {a b : ℝ} (hab : a ≤ b) (c l β : ℝ) (n : ℕ) :
    (∫ x in a..b, (Real.exp (l*x)/2)*(((1+ratio c β x)/2)^n)) =
      lowTerm c l β a b n := by
  let f (j : ℕ) (x : ℝ) := (n.choose j : ℝ)*c^j*(x^j*Real.exp ((l+β*j)*x))
  have hi (j : ℕ) : IntervalIntegrable (f j) volume a b := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have he (x : ℝ) :
      (Real.exp (l*x)/2)*(((1+ratio c β x)/2)^n) =
        (2:ℝ)⁻¹^(n+1)*(∑ j ∈ Finset.range (n+1), f j x) := by
    rw [add_comm 1, div_pow, add_pow, Finset.mul_sum]
    simp only [one_pow, mul_one]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f, ratio]
    rw [show (l+β*(j:ℝ))*x = l*x+(j:ℝ)*(β*x) by ring, Real.exp_add, Real.exp_nat_mul]
    simp only [div_eq_mul_inv, ← inv_pow, mul_pow]
    rw [pow_succ (2:ℝ)⁻¹ n]
    ring
  unfold lowTerm
  calc
    _ = ∫ x in a..b, (2:ℝ)⁻¹^(n+1)*(∑ j ∈ Finset.range (n+1), f j x) :=
      intervalIntegral.integral_congr (fun x _ => he x)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hi j),
        inv_pow, div_eq_mul_inv, mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [f, intervalIntegral.integral_const_mul, moment, zpow_natCast]

lemma mo_exp_high {a b : ℝ} (hab : a ≤ b) (c l β : ℝ)
    (hc : c ≠ 0) (hx : ∀ x ∈ Icc a b, x ≠ 0) (n : ℕ) :
    (∫ x in a..b, (-Real.exp (l*x)/ratio c β x)*(((ratio c β x)⁻¹)^n)) =
      highTerm c l β a b n := by
  unfold highTerm moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x h
  dsimp only
  have e : (l-β*((n:ℝ)+1))*x = l*x-((n+1:ℕ):ℝ)*(β*x) := by push_cast; ring
  rw [e, Real.exp_sub, Real.exp_nat_mul]
  simp only [zpow_neg, ← Nat.cast_succ, zpow_natCast, ratio, div_eq_mul_inv, mul_inv, mul_pow, inv_pow, pow_succ]
  ring

lemma mo_ei {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : ∀ x ∈ Icc a b, x ≠ 1) (s : ℝ) :
    exponentialIntegralDifference s a b = ∫ x in a..b, x^(s-1) / Real.log x := by
  unfold exponentialIntegralDifference moment
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Icc a b) : Real.log x ≠ 0 := by
    intro he
    apply hh x hx
    simpa [he] using (Real.exp_log (hp x hx)).symm
  have h := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
     (f := Real.log) (f' := fun x => x⁻¹) (g := fun y => y ^ (-1:ℤ)*Real.exp (s*y))
  rw [uIcc_of_le hab] at h
  rw [← h (fun x hx => Real.hasDerivAt_log (hp x hx).ne')
    (continuousOn_id.inv₀ (fun x hx => (hp x hx).ne')) ?_]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    simp only [Function.comp_apply, zpow_neg, zpow_one]
    rw [Real.rpow_sub (hp x hx), Real.rpow_one, Real.rpow_def_of_pos (hp x hx)]
    ring
  · apply ContinuousOn.mul _ (by fun_prop)
    simp only [zpow_neg, zpow_one]
    apply continuousOn_id.inv₀
    rintro y ⟨x,hx,rfl⟩
    exact hl x hx

lemma mo_log_low {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : ∀ x ∈ Icc a b, x ≠ 1) (n : ℕ) :
    (∫ x in a..b, (1/(Real.sqrt 2*Real.log x))*(binomialHalf n*((1-4*x)/2)^n)) =
      logLowTerm a b n := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  have hl (x : ℝ) (hx : x ∈ Icc a b) : Real.log x ≠ 0 := by
    intro he
    apply hh x hx
    simpa [he] using (Real.exp_log (hp x hx)).symm
  let f (j : ℕ) (x : ℝ) := (n.choose j : ℝ)*(-4:ℝ)^j*(x^j/Real.log x)
  have hi (j : ℕ) : IntervalIntegrable (f j) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    dsimp [f]
    apply ContinuousOn.mul continuousOn_const
    exact (continuous_id.pow j).continuousOn.div (Real.continuousOn_log.mono
      (fun x hx => (hp x hx).ne')) hl
  have he (x : ℝ) :
      (1/(Real.sqrt 2*Real.log x))*(binomialHalf n*((1-4*x)/2)^n) =
        (binomialHalf n/(Real.sqrt 2*2^n)) * (∑ j ∈ Finset.range (n+1), f j x) := by
    rw [show 1-4*x = (-4)*x+1 by ring, div_pow, add_pow, Finset.mul_sum]
    simp only [one_pow, mul_one]
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    rw [mul_pow]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  unfold logLowTerm
  calc
    _ = ∫ x in a..b, (binomialHalf n/(Real.sqrt 2*2^n)) * (∑ j ∈ Finset.range (n+1), f j x) :=
      intervalIntegral.integral_congr (fun x _ => he x)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hi j)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [mo_ei ha hab hh, show (j:ℝ)+1-1 = j by ring]
      simp only [Real.rpow_natCast]
      exact intervalIntegral.integral_const_mul _ _

lemma mo_log_high {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : ∀ x ∈ Icc a b, x ≠ 1) (n : ℕ) :
    (∫ x in a..b, (1/(2*Real.sqrt x*Real.log x))*(binomialHalf n*(-1/(4*x))^n)) =
      logHighTerm a b n := by
  unfold logHighTerm
  rw [mo_ei ha hab hh, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  have hp : 0 < x := ha.trans_le hx.1
  dsimp only
  rw [show (1/2-(n:ℝ))-1 = -(1/2:ℝ)-n by ring,
    Real.rpow_sub hp, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    show -1/(4*x) = (-(1/4):ℝ)*x⁻¹ by ring, mul_pow, inv_pow]
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  ring

lemma mo_half_rec (n : ℕ) :
    (n+1:ℝ) * binomialHalf (n+1) = ((1/2:ℝ)+n)*binomialHalf n := by
  have hh (k : ℕ) : (k.factorial:ℝ)*binomialHalf k =
      (ascPochhammer ℕ k).smeval (1/2:ℝ) := by
    rw [← nsmul_eq_mul]
    exact BinomialRing.factorial_nsmul_multichoose (1/2:ℝ) k
  have e := hh (n+1)
  rw [ascPochhammer_succ_right] at e
  have hn : (↑n : Polynomial ℕ).smeval (1/2:ℝ) = n := by
    rw [← map_natCast Polynomial.C, Polynomial.smeval_C, nsmul_eq_mul, pow_zero, mul_one]
    rfl
  simp only [Polynomial.smeval_mul, Polynomial.smeval_add, Polynomial.smeval_X,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hh n, hn] at e
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  linear_combination e

lemma mo_half_le (n : ℕ) : 0 ≤ binomialHalf n ∧ binomialHalf n ≤ 1 := by
  induction n with
  | zero => simp [binomialHalf, Ring.multichoose_zero_right]
  | succ n ih =>
    have e := mo_half_rec n
    have h : (0:ℝ) < (n:ℝ)+1 := by positivity
    have h' : (0:ℝ) ≤ (1/2:ℝ)+n := by positivity
    constructor
    · exact nonneg_of_mul_nonneg_right (by rw [e]; exact mul_nonneg h' ih.1) h
    · apply (le_of_mul_le_mul_left _ h)
      rw [e, mul_one]
      calc
        ((1/2:ℝ)+n)*binomialHalf n ≤ ((1/2:ℝ)+n)*1 :=
          mul_le_mul_of_nonneg_left ih.2 h'
        _ ≤ _ := by linarith

lemma mo_half_conv (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, binomialHalf p.1 * binomialHalf p.2) = 1 := by
  induction n with
  | zero => simp [binomialHalf]
  | succ n ih =>
    have h : (0:ℝ) < (n:ℝ)+1 := by positivity
    apply mul_left_cancel₀ h.ne'
    rw [Finset.mul_sum]
    calc
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1),
          ((p.1:ℝ)*binomialHalf p.1*binomialHalf p.2 +
          (p.2:ℝ)*binomialHalf p.2*binomialHalf p.1) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1+p.2 = n+1 := by simpa using hp
        have hc : (p.1:ℝ)+(p.2:ℝ) = (n:ℝ)+1 := by exact_mod_cast hp'
        rw [← hc]
        ring
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (((1/2:ℝ)+p.1)*binomialHalf p.1*binomialHalf p.2 +
          ((1/2:ℝ)+p.2)*binomialHalf p.2*binomialHalf p.1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.Nat.sum_antidiagonal_succ (f := fun p => (p.1:ℝ)*binomialHalf p.1*binomialHalf p.2),
          Finset.Nat.sum_antidiagonal_succ' (f := fun p => (p.2:ℝ)*binomialHalf p.2*binomialHalf p.1)]
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one, mo_half_rec]
      _ = ((n:ℝ)+1)*1 := by
        rw [← ih, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1+p.2 = n := by simpa using hp
        have hc : (p.1:ℝ)+(p.2:ℝ) = (n:ℝ) := by exact_mod_cast hp'
        rw [← hc]
        ring

lemma mo_half_sum (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n => binomialHalf n*x^n) (Real.sqrt (1-x))⁻¹ := by
  let f (n : ℕ) := binomialHalf n*x^n
  have hg (y : ℝ) (hy : |y| < 1) : HasSum (fun n : ℕ => y^n) (1-y)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs])
  have habs : Summable (fun n => ‖f n‖) := by
    refine (hg |x| (by rwa [abs_abs])).summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    intro n
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (mo_half_le n).1]
    simpa using mul_le_mul_of_nonneg_right (mo_half_le n).2 (pow_nonneg (abs_nonneg x) n)
  have hf : Summable f := habs.of_norm
  have hprod := hasSum_sum_range_mul_of_summable_norm habs habs
  have hc (n : ℕ) : (∑ k ∈ Finset.range (n+1), f k*f (n-k)) = x^n := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i*f j), ← one_mul (x^n),
      ← mo_half_conv n, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hh : p.1+p.2 = n := by simpa using hp
    dsimp [f]
    rw [← hh, pow_add]
    ring
  simp only [hc] at hprod
  have he := hprod.unique (hg x hx)
  have hnon : 0 ≤ ∑' n, f n := by
    have hpartial (n : ℕ) : 0 ≤ ∑ k ∈ Finset.range (2*n), f k := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n+1) = (2*n+1)+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
        apply add_nonneg ih
        have hmono : binomialHalf (2*n+1) ≤ binomialHalf (2*n) := by
          have hr := mo_half_rec (2*n)
          apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((2*n:ℕ):ℝ)+1 by positivity)
          rw [hr]
          exact mul_le_mul_of_nonneg_right (by linarith) (mo_half_le _).1
        have hh : (0:ℝ) ≤ binomialHalf (2*n)+binomialHalf (2*n+1)*x := by
          have hm := mul_le_mul_of_nonneg_left (abs_lt.mp hx).1.le (mo_half_le (2*n+1)).1
          linarith
        calc
          _ = x^(2*n)*(binomialHalf (2*n)+binomialHalf (2*n+1)*x) := by dsimp [f]; rw [pow_succ]; ring
          _ ≥ 0 := mul_nonneg (by rw [pow_mul]; positivity) hh
    exact ge_of_tendsto (hf.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id)) (Eventually.of_forall hpartial)
  have hp : 0 < 1-x := by linarith [(abs_lt.mp hx).2]
  have hs : (Real.sqrt (1-x))⁻¹ * (Real.sqrt (1-x))⁻¹ = (1-x)⁻¹ := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hp.le]
  have hval : (∑' n, f n) = (Real.sqrt (1-x))⁻¹ := by
    have hh : 0 < (Real.sqrt (1-x))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hp)
    nlinarith [mul_self_nonneg ((∑' n, f n) - (Real.sqrt (1-x))⁻¹)]
  simpa only [← hval] using hf.hasSum

lemma mo_log_ne {a b : ℝ} (ha : 0 < a) (hh : ∀ x ∈ Icc a b, x ≠ 1)
    (x : ℝ) (hx : x ∈ Icc a b) : Real.log x ≠ 0 := by
  intro he
  apply hh x hx
  simpa [he] using (Real.exp_log (ha.trans_le hx.1)).symm

lemma mo_log_cont {a b : ℝ} (ha : 0 < a) :
    ContinuousOn Real.log (Icc a b) :=
  Real.continuousOn_log.mono (fun x hx => (ha.trans_le hx.1).ne')

lemma mo_exp_change {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, Real.exp t+t ≠ 0) :
    (∫ x in Real.exp a..Real.exp b, 1/(x+Real.log x)) =
      ∫ t in a..b, quotient (-1) 0 (-1) t := by
  have he := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
     (f := Real.exp) (f' := Real.exp) (g := fun x => 1/(x+Real.log x))
     (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
  rw [← he]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    simp [Function.comp_apply, quotient, ratio, Real.exp_neg]
    have hn := (Real.exp_pos x).ne'
    have hh := h x hx
    field_simp
    <;> ring
  · rw [uIcc_of_le hab]
    apply continuousOn_const.div
    · exact continuousOn_id.add (Real.continuousOn_log.mono (by
        rintro y ⟨x,hx,rfl⟩
        exact (Real.exp_pos x).ne'))
    · rintro y ⟨x,hx,rfl⟩
      simpa using h x hx

lemma mo_log_change {a b : ℝ} (hab : a ≤ b) (ha : 0 < a)
    (h : ∀ t ∈ Icc (logChange a) (logChange b), t ≠ 1) :
    (∫ x in a..b, 1/(Real.log x+Real.log (x+1))) =
      ∫ t in logChange a..logChange b, logarithmKernel t := by
  have him (x : ℝ) (hx : x ∈ Icc a b) : logChange x ∈ Icc (logChange a) (logChange b) := by
    unfold logChange
    constructor
    · exact mul_le_mul hx.1 (by linarith [hx.1]) (by positivity) (ha.trans_le hx.1).le
    · exact mul_le_mul hx.2 (by linarith [hx.2]) (by linarith [ha.trans_le hx.1])
        (ha.trans_le hab).le
  have hpos : 0 < logChange a := by unfold logChange; positivity
  have he := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
    (f := logChange) (f' := fun x => 2*x+1) (g := logarithmKernel)
    (by
      intro x hx
      unfold logChange
      change HasDerivAt (id * (fun y : ℝ => id y+1)) (2*x+1) x
      convert (hasDerivAt_id x).mul ((hasDerivAt_id x).add_const 1) using 1 <;>
        first | rfl | (try simp only [id_eq]); ring)
    (by fun_prop)
  rw [← he]
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro x hx
    have hp := ha.trans_le hx.1
    have hp' : 0 < 2*x+1 := by positivity
    have hs : Real.sqrt (1+4*logChange x) = 2*x+1 := by
      rw [show 1+4*logChange x = (2*x+1)^2 by unfold logChange; ring, Real.sqrt_sq hp'.le]
    have hl := mo_log_ne hpos h _ (him x hx)
    simp only [Function.comp_apply, logarithmKernel, hs]
    rw [show Real.log x+Real.log (x+1) = Real.log (logChange x) by
      exact (Real.log_mul hp.ne' (by positivity)).symm]
    field_simp
  · rw [uIcc_of_le hab]
    apply ContinuousOn.mono _ (by rintro y ⟨x,hx,rfl⟩; exact him x hx)
    apply continuousOn_const.div
    · exact ((Real.continuous_sqrt.comp (by fun_prop)).continuousOn).mul (mo_log_cont hpos)
    · intro x hx
      exact mul_ne_zero (Real.sqrt_pos.2 (by linarith [hpos.trans_le hx.1])).ne'
        (mo_log_ne hpos h x hx)

lemma mo_ei_scale {a b l : ℝ} (hl : l ≠ 0) :
    moment l (-1) a b = eiDifference (l*a) (l*b) := by
  unfold moment eiDifference
  rw [moment, ← smul_inv_smul₀ hl (∫ x in l*a..l*b, x ^ (-1:ℤ)*Real.exp (1*x)),
    ← intervalIntegral.integral_comp_mul_left _ hl, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [zpow_neg, zpow_one, one_mul, mul_inv, smul_eq_mul]
  field_simp [hl]
  <;> ring

lemma mo_mom_log {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, x ≠ 0) :
    moment 0 (-1) a b = Real.log (b/a) := by
  have h' (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 := by
    rw [uIcc_of_le hab] at hx
    exact h x hx
  unfold moment
  simp only [zpow_neg, zpow_one, zero_mul, Real.exp_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => Real.hasDerivAt_log (h' x hx)),
    Real.log_div (h b ⟨hab,le_rfl⟩) (h a ⟨le_rfl,hab⟩)]
  exact (continuousOn_id.inv₀ h').intervalIntegrable

lemma mo_mom_nat (a b : ℝ) (k : ℕ) :
    moment 0 k a b = (b^(k+1)-a^(k+1))/(k+1) := by
  unfold moment
  simp only [zpow_natCast, zero_mul, Real.exp_zero, mul_one]
  rw [sub_div, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x^(k+1)/((k:ℝ)+1)) (f' := fun x => x^k)
    (fun x hx => by
      convert ((hasDerivAt_id x).pow (k+1)).div_const ((k:ℝ)+1) using 1 <;>
        first | rfl | (try simp [id]); field_simp) ((continuous_id.pow k).intervalIntegrable a b)]
  
lemma mo_mom_zero (a b l : ℝ) (hl : l ≠ 0) :
    moment l 0 a b = (Real.exp (l*b)-Real.exp (l*a))/l := by
  unfold moment
  simp only [zpow_zero, one_mul]
  rw [sub_div, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Real.exp (l*x)/l) (f' := fun x => Real.exp (l*x))
    (fun x hx => by
      convert (((hasDerivAt_id x).const_mul l).exp).div_const l using 1 <;>
        first | rfl | simp [hl, id]) (by apply Continuous.intervalIntegrable; fun_prop)]

lemma mo_mom_rec {a b : ℝ} (hab : a ≤ b) (l : ℝ) (k : ℤ)
    (h : 1 ≤ k ∨ ∀ x ∈ Icc a b, x ≠ 0) :
    (k:ℝ)*moment l (k-1) a b + l*moment l k a b =
      b^k*Real.exp (l*b) - a^k*Real.exp (l*a) := by
  have hh (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 ∨ 0 ≤ k-1 := by
    rw [uIcc_of_le hab] at hx
    rcases h with hk | hn
    · exact Or.inr (by omega)
    · exact Or.inl (hn x hx)
  have he : Continuous (fun x : ℝ => Real.exp (l*x)) := by fun_prop
  have hi (j : ℤ) (hj : ∀ x ∈ uIcc a b, x ≠ 0 ∨ 0 ≤ j) :
      IntervalIntegrable (fun x : ℝ => x^j * Real.exp (l*x)) volume a b :=
    ((continuousOn_id.zpow₀ j hj).mul he.continuousOn).intervalIntegrable
  have hk (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 ∨ 0 ≤ k :=
    (hh x hx).imp_right (by omega)
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi (k-1) hh).const_mul _) ((hi k hk).const_mul _)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ 
    (((hi (k-1) hh).const_mul _).add ((hi k hk).const_mul _))
  intro x hx
  convert (hasDerivAt_zpow k x (hk x hx)).mul (((hasDerivAt_id x).const_mul l).exp) using 1 <;>
    first | rfl | (try simp only [id_eq]); ring

lemma mo_low_series {a b : ℝ} (hab : a ≤ b) (c l β M q : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (hu : ∀ x ∈ Icc a b, |Real.exp (l*x)/2| ≤ M)
    (hv : ∀ x ∈ Icc a b, |(1+ratio c β x)/2| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (lowTerm c l β a b) := by
  let u (x : ℝ) := Real.exp (l*x)/2
  let v (x : ℝ) := (1+ratio c β x)/2
  have hr : Continuous (ratio c β) := by unfold ratio; fun_prop
  rw [← show (fun n => ∫ x in a..b, u x*(v x)^n) = lowTerm c l β a b from
    funext (mo_exp_low hab c l β)]
  apply mo_cert hab hM hq hq'
  · unfold quotient
    apply ContinuousOn.div (by fun_prop) ((continuous_const.sub hr).continuousOn)
    intro x hx hn
    change 1-ratio c β x = 0 at hn
    have hh := hv x hx
    rw [show ratio c β x = 1 by linarith, show (1+1:ℝ)/2 = 1 by norm_num, abs_one] at hh
    linarith
  · intro n
    exact (show Continuous (fun x => u x*(v x)^n) by
      dsimp [u,v]; fun_prop).continuousOn
  · intro x hx
    have h := mo_geom (u x) (v x) ((hv x hx).trans_lt hq')
    convert h using 1
    dsimp [u,v,quotient]
    rw [show 1-(1+ratio c β x)/2 = (1-ratio c β x)/2 by ring]
    simp [div_div_div_cancel_right₀]
  · intro n x hx
    simpa using mo_bound (u x) (v x) M q 1 (hu x hx) (hv x hx) (by norm_num) n

lemma mo_high_series {a b : ℝ} (hab : a ≤ b) (c l β M q : ℝ)
    (hc : c ≠ 0) (hx : ∀ x ∈ Icc a b, x ≠ 0)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (hu : ∀ x ∈ Icc a b, |-Real.exp (l*x)/ratio c β x| ≤ M)
    (hv : ∀ x ∈ Icc a b, |(ratio c β x)⁻¹| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, quotient c l β x) (highTerm c l β a b) := by
  let u (x : ℝ) := -Real.exp (l*x)/ratio c β x
  let v (x : ℝ) := (ratio c β x)⁻¹
  have hr : Continuous (ratio c β) := by unfold ratio; fun_prop
  have hn (x : ℝ) (h : x ∈ Icc a b) : ratio c β x ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (hx x h)) (Real.exp_ne_zero _)
  have he (x : ℝ) (h : x ∈ Icc a b) : ratio c β x ≠ 1 := by
    intro he
    have hh := hv x h
    simp [he] at hh
    linarith
  rw [← show (fun n => ∫ x in a..b, u x*(v x)^n) = highTerm c l β a b from
    funext (mo_exp_high hab c l β hc hx)]
  apply mo_cert hab hM hq hq'
  · unfold quotient
    exact ContinuousOn.div (by fun_prop) (continuous_const.sub hr).continuousOn
      (fun x hx' => sub_ne_zero.mpr (he x hx').symm)
  · intro n
    exact (ContinuousOn.div (by fun_prop) hr.continuousOn hn).mul ((hr.continuousOn.inv₀ hn).pow n)
  · intro x h
    have hs := mo_geom (u x) (v x) ((hv x h).trans_lt hq')
    convert hs using 1
    dsimp [u,v,quotient]
    have h1 := sub_ne_zero.mpr (he x h).symm
    have h2 : 1-(ratio c β x)⁻¹ ≠ 0 := by
      intro hh
      have hh' := hv x h
      rw [show (ratio c β x)⁻¹ = 1 by linarith, abs_one] at hh'
      linarith
    rw [show 1-(ratio c β x)⁻¹ = (ratio c β x-1)/ratio c β x by
      field_simp [hn x h] ]
    rw [div_div_div_cancel_right₀ (hn x h), show ratio c β x-1 = -(1-ratio c β x) by ring,
      div_neg, neg_div, neg_neg]
  · intro n x h
    simpa using mo_bound (u x) (v x) M q 1 (hu x h) (hv x h) (by norm_num) n

lemma mo_log_series {a b M q : ℝ} (hab : a ≤ b) (ha : 0 < a) (hh : ∀ x ∈ Icc a b, x ≠ 1)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1) {u v : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, |u x| ≤ M) (hv : ∀ x ∈ Icc a b, |v x| ≤ q)
    (huc : ContinuousOn u (Icc a b)) (hvc : ContinuousOn v (Icc a b))
    (he : ∀ x ∈ Icc a b, logarithmKernel x = u x * (Real.sqrt (1-v x))⁻¹) :
    CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x)
      (fun n => ∫ x in a..b, u x*(binomialHalf n*(v x)^n)) := by
  apply mo_cert hab hM hq hq'
  · unfold logarithmKernel
    apply continuousOn_const.div
    · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn.mul (mo_log_cont ha)
    · intro x hx
      exact mul_ne_zero (Real.sqrt_pos.2 (by linarith [ha.trans_le hx.1])).ne' (mo_log_ne ha hh x hx)
  · intro n
    exact huc.mul (continuousOn_const.mul (hvc.pow n))
  · intro x hx
    rw [he x hx]
    exact (mo_half_sum (v x) ((hv x hx).trans_lt hq')).mul_left (u x)
  · intro n x hx
    exact mo_bound (u x) (v x) M q (binomialHalf n) (hu x hx) (hv x hx)
      (by rw [abs_of_nonneg (mo_half_le n).1]; exact (mo_half_le n).2) n

lemma mo_log_low_series {a b : ℝ} (hab : a ≤ b) (M q : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (hh : ∀ x ∈ Icc a b, x ≠ 1)
    (hu : ∀ x ∈ Icc a b, |1/(Real.sqrt 2*Real.log x)| ≤ M)
    (hv : ∀ x ∈ Icc a b, |(1-4*x)/2| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logLowTerm a b) := by
  rw [← show (fun n => ∫ x in a..b, (1/(Real.sqrt 2*Real.log x))*(binomialHalf n*((1-4*x)/2)^n)) =
      logLowTerm a b from funext (mo_log_low ha hab hh)]
  apply mo_log_series hab ha hh hM hq hq' hu hv
  · exact continuousOn_const.div (continuousOn_const.mul (mo_log_cont ha))
      (fun x hx => mul_ne_zero (by positivity) (mo_log_ne ha hh x hx))
  · fun_prop
  · intro x hx
    unfold logarithmKernel
    have e : 1+4*x = 2*(1-(1-4*x)/2) := by ring
    rw [e, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    ring

lemma mo_log_high_series {a b : ℝ} (hab : a ≤ b) (M q : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (hh : ∀ x ∈ Icc a b, x ≠ 1)
    (hu : ∀ x ∈ Icc a b, |1/(2*Real.sqrt x*Real.log x)| ≤ M)
    (hv : ∀ x ∈ Icc a b, |-1/(4*x)| ≤ q) :
    CertifiedSeries a b M q (∫ x in a..b, logarithmKernel x) (logHighTerm a b) := by
  rw [← show (fun n => ∫ x in a..b, (1/(2*Real.sqrt x*Real.log x))*(binomialHalf n*(-1/(4*x))^n)) =
      logHighTerm a b from funext (mo_log_high ha hab hh)]
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  apply mo_log_series hab ha hh hM hq hq' hu hv
  · exact continuousOn_const.div ((continuousOn_const.mul Real.continuous_sqrt.continuousOn).mul
      (mo_log_cont ha)) (fun x hx => mul_ne_zero (mul_ne_zero (by norm_num)
        (Real.sqrt_pos.mpr (hp x hx)).ne') (mo_log_ne ha hh x hx))
  · exact continuousOn_const.div (by fun_prop) (fun x hx => mul_ne_zero (by norm_num) (hp x hx).ne')
  · intro x hx
    unfold logarithmKernel
    have e : 1+4*x = (4*x)*(1- -1/(4*x)) := by field_simp [(hp x hx).ne']; ring
    rw [e, Real.sqrt_mul (mul_nonneg (by norm_num) (hp x hx).le), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)] ]
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_242403.main := by
  intro a b hab
  refine ⟨mo_low_series hab, mo_high_series hab, ?_, mo_log_low_series hab,
    mo_log_high_series hab, ?_, ?_, mo_exp_change hab, mo_log_change hab,
    mo_mom_rec hab, mo_mom_nat a b, mo_mom_zero a b, mo_mom_log hab, ?_⟩
  · intro r hr
    by_cases h : -3 < r ∧ r < 1
    · left
      exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    · have hh : 1 < |r| := by
        rcases not_and_or.mp h with hh | hh
        · rw [abs_of_neg (by linarith : r < 0)]
          linarith
        · rw [abs_of_nonneg (by linarith : 0 ≤ r)]
          exact lt_of_le_of_ne (by linarith) hr.symm
      exact Or.inr ⟨by intro h0; simp [h0] at hh; linarith, by
        rw [abs_inv]
        exact inv_lt_one_of_one_lt₀ hh⟩
  · intro x hx
    by_cases h : x < 3/4
    · left
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · right
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 4*x)]
      exact (div_lt_one (by positivity : 0 < 4*x)).2 (by linarith)
  · intro x
    have e : Real.exp x ≠ 0 := Real.exp_ne_zero x
    unfold quotient ratio
    simp only [one_mul, zero_mul, Real.exp_zero, neg_one_mul, Real.exp_neg]
    constructor
    · rw [show 1-x*(Real.exp x)⁻¹ = (Real.exp x-x)/Real.exp x by field_simp, div_div_eq_mul_div]
      rw [inv_mul_cancel₀ e]
    · rw [show x*Real.exp x-1 = -(1-x*Real.exp x) by ring, div_neg]
  · intro l hl _
    exact mo_ei_scale hl
