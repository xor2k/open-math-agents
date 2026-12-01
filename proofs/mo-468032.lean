import OMAStatements.S_mo_468032

/-!
For positive order, Lommel's sum of squares bounds the square of the Bessel
function by an integral against the logarithmic measure. The beta integral
gives the normalization after Gaussian damping. At order zero, the same sum
is bounded by its value at the origin.
-/

namespace OMA.BesselBound

open Real Set Filter MeasureTheory
open scoped Nat Topology
open OMA.S_mo_468032 (besselJ)

private noncomputable def coeff (a : ℝ) (n : ℕ) : ℝ :=
  1 / ((n ! : ℝ) * Gamma (n + a + 1))

private noncomputable def series (a z : ℝ) : ℝ :=
  ∑' n : ℕ, coeff a n * z ^ n

private noncomputable def radial (a t : ℝ) : ℝ :=
  t ^ (a / 2) * series a (-t)

private lemma gamma_step {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Gamma ((n + 1 : ℕ) + a + 1) = (n + a + 1) * Gamma (n + a + 1) := by
  rw [Nat.cast_succ, show (n : ℝ) + 1 + a + 1 = (n + a + 1) + 1 by ring]
  exact Gamma_add_one (by positivity)

private lemma gamma_lower {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Gamma (a + 1) ≤ Gamma (n + a + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [gamma_step ha]
    exact ih.trans (le_mul_of_one_le_left (Gamma_pos_of_pos (by positivity)).le (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma coeff_pos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 < coeff a n := by
  unfold coeff
  exact one_div_pos.mpr (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity)))

-- Factorial majorization adapted from `besselI_le` in oeis-a003722.lean.
private lemma majorant {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (n : ℕ) :
    coeff a n * R ^ n ≤ (1 / Gamma (a + 1)) * (R ^ n / (n ! : ℝ)) := by
  have h := one_div_le_one_div_of_le
    (mul_pos (show (0 : ℝ) < (n ! : ℝ) by positivity) (Gamma_pos_of_pos (show 0 < a + 1 by positivity)))
    (mul_le_mul_of_nonneg_left (gamma_lower ha n) (by positivity : (0 : ℝ) ≤ n !))
  calc
    _ ≤ (1 / ((n ! : ℝ) * Gamma (a + 1))) * R ^ n :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hR _)
    _ = _ := by ring

private lemma summable_norm_series {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    Summable (fun n : ℕ => ‖coeff a n * z ^ n‖) := by
  refine ((Real.summable_pow_div_factorial |z|).mul_left (1 / Gamma (a + 1))).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => ?_)
  simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos (coeff_pos ha n), abs_pow] using
    majorant ha (abs_nonneg z) n

private lemma summable_series {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    Summable (fun n : ℕ => coeff a n * z ^ n) :=
  (summable_norm_series ha z).of_norm

private lemma coeff_succ {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (n + 1 : ℝ) * coeff a (n + 1) = coeff (a + 1) n := by
  simp only [coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [show (n : ℝ) + 1 + a + 1 = n + (a + 1) + 1 by ring]
  have h : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma coeff_order {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    coeff a n = (n + a + 1) * coeff (a + 1) n := by
  unfold coeff
  rw [show (n : ℝ) + (a + 1) + 1 = (n + a + 1) + 1 by ring,
    Gamma_add_one (by positivity : (n : ℝ) + a + 1 ≠ 0)]
  field_simp

private lemma series_deriv {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    HasDerivAt (series a) (series (a + 1) z) z := by
  let R := |z| + 1
  let d : ℕ → ℝ → ℝ
    | 0, _ => 0
    | n + 1, t => coeff (a + 1) n * t ^ n
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (fun y => coeff a n * y ^ n) (d n t) t := by
    cases n with
    | zero => simpa [d] using hasDerivAt_const t (coeff a 0)
    | succ n =>
      convert (hasDerivAt_pow (n + 1) t).const_mul (coeff a (n + 1)) using 1
      all_goals try rfl
      simp only [d, Nat.add_sub_cancel, Nat.cast_succ]
      rw [← coeff_succ ha n]
      ring
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hz : z ∈ Ioo (-R) R := by
    rw [mem_Ioo, ← abs_lt]
    dsimp [R]
    linarith
  have hu : Summable (fun n => d n R) := by
    rw [← summable_nat_add_iff 1]
    exact summable_series (by positivity : 0 ≤ a + 1) R
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n t _ => hd n t) (fun n t ht => ?_) hz (summable_series ha z) hz
  · have hd' : Summable (fun n => d n z) := by
      rw [← summable_nat_add_iff 1]
      exact summable_series (by positivity : 0 ≤ a + 1) z
    rw [hd'.tsum_eq_zero_add] at h
    simp only [d, zero_add] at h
    convert h using 1 <;> rfl
  · cases n with
    | zero => simp [d]
    | succ n =>
      have hna : 0 ≤ a + 1 := by positivity
      simp only [d, norm_mul, Real.norm_eq_abs, abs_of_pos (coeff_pos hna n), abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_lt.mpr ht).le) _) (coeff_pos hna n).le

private lemma series_rec {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    series a z = (a + 1) * series (a + 1) z + z * series (a + 2) z := by
  have hs := summable_series (show 0 ≤ a + 2 by positivity) z
  have hd : Summable (fun n : ℕ => (n : ℝ) * coeff (a + 1) n * z ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine (hs.mul_left z).congr (fun n => ?_)
    rw [Nat.cast_add, Nat.cast_one, coeff_succ (show 0 ≤ a + 1 by positivity), pow_succ,
      show a + 1 + 1 = a + 2 by ring]
    ring
  have he : (∑' n : ℕ, (n : ℝ) * coeff (a + 1) n * z ^ n) = z * series (a + 2) z := by
    rw [hd.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, coeff_succ (show 0 ≤ a + 1 by positivity),
      show a + 1 + 1 = a + 2 by ring]
    rw [show series (a + 2) z = ∑' n : ℕ, coeff (a + 2) n * z ^ n from rfl, ← tsum_mul_left]
    congr 1
    ext n
    rw [pow_succ]
    ring
  rw [← he]
  unfold series
  rw [← tsum_mul_left, ← ((summable_series (show 0 ≤ a + 1 by positivity) z).mul_left (a + 1)).tsum_add hd]
  congr 1
  ext n
  rw [coeff_order ha n]
  ring

private lemma radial_eq {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    besselJ a (2 * √t) = radial a t := by
  unfold besselJ radial series
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [show 2 * √t / 2 = √t by ring, sqrt_eq_rpow, ← rpow_mul ht,
    show (1 / 2 : ℝ) * (2 * n + a) = a / 2 + (n : ℝ) by ring,
    rpow_add_of_nonneg ht (by positivity) (by positivity), rpow_natCast, neg_pow]
  unfold coeff
  ring

private lemma continuous_radial {a : ℝ} (ha : 0 ≤ a) : Continuous (radial a) := by
  have hs : Continuous (series a) := continuous_iff_continuousAt.mpr (fun z => (series_deriv ha z).continuousAt)
  exact (continuous_rpow_const (by positivity)).mul (hs.comp continuous_neg)

private lemma series_zero {a : ℝ} (ha : 0 ≤ a) : series a 0 = 1 / Gamma (a + 1) := by
  unfold series
  rw [(summable_series ha 0).tsum_eq_zero_add]
  simp [coeff]

private lemma radial_zero (a : ℝ) : radial a 0 = if a = 0 then 1 else 0 := by
  unfold radial
  by_cases h : a = 0
  · simp [h, series_zero (a := 0) le_rfl]
  · simp [h, Real.zero_rpow (show a / 2 ≠ 0 by exact div_ne_zero h two_ne_zero)]

private lemma radial_deriv {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (radial a) (a / (2 * t) * radial a t - t ^ (-(1 / 2) : ℝ) * radial (a + 1) t) t := by
  have h := (Real.hasDerivAt_rpow_const (p := a / 2) (Or.inl ht.ne')).mul
    ((series_deriv ha (-t)).comp t (hasDerivAt_id t).neg)
  convert h using 1
  all_goals try rfl
  simp only [radial, Function.comp_apply, mul_neg, mul_one]
  have h₁ : t ^ (a / 2 - 1) = t ^ (a / 2) / t := by
    rw [sub_eq_add_neg, rpow_add ht, rpow_neg ht.le, rpow_one]
    exact (div_eq_mul_inv _ _).symm
  have h₂ : t ^ (-(1 / 2) : ℝ) * t ^ ((a + 1) / 2) = t ^ (a / 2) := by
    rw [← rpow_add ht]
    congr 1
    ring
  rw [h₁, ← mul_assoc (t ^ _) (t ^ _), h₂]
  ring

private lemma radial_rec {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    radial a t = (a + 1) * (t ^ (-(1 / 2) : ℝ) * radial (a + 1) t) - radial (a + 2) t := by
  unfold radial
  rw [series_rec ha (-t)]
  have h₁ : t ^ (-(1 / 2) : ℝ) * t ^ ((a + 1) / 2) = t ^ (a / 2) := by
    rw [← rpow_add ht]
    congr 1
    ring
  have h₂ : t ^ ((a + 2) / 2) = t ^ (a / 2) * t := by
    rw [show (a + 2) / 2 = a / 2 + 1 by ring, rpow_add ht, rpow_one]
  rw [← mul_assoc (t ^ _) (t ^ _), h₁, h₂]
  ring

private lemma radial_deriv_succ {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    HasDerivAt (radial (a + 1))
      (t ^ (-(1 / 2) : ℝ) * radial a t - (a + 1) / (2 * t) * radial (a + 1) t) t := by
  convert radial_deriv (show 0 ≤ a + 1 by positivity) ht using 1
  rw [radial_rec ha ht, show a + 1 + 1 = a + 2 by ring]
  have hr : t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) = t⁻¹ := by
    rw [← rpow_add ht, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, rpow_neg ht.le, rpow_one]
  rw [mul_sub, mul_left_comm (t ^ _) (a + 1), ← mul_assoc (t ^ _) (t ^ _), hr]
  ring

private lemma radial_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ a + 1) :
    0 ≤ radial a t := by
  unfold radial
  refine mul_nonneg (rpow_nonneg ht _) ?_
  let f : ℕ → ℝ := fun n => coeff a n * (-t) ^ n
  have hs : Summable f := summable_series ha (-t)
  have he : Summable (fun n : ℕ => f (2 * n)) :=
    hs.comp_injective (show Function.Injective (fun n : ℕ => 2 * n) by
      intro i j h
      change 2 * i = 2 * j at h
      omega)
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) :=
    hs.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) by
      intro i j h
      change 2 * i + 1 = 2 * j + 1 at h
      omega)
  change 0 ≤ ∑' n, f n
  rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
  apply tsum_nonneg
  intro n
  have hdec (k : ℕ) : coeff a (k + 1) * t ≤ coeff a k := by
    have h1 : (1 : ℝ) ≤ k + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h2 : t ≤ (k + 1 : ℝ) * (k + a + 1) := calc
      t ≤ a + 1 := ht'
      _ ≤ k + a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
    calc
      _ ≤ coeff a (k + 1) * ((k + 1 : ℝ) * (k + a + 1)) :=
        mul_le_mul_of_nonneg_left h2 (coeff_pos ha _).le
      _ = (k + a + 1) * ((k + 1 : ℝ) * coeff a (k + 1)) := by ring
      _ = _ := by rw [coeff_succ ha, ← coeff_order ha]
  change 0 ≤ f (2 * n) + f (2 * n + 1)
  dsimp only [f]
  rw [pow_succ (-t) (2 * n), pow_mul (-t) 2, neg_sq]
  rw [show coeff a (2 * n) * (t ^ 2) ^ n + coeff a (2 * n + 1) * ((t ^ 2) ^ n * -t) =
    (coeff a (2 * n) - coeff a (2 * n + 1) * t) * (t ^ 2) ^ n by ring]
  exact mul_nonneg (sub_nonneg.mpr (hdec _)) (pow_nonneg (sq_nonneg t) _)

private noncomputable def squares (a : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  radial a t ^ 2 + 2 * ∑ n ∈ Finset.range N, radial (a + n + 1) t ^ 2

private lemma squares_deriv {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (N : ℕ) :
    HasDerivAt (squares a N)
      (a / t * radial a t ^ 2 -
        2 * t ^ (-(1 / 2) : ℝ) * radial (a + N) t * radial (a + N + 1) t) t := by
  induction N with
  | zero =>
    have h := (radial_deriv ha ht).pow 2
    have hf : squares a 0 = fun y => radial a y ^ 2 := by ext y; simp [squares]
    rw [hf]
    convert h using 1 <;> first | rfl | (simp [Nat.cast_ofNat]; ring)
  | succ N ih =>
    have hpos : 0 ≤ a + (N : ℝ) := by positivity
    have hpos' : 0 ≤ a + (N : ℝ) + 1 := by positivity
    have h₁ := radial_deriv_succ hpos ht
    have h₂ := radial_deriv hpos' ht
    have hstep : HasDerivAt (radial (a + N + 1))
        ((t ^ (-(1 / 2) : ℝ) * radial (a + N) t -
          t ^ (-(1 / 2) : ℝ) * radial (a + N + 1 + 1) t) / 2) t := by
      convert ((h₁.add h₂).div_const 2) using 1
      all_goals try rfl
      · funext y
        change radial (a + N + 1) y = (radial (a + N + 1) y + radial (a + N + 1) y) / 2
        ring
      · ring
    have h := ih.add ((hstep.pow 2).const_mul 2)
    convert h using 1
    all_goals try rfl
    · funext y
      change squares a (N + 1) y = squares a N y + 2 * radial (a + N + 1) y ^ 2
      simp only [squares, Finset.sum_range_succ]
      ring
    · simp only [Nat.cast_succ, Nat.reduceSub, pow_one, ← add_assoc]
      ring

private noncomputable def damped (a s t : ℝ) : ℝ := exp (-(s * t)) * (radial a t ^ 2 / t)

private lemma gamma_ratio {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Gamma (z + n) / Gamma z = (ascPochhammer ℝ n).eval z := by
  induction n with
  | zero => simp [(Gamma_pos_of_pos hz).ne']
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity : z + (n : ℝ) ≠ 0), mul_div_assoc, ih, mul_comm]

private lemma choose_gamma {x : ℝ} (n : ℕ) (hx : (n : ℝ) ≤ x) :
    Ring.choose x n = Gamma (x + 1) / ((n ! : ℝ) * Gamma (x - n + 1)) := by
  have hz : 0 < x - n + 1 := by linarith
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ← gamma_ratio hz,
    show x - n + 1 + n = x + 1 by ring, smul_eq_mul]
  ring

private noncomputable def squareCoeff (a : ℝ) (n : ℕ) : ℝ :=
  Gamma (2 * (a + n) + 1) / ((n ! : ℝ) * Gamma (2 * a + n + 1) * Gamma (a + n + 1) ^ 2)

private lemma convolution_coeff {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, coeff a k.1 * coeff a k.2) = squareCoeff a n := by
  have he :
      (∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, coeff a k.1 * coeff a k.2) =
        Ring.choose (2 * (a + n)) n / Gamma (a + n + 1) ^ 2 := by
    rw [two_mul, Ring.add_choose_eq n (Commute.all _ _), Finset.sum_div]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hsum : k.1 + k.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    have hk1 : (k.1 : ℝ) ≤ a + n := by
      have h : k.1 ≤ n := by omega
      exact le_add_of_nonneg_of_le ha (by exact_mod_cast h)
    have hk2 : (k.2 : ℝ) ≤ a + n := by
      have h : k.2 ≤ n := by omega
      exact le_add_of_nonneg_of_le ha (by exact_mod_cast h)
    have hcast : (k.1 : ℝ) + k.2 = n := by exact_mod_cast hsum
    rw [choose_gamma _ hk1, choose_gamma _ hk2,
      show a + n - k.1 + 1 = (k.2 : ℝ) + a + 1 by linarith,
      show a + n - k.2 + 1 = (k.1 : ℝ) + a + 1 by linarith]
    unfold coeff
    have hg : Gamma (a + n + 1) ≠ 0 := by positivity
    field_simp
  rw [he, choose_gamma _ (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    show 2 * (a + n) - n + 1 = 2 * a + n + 1 by ring]
  unfold squareCoeff
  ring

private lemma series_sq {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    series a z ^ 2 = ∑' n : ℕ, squareCoeff a n * z ^ n := by
  rw [pow_two, series,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_series ha z) (summable_norm_series ha z)]
  refine tsum_congr (fun n => ?_)
  rw [← convolution_coeff ha n, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  rw [show coeff a k.1 * z ^ k.1 * (coeff a k.2 * z ^ k.2) =
    (coeff a k.1 * coeff a k.2) * (z ^ k.1 * z ^ k.2) by ring, ← pow_add, h]

private lemma beta_moment {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun u : ℝ => u ^ (p - 1) * (1 - u) ^ (q - 1)) (Ioo 0 1) ∧
    (∫ u : ℝ in Ioo 0 1, u ^ (p - 1) * (1 - u) ^ (q - 1)) =
      Gamma p * Gamma q / Gamma (p + q) := by
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ ((p : ℂ) - 1) * (1 - (u : ℂ)) ^ ((q : ℂ) - 1)
  have hfi : IntegrableOn f (Ioo 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (Complex.betaIntegral_convergent (u := p) (v := q) (by simpa) (by simpa)))
  have hf (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      Complex.reCLM (f u) = u ^ (p - 1) * (1 - u) ^ (q - 1) := by
    have hsub : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    change (f u).re = _
    dsimp [f]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hu.1.le, ← Complex.ofReal_cpow hsub,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨(Complex.reCLM.integrable_comp hfi).congr
    (ae_restrict_of_forall_mem measurableSet_Ioo hf), ?_⟩
  calc
    _ = ∫ u in Ioo (0 : ℝ) 1, Complex.reCLM (f u) :=
      setIntegral_congr_fun measurableSet_Ioo (fun u hu => (hf u hu).symm)
    _ = Complex.reCLM (Complex.betaIntegral p q) := by
      rw [Complex.reCLM.integral_comp_comm hfi, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      rfl
    _ = _ := ProbabilityTheory.beta_eq_betaIntegralReal p q hp hq |>.symm

private lemma unit_rpow {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => u ^ (p - 1)) (Ioo 0 1) ∧
    (∫ u : ℝ in Ioo 0 1, u ^ (p - 1)) = 1 / p := by
  simpa [Gamma_add_one hp.ne', hp.ne', (Gamma_pos_of_pos hp).ne', div_eq_mul_inv,
    mul_assoc] using beta_moment hp (show (0 : ℝ) < 1 by norm_num)

private lemma gamma_integrable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * exp (-(s * t))) (Ioi 0) := by
  simpa [rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (by linarith) one_pos hs

private lemma integrable_of_integral_norm_series {μ : Measure ℝ} {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hf : AEStronglyMeasurable f μ) (hF : ∀ n, Integrable (F n) μ)
    (hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ))
    (he : ∀ᵐ x ∂μ, (∑' n, F n x) = f x) : Integrable f μ := by
  refine ⟨hf, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hmajor : (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ := by
    rw [← lintegral_tsum (fun n => (hF n).aestronglyMeasurable.enorm)]
    exact lintegral_mono_ae (he.mono (fun x hx => hx ▸ enorm_tsum_le_tsum_enorm))
  have hnorm (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ‖∫ x, ‖F n x‖ ∂μ‖ₑ := by
    have hFin := (hasFiniteIntegral_iff_enorm.mp (hF n).hasFiniteIntegral).ne
    rw [← ENNReal.ofReal_toReal hFin, ← integral_norm_eq_lintegral_enorm (hF n).aestronglyMeasurable,
      Real.enorm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F n x)))]
  rw [show (fun n => ∫⁻ x, ‖F n x‖ₑ ∂μ) = _ from funext hnorm] at hmajor
  refine lt_of_le_of_lt hmajor (lt_top_iff_ne_top.mpr ?_)
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hs.abs)

private lemma weighted_power_integral {w : ℝ → ℝ} (hw : IntegrableOn w (Ioo 0 1))
    {c : ℕ → ℝ} (hc : Summable fun n => ‖c n‖) :
    (∫ u : ℝ in Ioo 0 1, w u * (∑' n : ℕ, c n * u ^ n)) =
      ∑' n : ℕ, c n * (∫ u : ℝ in Ioo 0 1, w u * u ^ n) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  change Integrable w μ at hw
  let F : ℕ → ℝ → ℝ := fun n u => c n * (w u * u ^ n)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (hw.aestronglyMeasurable.mul ((continuous_id.pow n).aestronglyMeasurable)).const_mul _
  have hb (n : ℕ) : ∀ᵐ u ∂μ, ‖F n u‖ ≤ ‖c n‖ * ‖w u‖ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => ?_)
    have hp : ‖u ^ n‖ ≤ 1 :=
      (Real.norm_of_nonneg (pow_nonneg hu.1.le _)).trans_le (pow_le_one₀ hu.1.le hu.2.le)
    unfold F
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hp
  have hG (n : ℕ) : Integrable (fun u => ‖c n‖ * ‖w u‖) μ := hw.norm.const_mul _
  have hF (n : ℕ) : Integrable (F n) μ := (hG n).mono' (hm n) (hb n)
  have hnum : Summable (fun n => ∫ u, ‖F n u‖ ∂μ) := by
    refine (hc.mul_right (∫ u, ‖w u‖ ∂μ)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro n
    rw [← integral_const_mul]
    exact integral_mono_ae (hF n).norm (hG n) (hb n)
  calc
    _ = ∫ u, (∑' n : ℕ, F n u) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun u => ?_)
      dsimp only
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => by dsimp [F]; ring)
    _ = ∑' n : ℕ, (∫ u, F n u ∂μ) := (integral_tsum_of_summable_integral_norm hF hnum).symm
    _ = _ := by simp only [F, integral_const_mul, μ]

private noncomputable def betaWeight (a u : ℝ) : ℝ :=
  u ^ (a - 1 / 2) * (1 - u) ^ (a - 1 / 2)

private noncomputable def moment (a : ℝ) (n : ℕ) : ℝ :=
  ∫ u : ℝ in Ioo 0 1, betaWeight a u * u ^ n

private lemma betaWeight_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (betaWeight a) (Ioo 0 1) := by
  have h : 0 < a + 1 / 2 := by positivity
  unfold betaWeight
  simpa only [show a + 1 / 2 - 1 = a - 1 / 2 by ring] using (beta_moment h h).1

private lemma moment_eval {a : ℝ} (ha : 0 < a) (n : ℕ) :
    moment a n = Gamma (a + n + 1 / 2) * Gamma (a + 1 / 2) / Gamma (2 * a + n + 1) := by
  have hp : 0 < a + (n : ℝ) + 1 / 2 := by positivity
  have hq : 0 < a + 1 / 2 := by positivity
  unfold moment
  rw [show 2 * a + n + 1 = (a + n + 1 / 2) + (a + 1 / 2) by ring, ← (beta_moment hp hq).2]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  unfold betaWeight
  rw [show a + 1 / 2 - 1 = a - 1 / 2 by ring,
    show a + (n : ℝ) + 1 / 2 - 1 = (a - 1 / 2) + n by ring,
    rpow_add hu.1, rpow_natCast]
  ring

private lemma moment_le {a : ℝ} (ha : 0 < a) (n : ℕ) : moment a n ≤ moment a 0 := by
  simp only [moment, pow_zero, mul_one]
  have hw : IntegrableOn (betaWeight a) (Ioo 0 1) := betaWeight_integrable ha
  have hb : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ betaWeight a u * u ^ n ∧
      betaWeight a u * u ^ n ≤ betaWeight a u := by
    intro u hu
    have h₀ := hu.1.le
    have h₁ := sub_nonneg.mpr hu.2.le
    have hW : 0 ≤ betaWeight a u := by unfold betaWeight; positivity
    exact ⟨by positivity, mul_le_of_le_one_right hW (pow_le_one₀ h₀ hu.2.le)⟩
  exact integral_mono_of_nonneg
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => (hb u hu).1)) hw
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => (hb u hu).2))

private noncomputable def expCoeff (a z : ℝ) (n : ℕ) : ℝ :=
  (z ^ n / (n ! : ℝ)) / (a + n)

private lemma norm_expCoeff {a : ℝ} (ha : 0 < a) (z : ℝ) (n : ℕ) :
    ‖expCoeff a z n‖ ≤ (1 / a) * (|z| ^ n / (n ! : ℝ)) := by
  have h : 0 < a + (n : ℝ) := by positivity
  simp only [expCoeff, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (show (0 : ℝ) < (n ! : ℝ) by positivity), abs_of_pos h]
  rw [div_eq_mul_inv, one_div, mul_comm a⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by positivity)

private lemma summable_expCoeff {a : ℝ} (ha : 0 < a) (z : ℝ) :
    Summable (fun n => ‖expCoeff a z n‖) := by
  exact ((Real.summable_pow_div_factorial |z|).mul_left (1 / a)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_expCoeff ha z)

private noncomputable def unitExpo (a z : ℝ) : ℝ :=
  ∫ u : ℝ in Ioo 0 1, u ^ (a - 1) * exp (z * u)

private lemma unitExpo_series {a : ℝ} (ha : 0 < a) (z : ℝ) :
    unitExpo a z = ∑' n, expCoeff a z n := by
  have hz : Summable (fun n : ℕ => ‖z ^ n / (n ! : ℝ)‖) := by
    refine (Real.summable_pow_div_factorial |z|).congr (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (n ! : ℝ) by positivity)]
  have hm (n : ℕ) : (∫ u : ℝ in Ioo 0 1, u ^ (a - 1) * u ^ n) = 1 / (a + n) := by
    rw [← (unit_rpow (show 0 < a + (n : ℝ) by positivity)).2]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    rw [show a + (n : ℝ) - 1 = (a - 1) + n by ring, rpow_add hu.1, rpow_natCast]
  calc
    unitExpo a z = ∫ u : ℝ in Ioo 0 1, u ^ (a - 1) * (∑' n : ℕ, (z ^ n / (n ! : ℝ)) * u ^ n) := by
      refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
      congr 1
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact tsum_congr (fun n => by rw [mul_pow]; ring)
    _ = ∑' n : ℕ, (z ^ n / (n ! : ℝ)) * (∫ u : ℝ in Ioo 0 1, u ^ (a - 1) * u ^ n) :=
      weighted_power_integral (unit_rpow ha).1 hz
    _ = _ := tsum_congr (fun n => by rw [hm, expCoeff]; ring)

private lemma unitExpo_bound {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 ≤ unitExpo a (-k) ∧ unitExpo a (-k) ≤ (1 / k) ^ a * Gamma a := by
  unfold unitExpo
  simp only [neg_mul]
  have h0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ (a - 1) * exp (-(k * u)) :=
    fun u hu => (mul_pos (rpow_pos_of_pos hu _) (exp_pos _)).le
  refine ⟨integral_nonneg_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => h0 u hu.1)), ?_⟩
  rw [← integral_rpow_mul_exp_neg_mul_Ioi ha hk]
  exact setIntegral_mono_set (gamma_integrable ha hk)
    (ae_restrict_of_forall_mem measurableSet_Ioi h0)
    (ae_of_all _ fun _ hu => hu.1)

private noncomputable def gaussianTerm (a s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((-1 : ℝ) ^ n * squareCoeff a n) * (t ^ (a + n - 1) * exp (-(s * t)))

private noncomputable def kernelConst (a k : ℝ) : ℝ :=
  k ^ a / (√π * Gamma (a + 1 / 2))

private lemma kernelConst_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k) : 0 < kernelConst a k := by
  unfold kernelConst
  positivity

private lemma gamma_double (b : ℝ) :
    Gamma (2 * b + 1) = Gamma (b + 1 / 2) * Gamma (b + 1) * (4 : ℝ) ^ b / √π := by
  have h := Gamma_mul_Gamma_add_half (b + 1 / 2)
  rw [show b + 1 / 2 + 1 / 2 = b + 1 by ring, show 2 * (b + 1 / 2) = 2 * b + 1 by ring,
    show 1 - (2 * b + 1) = -(2 * b) by ring, rpow_neg (by norm_num : 0 ≤ (2 : ℝ))] at h
  have h₄ : (4 : ℝ) ^ b = (2 : ℝ) ^ (2 * b) := by
    rw [rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_two]
    norm_num
  rw [h₄, h]
  have hpi : √π ≠ 0 := by positivity
  have hp : (2 : ℝ) ^ (2 * b) ≠ 0 := by positivity
  field_simp

private lemma gaussianTerm_integral {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), gaussianTerm a s n t) =
      kernelConst a (4 / s) * (expCoeff a (-(4 / s)) n * moment a n) := by
  have ha' : 0 < a + (n : ℝ) := by positivity
  have hk : 0 < 4 / s := by positivity
  have hpow : (1 / s) ^ (a + n) * (4 : ℝ) ^ (a + n) =
      (4 / s) ^ a * (4 / s) ^ n := by
    rw [← mul_rpow (by positivity : 0 ≤ 1 / s) (by norm_num : (0 : ℝ) ≤ 4),
      show 1 / s * 4 = 4 / s by ring, rpow_add hk, rpow_natCast]
  unfold gaussianTerm
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha' hs, squareCoeff, gamma_double]
  calc
    _ = ((-1 : ℝ) ^ n * ((1 / s) ^ (a + n) * (4 : ℝ) ^ (a + n))) *
        (Gamma (a + n + 1 / 2) / ((n ! : ℝ) * Gamma (2 * a + n + 1) * √π * (a + n))) := by
      rw [Gamma_add_one ha'.ne']
      have hpi : √π ≠ 0 := by positivity
      have hG : Gamma (a + n) ≠ 0 := by positivity
      have hG' : Gamma (2 * a + n + 1) ≠ 0 := by positivity
      field_simp
    _ = _ := by
      rw [hpow, kernelConst, expCoeff, neg_pow (4 / s), moment_eval ha]
      have hG : Gamma (a + 1 / 2) ≠ 0 := by positivity
      field_simp

private lemma gaussianTerm_sum {a t s : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (∑' n : ℕ, gaussianTerm a s n t) = damped a s t := by
  have hp : (t ^ (a / 2)) ^ (2 : ℕ) = t ^ a := by
    rw [← rpow_two, ← rpow_mul ht.le, show a / 2 * 2 = a by ring]
  unfold damped radial
  rw [mul_pow, hp, series_sq ha (-t)]
  rw [show exp (-(s * t)) * (t ^ a * (∑' n : ℕ, squareCoeff a n * (-t) ^ n) / t) =
      (t ^ (a - 1) * exp (-(s * t))) * (∑' n : ℕ, squareCoeff a n * (-t) ^ n) by
    rw [rpow_sub_one ht.ne']
    ring, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  unfold gaussianTerm
  rw [neg_pow]
  have hp' : t ^ (a + n - 1) = t ^ (a - 1) * t ^ n := by
    rw [show a + (n : ℝ) - 1 = (a - 1) + n by ring, rpow_add ht, rpow_natCast]
  rw [hp']
  ring

private lemma gaussianTerm_norm_integral {a s : ℝ} (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), ‖gaussianTerm a s n t‖) =
      ‖∫ t in Ioi (0 : ℝ), gaussianTerm a s n t‖ := by
  let c := (-1 : ℝ) ^ n * squareCoeff a n
  let g : ℝ → ℝ := fun t => t ^ (a + n - 1) * exp (-(s * t))
  have hg (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ g t := by
    change 0 < t at ht
    dsimp [g]
    positivity
  change (∫ t in Ioi (0 : ℝ), ‖c * g t‖) = ‖∫ t in Ioi (0 : ℝ), c * g t‖
  calc
    _ = ∫ t in Ioi (0 : ℝ), ‖c‖ * g t := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hg t ht)]
    _ = ‖c‖ * ∫ t in Ioi (0 : ℝ), g t := integral_const_mul _ _
    _ = _ := by
      rw [integral_const_mul, norm_mul c (∫ t in Ioi (0 : ℝ), g t),
        Real.norm_of_nonneg (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi hg))]

private lemma damped_formula {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (damped a s) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), damped a s t) =
        kernelConst a (4 / s) * (∫ u in Ioo (0 : ℝ) 1, betaWeight a u * unitExpo a (-(4 / s) * u)) := by
  let k : ℝ := 4 / s
  have hk : 0 < k := by dsimp [k]; positivity
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hF (n : ℕ) : Integrable (gaussianTerm a s n) μ :=
    (gamma_integrable (by positivity : 0 < a + (n : ℝ)) hs).const_mul _
  have hC : 0 ≤ kernelConst a k := (kernelConst_pos ha hk).le
  have hM (n : ℕ) : 0 ≤ moment a n := by rw [moment_eval ha]; positivity
  have hS : Summable (fun n => ∫ t, ‖gaussianTerm a s n t‖ ∂μ) := by
    refine ((summable_expCoeff ha (-k)).mul_left (kernelConst a k * moment a 0)).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
    change (∫ t in Ioi (0 : ℝ), ‖gaussianTerm a s n t‖) ≤
      kernelConst a k * moment a 0 * ‖expCoeff a (-k) n‖
    rw [gaussianTerm_norm_integral, gaussianTerm_integral ha hs n]
    change ‖kernelConst a k * (expCoeff a (-k) n * moment a n)‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hC, Real.norm_of_nonneg (hM n),
      mul_comm ‖expCoeff a (-k) n‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (moment_le ha n) hC) (norm_nonneg _)
  have he : (fun t => ∑' n : ℕ, gaussianTerm a s n t) =ᵐ[μ] damped a s :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht => gaussianTerm_sum ha.le ht)
  have hD : AEStronglyMeasurable (damped a s) μ := by
    have hc := continuous_radial ha.le
    apply Measurable.aestronglyMeasurable
    unfold damped
    fun_prop
  refine ⟨integrable_of_integral_norm_series hD hF hS he, ?_⟩
  calc
    _ = ∫ t, (∑' n : ℕ, gaussianTerm a s n t) ∂μ := integral_congr_ae he.symm
    _ = ∑' n : ℕ, (∫ t, gaussianTerm a s n t ∂μ) :=
      (integral_tsum_of_summable_integral_norm hF hS).symm
    _ = kernelConst a k * (∑' n : ℕ, expCoeff a (-k) n * moment a n) := by
      rw [← tsum_mul_left]
      exact tsum_congr (gaussianTerm_integral ha hs)
    _ = _ := by
      congr 1
      unfold moment
      rw [← weighted_power_integral (betaWeight_integrable ha) (summable_expCoeff ha (-k))]
      refine setIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
      congr 1
      rw [unitExpo_series ha]
      exact tsum_congr (fun n => by unfold expCoeff; rw [mul_pow]; ring)

private lemma damped_bound {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (damped a s) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), damped a s t) ≤ 1 / a := by
  obtain ⟨hi, he⟩ := damped_formula ha hs
  refine ⟨hi, ?_⟩
  let k : ℝ := 4 / s
  have hk : 0 < k := by dsimp [k]; positivity
  let w : ℝ → ℝ := fun u => u ^ (-(1 / 2) : ℝ) * (1 - u) ^ (a - 1 / 2)
  have ha' : 0 < a + 1 / 2 := by positivity
  have hw : IntegrableOn w (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, w u) = √π * Gamma (a + 1 / 2) / Gamma (a + 1) := by
    simpa only [w, Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring,
      show a + 1 / 2 - 1 = a - 1 / 2 by ring, show 1 / 2 + (a + 1 / 2) = a + 1 by ring]
      using beta_moment (show (0 : ℝ) < 1 / 2 by norm_num) ha'
  have hh (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      0 ≤ betaWeight a u * unitExpo a (-k * u) ∧
      betaWeight a u * unitExpo a (-k * u) ≤ ((1 / k) ^ a * Gamma a) * w u := by
    have hu0 := hu.1
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have hW : 0 ≤ betaWeight a u := by unfold betaWeight; positivity
    have hku : 0 < k * u := mul_pos hk hu0
    have h := unitExpo_bound ha hku
    rw [← neg_mul] at h
    refine ⟨mul_nonneg hW h.1, (mul_le_mul_of_nonneg_left h.2 hW).trans_eq ?_⟩
    have hpow : u ^ (a - 1 / 2) * (1 / u) ^ a = u ^ (-(1 / 2) : ℝ) := by
      rw [one_div u, ← rpow_neg_eq_inv_rpow, ← rpow_add hu0,
        show a - 1 / 2 + -a = -(1 / 2) by ring]
    rw [show 1 / (k * u) = (1 / k) * (1 / u) by ring, mul_rpow (by positivity) (by positivity)]
    unfold betaWeight w
    calc
      _ = ((1 / k) ^ a * Gamma a) * ((u ^ (a - 1 / 2) * (1 / u) ^ a) * (1 - u) ^ (a - 1 / 2)) := by ring
      _ = _ := by rw [hpow]
  have hInt : (∫ u in Ioo (0 : ℝ) 1, betaWeight a u * unitExpo a (-k * u)) ≤
      ∫ u in Ioo (0 : ℝ) 1, ((1 / k) ^ a * Gamma a) * w u :=
    integral_mono_of_nonneg
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => (hh u hu).1))
      (hw.1.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => (hh u hu).2))
  calc
    _ = kernelConst a k * (∫ u in Ioo (0 : ℝ) 1, betaWeight a u * unitExpo a (-k * u)) := he
    _ ≤ kernelConst a k * (∫ u in Ioo (0 : ℝ) 1, ((1 / k) ^ a * Gamma a) * w u) :=
      mul_le_mul_of_nonneg_left hInt (kernelConst_pos ha hk).le
    _ = 1 / a := by
      rw [integral_const_mul, hw.2, kernelConst, Gamma_add_one ha.ne']
      have hpow : k ^ a * (1 / k) ^ a = 1 := by
        rw [← mul_rpow hk.le (by positivity), mul_one_div_cancel hk.ne', one_rpow]
      have hpi : √π ≠ 0 := by positivity
      have hG : Gamma a ≠ 0 := by positivity
      have hG' : Gamma (a + 1 / 2) ≠ 0 := by positivity
      field_simp
      linear_combination hpow

private lemma continuous_squares {a : ℝ} (ha : 0 ≤ a) (N : ℕ) : Continuous (squares a N) := by
  unfold squares
  exact ((continuous_radial ha).pow 2).add
    ((continuous_finsetSum _ fun (n : ℕ) _ =>
      (continuous_radial (show 0 ≤ a + n + 1 by positivity)).pow 2).const_mul 2)

private lemma squares_zero {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    squares a N 0 = if a = 0 then 1 else 0 := by
  unfold squares
  simp_rw [radial_zero]
  have hn (n : ℕ) : a + n + 1 ≠ 0 := by positivity
  have hn' (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity
  by_cases h : a = 0 <;> simp [hn, hn', h]

private lemma radial_sq_le_squares (a : ℝ) (N : ℕ) (t : ℝ) :
    radial a t ^ 2 ≤ squares a N t := by
  unfold squares
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

private lemma squares_increment {a t s d : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hd : 0 < d) (hdt : d ≤ t) {N : ℕ} (hN : t ≤ (N : ℝ)) :
    squares a N t ≤ squares a N d + exp (s * t) := by
  let f : ℝ → ℝ := fun u => a / u * radial a u ^ 2 -
    2 * u ^ (-(1 / 2) : ℝ) * radial (a + N) u * radial (a + N + 1) u
  have hf : ContinuousOn f (Icc d t) := by
    have hbase : ∀ u ∈ Icc d t, u ≠ (0 : ℝ) := fun u hu => (hd.trans_le hu.1).ne'
    unfold f
    exact ((continuousOn_const.div continuousOn_id hbase).mul ((continuous_radial ha.le).pow 2).continuousOn).sub
      ((((continuousOn_id.rpow_const (fun u hu => Or.inl (hbase u hu))).const_mul 2).mul
        (continuous_radial (show 0 ≤ a + N by positivity)).continuousOn).mul
        (continuous_radial (show 0 ≤ a + N + 1 by positivity)).continuousOn)
  have hi : IntervalIntegrable f volume d t := by
    rw [← uIcc_of_le hdt] at hf
    exact hf.intervalIntegrable
  have hder : (∫ u in d..t, f u) = squares a N t - squares a N d :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => squares_deriv ha.le (hd.trans_le ((uIcc_of_le hdt ▸ hu).1)) N) hi
  obtain ⟨hD, hDb⟩ := damped_bound ha hs
  have hsub : Ioc d t ⊆ Ioi (0 : ℝ) := fun u hu => hd.trans hu.1
  have hDi : IntervalIntegrable (damped a s) volume d t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hdt).mpr (hD.mono_set hsub)
  have hle : (∫ u in d..t, f u) ≤ ∫ u in d..t, (a * exp (s * t)) * damped a s u := by
    refine intervalIntegral.integral_mono_on hdt hi (hDi.const_mul _) (fun u hu => ?_)
    have hu0 : 0 < u := hd.trans_le hu.1
    have huN : u ≤ (N : ℝ) := hu.2.trans hN
    have hp := radial_nonneg (show 0 ≤ a + N by positivity) hu0.le (by linarith)
    have hq := radial_nonneg (show 0 ≤ a + N + 1 by positivity) hu0.le (by linarith)
    have htail : 0 ≤ 2 * u ^ (-(1 / 2) : ℝ) * radial (a + N) u * radial (a + N + 1) u := by
      positivity
    calc
      f u ≤ a * (radial a u ^ 2 / u) := by dsimp [f]; rw [← mul_div_assoc, mul_comm a, mul_div_assoc]; linarith
      _ ≤ (a * exp (s * t)) * damped a s u := by
        rw [damped, ← mul_assoc (a * exp (s * t)), mul_assoc a, ← exp_add]
        have hExp : 1 ≤ exp (s * t + -(s * u)) :=
          Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hu.2 hs.le])
        have hA := mul_le_mul_of_nonneg_left hExp ha.le
        rw [mul_one] at hA
        exact mul_le_mul_of_nonneg_right hA (by positivity)
  have hDi' : (∫ u in d..t, damped a s u) ≤ ∫ u in Ioi (0 : ℝ), damped a s u := by
    rw [intervalIntegral.integral_of_le hdt]
    exact setIntegral_mono_set hD
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => by unfold damped; change 0 < u at hu; positivity))
      (ae_of_all _ hsub)
  rw [intervalIntegral.integral_const_mul, hder] at hle
  have hK : 0 ≤ a * exp (s * t) := by positivity
  have hEnd := hle.trans (mul_le_mul_of_nonneg_left (hDi'.trans hDb) hK)
  rw [show a * exp (s * t) * (1 / a) = exp (s * t) by field_simp] at hEnd
  linarith

private lemma radial_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    |radial a t| ≤ 1 := by
  by_cases h : t = 0
  · subst t
    rw [radial_zero]
    split <;> norm_num
  · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm h)
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have hbound : squares a N t ≤ 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hanti : AntitoneOn (squares 0 N) (Icc 0 t) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuous_squares le_rfl N).continuousOn ?_ ?_
          · rw [interior_Icc]
            exact fun u hu => (squares_deriv le_rfl hu.1 N).differentiableAt.differentiableWithinAt
          · rw [interior_Icc]
            intro u hu
            rw [(squares_deriv le_rfl hu.1 N).deriv, zero_div, zero_mul, zero_sub]
            refine neg_nonpos.mpr ?_
            have huN := hu.2.le.trans hN.le
            have hp := radial_nonneg (show 0 ≤ (0 : ℝ) + N by positivity) hu.1.le (by linarith)
            have hq := radial_nonneg (show 0 ≤ (0 : ℝ) + N + 1 by positivity) hu.1.le (by linarith)
            have hu0 := hu.1
            positivity
        simpa [squares_zero le_rfl N] using hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
      · have hl (s : ℝ) (hs : 0 < s) : squares a N t ≤ exp (s * t) := by
          let : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT ht']; infer_instance
          have hlim := ((continuous_squares ha N).continuousAt.tendsto (x := 0)).add
            (tendsto_const_nhds (x := exp (s * t)))
          have he := ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioo 0 t) hlim)
            (Filter.eventually_of_mem self_mem_nhdsWithin (fun d hd =>
              squares_increment ha' hs hd.1 hd.2.le hN.le))
          simpa [squares_zero ha N, ha'.ne'] using he
        have hlim : Tendsto (fun s : ℝ => exp (s * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hc : Continuous (fun s : ℝ => exp (s * t)) := by fun_prop
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
            (hc.continuousAt.tendsto (x := 0))
        exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hl)
    have hsq : radial a t ^ 2 ≤ (1 : ℝ) ^ 2 := by
      simpa using (radial_sq_le_squares a N t).trans hbound
    simpa using sq_le_sq.mp hsq

end OMA.BesselBound

theorem OMA.solution : type_of% @OMA.S_mo_468032.main := by
  intro ν x hν hx
  have ht : 0 ≤ (x / 2) ^ 2 := sq_nonneg _
  have he : 2 * Real.sqrt ((x / 2) ^ 2) = x := by
    rw [Real.sqrt_sq (by positivity)]
    ring
  rw [← he, OMA.BesselBound.radial_eq hν ht]
  exact OMA.BesselBound.radial_bound hν ht
