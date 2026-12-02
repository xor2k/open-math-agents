import OMAStatements.S_mo_441823

open Real MeasureTheory Filter
open scoped Topology BigOperators
open OMA.S_mo_441823

noncomputable section

private def normal (z : ℝ) : ℝ := Real.exp (-z ^ 2 / 2)
private def normConst : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private lemma normConst_pos : 0 < normConst := by
  unfold normConst
  positivity

private lemma normal_pos (x : ℝ) : 0 < normal x := Real.exp_pos _

private lemma normal_le_one (x : ℝ) : normal x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

private lemma integrable_normal_pow (n : ℕ) : Integrable (fun x : ℝ => x ^ n * normal x) := by
  simpa [normal, show ∀ x : ℝ, -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by intro x; ring,
    Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (n : ℝ)) (by exact_mod_cast (show (-1 : ℤ) < n by omega)))

private lemma normal_odd (n : ℕ) (hn : Odd n) : ∫ x : ℝ, x ^ n * normal x = 0 := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ => x ^ n * normal x) (-1)
  have h' : -(∫ x : ℝ, x ^ n * normal x) = ∫ x : ℝ, x ^ n * normal x := by
    simpa [hn.neg_pow, normal, ← integral_neg] using h
  linarith

private lemma normal_deriv {Z : ℝ → ℝ} {d t : ℝ} (hZ : HasDerivAt Z d t) :
    HasDerivAt (fun s => normal (Z s)) (-Z t * normal (Z t) * d) t := by
  have h := ((hZ.pow 2).neg.div_const 2).exp
  apply h.congr_deriv
  change Real.exp (-(Z t ^ 2)/2) * (-(2 * Z t ^ (2-1) * d)/2) =
    -Z t * Real.exp (-(Z t ^ 2)/2) * d
  ring

private lemma normal_succ_succ (n : ℕ) :
    ∫ x : ℝ, x ^ (n + 2) * normal x = (n + 1 : ℝ) * ∫ x : ℝ, x ^ n * normal x := by
  have hd (x : ℝ) : HasDerivAt normal (-x * normal x) x := by
    have h := normal_deriv (Z := id) (hasDerivAt_id x)
    change HasDerivAt normal (-x * normal x * 1) x at h
    simpa only [mul_one] using h
  have hd' (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ (n + 1) * normal y)
      ((n + 1 : ℝ) * (x ^ n * normal x) - x ^ (n + 2) * normal x) x := by
    apply (((hasDerivAt_id x).pow (n + 1)).mul (hd x)).congr_deriv
    change (↑(n+1) * x ^ (n+1-1) * 1) * normal x + x^(n+1) * (-x * normal x) =
      ((n + 1 : ℝ) * (x ^ n * normal x) - x ^ (n + 2) * normal x)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ x (n + 1)]
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd'
    (((integrable_normal_pow n).const_mul _).sub (integrable_normal_pow (n + 2)))
    (integrable_normal_pow (n + 1))
  rw [integral_sub ((integrable_normal_pow n).const_mul _) (integrable_normal_pow (n + 2)),
    integral_const_mul] at h
  linarith

private lemma normal_zero : (∫ x : ℝ, x ^ (0 : ℕ) * normal x) = (normConst)⁻¹ := by
  simp only [pow_zero, one_mul, normConst, inv_inv]
  convert integral_gaussian (1 / 2) using 2
  · funext x
    unfold normal
    congr 1
    ring
  · ring_nf

private lemma normal_two : (∫ x : ℝ, x ^ (2 : ℕ) * normal x) = (normConst)⁻¹ := by
  have h := normal_succ_succ 0
  rw [normal_zero] at h
  simpa using h

private lemma normal_four : (∫ x : ℝ, x ^ (4 : ℕ) * normal x) = 3 * (normConst)⁻¹ := by
  have h := normal_succ_succ 2
  norm_num [normal_two] at h ⊢
  exact h

private lemma prior_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < prior l k := by
  unfold prior
  positivity

private lemma prior_sum (l : ℝ) : ∑' k, prior l k = 1 := by
  simp only [prior, tsum_mul_left]
  have h := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) l
  change NormedSpace.exp l = _ at h
  rw [← h, ← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]

private lemma prior_summable (l : ℝ) : Summable (prior l) :=
  (Real.summable_pow_div_factorial l).mul_left _

private lemma prior_geometric {l L : ℝ} (hl : 0 ≤ l) (hL : l ≤ L) (k : ℕ) :
    prior l k ≤ Real.exp (2 * L) * (1/2 : ℝ) ^ k := by
  have hLp : 0 ≤ 2 * L := by linarith
  have h := Real.pow_div_factorial_le_exp (2*L) hLp k
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  have hpow : l ^ k ≤ L ^ k := pow_le_pow_left₀ hl hL _
  calc
    prior l k ≤ L ^ k / k.factorial := by
      unfold prior
      exact (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by linarith))).trans
        (div_le_div_of_nonneg_right hpow hfac.le)
    _ = ((2 * L) ^ k / k.factorial) * (1/2 : ℝ) ^ k := by
      rw [mul_pow, mul_div_assoc, mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private lemma summable_geometric_poly (n : ℕ) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 + k : ℝ) ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) n
    (r := (1 / 2 : ℝ)) (by norm_num)
  have hs := (summable_nat_add_iff 1).2 h
  have heq : (fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 + k : ℝ) ^ n) =
      fun k : ℕ => 2 * (((k + 1 : ℕ) : ℝ) ^ n * (1 / 2 : ℝ) ^ (k + 1)) := by
    funext k
    push_cast
    rw [pow_succ (1/2 : ℝ) k]
    ring
  rw [heq]
  exact hs.mul_left _

private lemma prior_poly {l : ℝ} (hl : 0 < l) (n : ℕ) :
    Summable (fun k : ℕ => prior l k * (1 + k : ℝ) ^ n) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity [prior_pos hl k])
    (fun k => ?_) ((summable_geometric_poly n).mul_left (Real.exp (2*l)))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prior_geometric hl.le le_rfl k) (by positivity)

private lemma prior_shift {l : ℝ} (hl : l ≠ 0) (k : ℕ) :
    prior l (k + 1) * ((k + 1 : ℕ) : ℝ) = l * prior l k := by
  unfold prior
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma prior_first_summable {l : ℝ} (hl : 0 < l) :
    Summable (fun k : ℕ => prior l k * (k : ℝ)) :=
  Summable.of_nonneg_of_le (fun k => by positivity [prior_pos hl k])
    (fun k => mul_le_mul_of_nonneg_left (by simp) (prior_pos hl k).le) (prior_poly hl 1)

private lemma prior_second_summable {l : ℝ} (hl : 0 < l) :
    Summable (fun k : ℕ => prior l k * (k : ℝ)^2) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity [prior_pos hl k])
    (fun k => ?_) (prior_poly hl 2)
  gcongr
  · exact (prior_pos hl k).le
  · linarith

private lemma prior_first {l : ℝ} (hl : 0 < l) : (∑' k : ℕ, prior l k * k) = l := by
  have h := prior_first_summable hl
  rw [← h.sum_add_tsum_nat_add 1]
  simp only [Nat.cast_zero, mul_zero, Finset.sum_range_one, zero_add, prior_shift hl.ne',
    tsum_mul_left, prior_sum, mul_one]

private lemma prior_second {l : ℝ} (hl : 0 < l) :
    (∑' k : ℕ, prior l k * (k : ℝ)^2) = l^2 + l := by
  have h := prior_second_summable hl
  have h₁ := prior_first_summable hl
  rw [← h.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    zero_add]
  have hs (k : ℕ) : prior l (k + 1) * ((k + 1 : ℕ) : ℝ)^2 =
      l * (prior l k * (k : ℝ) + prior l k) := by
    rw [sq, ← mul_assoc, prior_shift hl.ne', Nat.cast_succ]; ring
  simp_rw [hs, tsum_mul_left, h₁.tsum_add (prior_summable l), prior_first hl, prior_sum]
  ring

/- In standardized Gaussian coordinates the four scores are combinations of
`1`, `z`, and `z² - 1`. These three functions are orthogonal. -/
private def coef0 (l k : ℝ) (r : Fin 4) : ℝ := ![k/l - 1, 0, 0, 0] r
private def coef1 (a e k : ℝ) (r : Fin 4) : ℝ := ![0, -k/(a^2*e), 1/e, 0] r
private def coef2 (e : ℝ) (r : Fin 4) : ℝ := ![0, 0, 0, 1/e] r

private def score (l a e k z : ℝ) (r : Fin 4) : ℝ :=
  coef0 l k r + coef1 a e k r * z + coef2 e r * (z^2-1)

private def zval (a b e k x : ℝ) : ℝ := (x - (b + k/a)) / e

private lemma gauss_normal {e : ℝ} (he : e ≠ 0) (m x : ℝ) :
    gauss e m x = (normConst / e) * normal ((x-m)/e) := by
  unfold gauss normConst normal
  rw [mul_inv, div_eq_mul_inv]
  congr 1
  congr 1
  field_simp

private lemma joint_normal {e : ℝ} (he : e ≠ 0) (l a b x : ℝ) (k : ℕ) :
    joint l a b e k x = prior l k * (normConst / e) * normal (zval a b e k x) := by
  rw [joint, gauss_normal he]
  simp [center, zval, mul_assoc]

private lemma joint_pos {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (k : ℕ) (x : ℝ) :
    0 < joint l a b e k x := by
  rw [joint_normal he.ne']
  exact mul_pos (mul_pos (prior_pos hl k) (div_pos normConst_pos he)) (normal_pos _)

private lemma integrable_standardized {f : ℝ → ℝ} (h : Integrable f) {e : ℝ}
    (he : e ≠ 0) (m : ℝ) : Integrable (fun x => f ((x-m)/e)) := by
  have h' := (integrable_comp_mul_left_iff f (inv_ne_zero he)).2 h
  have h'' := ((measurePreserving_sub_right volume m).integrable_comp h'.aestronglyMeasurable).2 h'
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h''

private lemma integral_standardized (f : ℝ → ℝ) {e : ℝ} (he : 0 < e) (m : ℝ) :
    (∫ x, f ((x-m)/e)) = e * ∫ z, f z := by
  conv_lhs => arg 2; ext x; rw [div_eq_inv_mul]
  rw [integral_sub_right_eq_self (fun y => f (e⁻¹ * y)), Measure.integral_comp_mul_left]
  simp [abs_of_pos he]

private lemma integrable_normal_poly (u v w q t : ℝ) :
    Integrable (fun z : ℝ => (u + v*z + w*z^2 + q*z^3 + t*z^4) * normal z) := by
  have h (c : ℝ) (n : ℕ) := (integrable_normal_pow n).const_mul c
  have hsum := ((((h u 0).add (h v 1)).add (h w 2)).add (h q 3)).add (h t 4)
  refine hsum.congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, pow_zero, pow_one, one_mul]
  ring

private lemma integral_normal_poly (u v w q t : ℝ) :
    (∫ z : ℝ, (u + v*z + w*z^2 + q*z^3 + t*z^4) * normal z) =
      (u + w + 3*t) * normConst⁻¹ := by
  let f (c : ℝ) (n : ℕ) := fun z : ℝ => c*(z^n*normal z)
  have h (c : ℝ) (n : ℕ) : Integrable (f c n) := (integrable_normal_pow n).const_mul c
  have hfun : (fun z : ℝ => (u + v*z + w*z^2 + q*z^3 + t*z^4) * normal z) =
      f u 0 + f v 1 + f w 2 + f q 3 + f t 4 := by
    funext z
    simp only [f, Pi.add_apply, pow_zero, pow_one, one_mul]
    ring
  rw [hfun, integral_add' ((((h u 0).add (h v 1)).add (h w 2)).add (h q 3)) (h t 4),
    integral_add' (((h u 0).add (h v 1)).add (h w 2)) (h q 3),
    integral_add' ((h u 0).add (h v 1)) (h w 2), integral_add' (h u 0) (h v 1)]
  simp only [f, integral_const_mul, normal_zero, normal_two, normal_four,
    normal_odd 1 (by decide), normal_odd 3 (by decide)]
  ring

private lemma score_poly (u v w U V W z : ℝ) :
    (u + v*z + w*(z^2-1)) * (U + V*z + W*(z^2-1)) =
      (u-w)*(U-W) + (v*(U-W)+(u-w)*V)*z + (w*(U-W)+v*V+(u-w)*W)*z^2 +
      (w*V+v*W)*z^3 + w*W*z^4 := by ring

private def completeColumn (l a b e : ℝ) (r s : Fin 4) (k : ℕ) (x : ℝ) : ℝ :=
  joint l a b e k x * (score l a e k (zval a b e k x) r * score l a e k (zval a b e k x) s)

private lemma completeColumn_integral {l a b e : ℝ} (he : 0 < e) (k : ℕ) (r s : Fin 4) :
    Integrable (completeColumn l a b e r s k) ∧
    (∫ x, completeColumn l a b e r s k x) = prior l k *
      (coef0 l k r * coef0 l k s + coef1 a e k r * coef1 a e k s +
        2 * coef2 e r * coef2 e s) := by
  let u := coef0 l k r
  let v := coef1 a e k r
  let w := coef2 e r
  let U := coef0 l k s
  let V := coef1 a e k s
  let W := coef2 e s
  let f := fun z : ℝ => (u + v*z + w*(z^2-1)) * (U + V*z + W*(z^2-1)) * normal z
  have hf : Integrable f := by
    simp only [f, score_poly]
    exact integrable_normal_poly _ _ _ _ _
  have heq : completeColumn l a b e r s k =
      fun x => (prior l k * (normConst / e)) * f ((x-center a b k)/e) := by
    ext x
    rw [completeColumn, joint_normal he.ne']
    simp only [score, zval, center, f, u, v, w, U, V, W]
    ring
  rw [heq]
  refine ⟨(integrable_standardized hf he.ne' _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_standardized f he]
  have hf' : (∫ z, f z) = (u*U + v*V + 2*w*W) * normConst⁻¹ := by
    simp only [f, score_poly, integral_normal_poly]
    ring
  rw [hf']
  change _ = prior l k * (u*U + v*V + 2*w*W)
  field_simp [he.ne', normConst_pos.ne']

private lemma prior_centered_second {l : ℝ} (hl : 0 < l) :
    (∑' k : ℕ, prior l k * ((k : ℝ)/l - 1)^2) = 1/l := by
  have h (k : ℕ) : prior l k * ((k : ℝ)/l - 1)^2 =
      (l^2)⁻¹ * (prior l k * (k : ℝ)^2) + (-2/l) * (prior l k * (k : ℝ)) + prior l k := by
    field_simp [hl.ne']
    ring
  simp_rw [h]
  rw [((prior_second_summable hl).mul_left _ |>.add ((prior_first_summable hl).mul_left _)).tsum_add
    (prior_summable l), ((prior_second_summable hl).mul_left _).tsum_add
    ((prior_first_summable hl).mul_left _)]
  simp only [tsum_mul_left, prior_sum, prior_first hl, prior_second hl]
  field_simp [hl.ne']
  ring

private lemma full_integral {l a b e : ℝ} (hl : 0 < l) (ha : a ≠ 0) (he : 0 < e)
    (r s : Fin 4) : (∑' k, ∫ x, completeColumn l a b e r s k x) = fullMatrix l a e r s := by
  simp_rw [(completeColumn_integral he _ _ _).2]
  have h0 (c : ℝ) : (∑' k, prior l k * c) = c := by rw [tsum_mul_right, prior_sum, one_mul]
  have h1 (c : ℝ) : (∑' k : ℕ, prior l k * ((k : ℝ) * c)) = l*c := by
    simp_rw [← mul_assoc, tsum_mul_right, prior_first hl]
  have h2 (c : ℝ) : (∑' k : ℕ, prior l k * ((k : ℝ)^2 * c)) = (l^2+l)*c := by
    simp_rw [← mul_assoc, tsum_mul_right, prior_second hl]
  fin_cases r <;> fin_cases s <;>
    norm_num [coef0, coef1, coef2, fullMatrix, Matrix.of_apply, ← sq, prior_centered_second hl, h0]
  · refine (tsum_congr fun k => ?_).trans ((h2 (1/(a^4*e^2))).trans ?_)
    · field_simp [ha, he.ne']
    · ring
  · refine (tsum_congr fun k => ?_).trans ((h1 (-1/(a^2*e^2))).trans ?_)
    · field_simp [ha, he.ne']
    · field_simp [ha, he.ne']
  · refine (tsum_congr fun k => ?_).trans ((h1 (-1/(a^2*e^2))).trans ?_)
    · field_simp [ha, he.ne']
    · field_simp [ha, he.ne']
  · field_simp [he.ne']

private lemma abs_le_one_add_sq (z : ℝ) : |z| ≤ 1 + z^2 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z - 1/2), sq_nonneg (z + 1/2)]

private lemma score_bound {l a e k z C : ℝ} (hl : |l⁻¹| ≤ C) (ha : |(a^2*e)⁻¹| ≤ C)
    (he : |e⁻¹| ≤ C) (hC : 1 ≤ C) (r : Fin 4) :
    |score l a e k z r| ≤ C * (1+|k|) * (1+z^2) := by
  have hz : |z| ≤ 1 + z^2 := abs_le_one_add_sq z
  have hz' : |z^2 - 1| ≤ 1 + z^2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]
  have hs : 1 ≤ 1 + z^2 := by linarith [sq_nonneg z]
  have hk : 1 ≤ 1 + |k| := by linarith [abs_nonneg k]
  have hk' : |k| ≤ 1 + |k| := by linarith
  have hc : 0 ≤ C := by linarith
  fin_cases r <;> simp [score, coef0, coef1, coef2]
  · apply (abs_sub _ _).trans
    rw [div_eq_mul_inv, abs_mul, abs_one]
    calc
      |k| * |l⁻¹| + 1 ≤ |k| * C + C := by gcongr
      _ = C * (1+|k|) := by ring
      _ ≤ C * (1+|k|) * (1+z^2) := le_mul_of_one_le_right (by positivity) hs
  · rw [div_eq_mul_inv, abs_mul, abs_neg]
    calc
      |k| * |(a^2*e)⁻¹| * |z| ≤ (1+|k|) * C * (1+z^2) := by gcongr
      _ = C * (1+|k|) * (1+z^2) := by ring
  · rw [← abs_inv]
    calc
      |e⁻¹| * |z| ≤ C * (1+z^2) := by gcongr
      _ ≤ C * (1+|k|) * (1+z^2) := by gcongr; exact le_mul_of_one_le_right hc hk
  · rw [← abs_inv]
    calc
      |e⁻¹| * |z^2 - 1| ≤ C * (1+z^2) := by gcongr
      _ ≤ C * (1+|k|) * (1+z^2) := by gcongr; exact le_mul_of_one_le_right hc hk

private lemma normal_mul_one_add_sq (z : ℝ) : normal z * (1+z^2) ≤ 2 := by
  have h := Real.add_one_le_exp (z^2 / 2)
  have hh : 1 + z^2 ≤ 2 * Real.exp (z^2/2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hh (normal_pos z).le
  have h' : normal z * Real.exp (z^2/2) = 1 := by
    rw [normal, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  linarith only [hmul, show normal z * (2 * Real.exp (z^2 / 2)) = 2 by rw [← mul_left_comm, h', mul_one]]

private lemma normal_mul_one_add_sq_sq (z : ℝ) : normal z * (1+z^2)^2 ≤ 18 := by
  have h := Real.pow_div_factorial_le_exp (z^2 / 2) (by positivity) 2
  norm_num at h
  have hz : (1+z^2)^2 ≤ 2 + 2*z^4 := by nlinarith [sq_nonneg (z^2-1)]
  have he : z^4 ≤ 8 * Real.exp (z^2/2) := by nlinarith only [h]
  have he' : normal z * Real.exp (z^2/2) = 1 := by
    rw [normal, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hn := (normal_pos z).le
  calc
    normal z * (1+z^2)^2 ≤ normal z * (2 + 2*z^4) := by gcongr
    _ = 2 * normal z + 2 * (normal z * z^4) := by ring
    _ ≤ 2 * 1 + 2 * (normal z * (8 * Real.exp (z^2/2))) := by gcongr; exact normal_le_one z
    _ = _ := by rw [mul_left_comm (normal z) 8, he']; norm_num

private lemma prior_deriv {L : ℝ → ℝ} {d t : ℝ} (hd : HasDerivAt L d t) (hL : L t ≠ 0)
    (k : ℕ) : HasDerivAt (fun s => prior (L s) k) (prior (L t) k * ((k : ℝ)/L t - 1) * d) t := by
  have h := hd.neg.exp.mul ((hd.pow k).div_const (k.factorial : ℝ))
  apply h.congr_deriv
  have hp : (k : ℝ) * L t ^ (k-1) = L t ^ k * ((k : ℝ)/L t) := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; rw [pow_succ]; field_simp
  change (Real.exp (-L t) * (-d) * (L t ^ k / k.factorial) +
    Real.exp (-L t) * (((k : ℝ) * L t ^ (k-1) * d) / k.factorial)) = _
  rw [hp, prior]
  ring


private lemma joint_deriv {L A B E : ℝ → ℝ} {dl da db de t x : ℝ}
    (hL : HasDerivAt L dl t) (hA : HasDerivAt A da t) (hB : HasDerivAt B db t)
    (hE : HasDerivAt E de t) (hl : L t ≠ 0) (ha : A t ≠ 0) (he : E t ≠ 0) (k : ℕ) :
    HasDerivAt (fun s => joint (L s) (A s) (B s) (E s) k x)
      (joint (L t) (A t) (B t) (E t) k x *
        (dl * ((k : ℝ)/L t - 1) +
          ((db - k * da/(A t)^2) / E t) * zval (A t) (B t) (E t) k x +
          de / E t * ((zval (A t) (B t) (E t) k x)^2 - 1))) t := by
  have hM := hB.add ((hasDerivAt_const t (k : ℝ)).div hA ha)
  have hY := (hasDerivAt_const t x).sub hM
  have hZ := hY.div hE he
  have hN := normal_deriv hZ
  have hC := (hasDerivAt_const t normConst).div hE he
  have h := ((prior_deriv hL hl k).mul hC).mul hN
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [joint_normal he]
    simp only [zval, Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.mul_apply]
    field_simp [he, ha]
    ring
  · filter_upwards [hE.continuousAt.eventually_ne he] with s hs
    change joint (L s) (A s) (B s) (E s) k x =
      prior (L s) k * (normConst / E s) * normal (zval (A s) (B s) (E s) k x)
    exact joint_normal hs _ _ _ _ _

private def jointScore (l a b e : ℝ) (r : Fin 4) (k : ℕ) (x : ℝ) : ℝ :=
  joint l a b e k x * score l a e k (zval a b e k x) r

private lemma joint_deriv_coord {l a b e x t : ℝ} (r : Fin 4) (k : ℕ)
    (hl : l+t*coord r 0 ≠ 0) (ha : a+t*coord r 1 ≠ 0) (he : e+t*coord r 3 ≠ 0) :
    HasDerivAt (fun s => joint (l+s*coord r 0) (a+s*coord r 1) (b+s*coord r 2)
        (e+s*coord r 3) k x)
      (jointScore (l+t*coord r 0) (a+t*coord r 1) (b+t*coord r 2) (e+t*coord r 3) r k x) t := by
  have hd (p c : ℝ) : HasDerivAt (fun s => p+s*c) c t := by
    simpa using ((hasDerivAt_id t).mul_const c).const_add p
  apply (joint_deriv (x := x) (hd l _) (hd a _) (hd b _) (hd e _) hl ha he k).congr_deriv
  fin_cases r <;> norm_num [jointScore, score, coef0, coef1, coef2, coord, Fin.ext_iff, div_div, neg_div]

private lemma joint_le {l a b e x : ℝ} (hl : 0 < l) (he : 0 < e) (k : ℕ) :
    joint l a b e k x ≤ prior l k * (normConst/e) := by
  rw [joint_normal he.ne']
  exact mul_le_of_le_one_right (by positivity [normConst_pos, prior_pos hl k]) (normal_le_one _)

private lemma joint_summable {l a b e x : ℝ} (hl : 0 < l) (he : 0 < e) :
    Summable (fun k : ℕ => joint l a b e k x) :=
  Summable.of_nonneg_of_le (fun k => (joint_pos hl he k x).le)
    (fun k => joint_le hl he k) ((prior_summable l).mul_right _)

private lemma marginal_pos {l a b e x : ℝ} (hl : 0 < l) (he : 0 < e) : 0 < marginal l a b e x :=
  (joint_pos hl he 0 x).trans_le ((joint_summable hl he).le_tsum 0 fun k _ =>
    (joint_pos hl he k x).le)

private lemma jointScore_bound {l a b e x C : ℝ} (hl : 0 < l) (he : 0 < e)
    (hl' : |l⁻¹| ≤ C) (ha' : |(a^2*e)⁻¹| ≤ C) (he' : |e⁻¹| ≤ C) (hC : 1 ≤ C)
    (r : Fin 4) (k : ℕ) : |jointScore l a b e r k x| ≤
      (prior l k * (normConst/e)) * (2*C*(1+k)) := by
  let z := zval a b e k x
  have hn := (normal_pos z).le
  have hp := (prior_pos hl k).le
  have hnorm := normConst_pos
  have hc : 0 ≤ C := by linarith
  rw [jointScore, abs_mul, abs_of_pos (joint_pos hl he k x), joint_normal he.ne']
  change prior l k * (normConst/e) * normal z * |score l a e k z r| ≤ _
  calc
    _ ≤ prior l k * (normConst/e) * normal z * (C*(1+(k:ℝ))*(1+z^2)) := by
      gcongr
      simpa using score_bound (k := (k:ℝ)) (z := z) hl' ha' he' hC r
    _ = prior l k * (normConst/e) * (C*(1+k)*(normal z*(1+z^2))) := by ring
    _ ≤ _ := by
      rw [show 2*C*(1+(k:ℝ)) = C*(1+k)*2 by ring]
      gcongr
      exact normal_mul_one_add_sq z

private lemma completeColumn_bound {l a b e x C : ℝ} (hl : 0 < l) (he : 0 < e)
    (hl' : |l⁻¹| ≤ C) (ha' : |(a^2*e)⁻¹| ≤ C) (he' : |e⁻¹| ≤ C) (hC : 1 ≤ C)
    (r s : Fin 4) (k : ℕ) : |completeColumn l a b e r s k x| ≤
      (prior l k * (normConst/e)) * (18*C^2*(1+k)^2) := by
  let z := zval a b e k x
  have hn := (normal_pos z).le
  have hp := (prior_pos hl k).le
  have hnorm := normConst_pos
  have hc : 0 ≤ C := by linarith
  rw [completeColumn, abs_mul, abs_mul, abs_of_pos (joint_pos hl he k x), joint_normal he.ne']
  change prior l k * (normConst/e) * normal z * (|score l a e k z r| * |score l a e k z s|) ≤ _
  have hb (i : Fin 4) : |score l a e k z i| ≤ C*(1+(k:ℝ))*(1+z^2) := by
    simpa using score_bound (k := (k:ℝ)) (z := z) hl' ha' he' hC i
  calc
    _ ≤ prior l k * (normConst/e) * normal z *
        ((C*(1+(k:ℝ))*(1+z^2))*(C*(1+(k:ℝ))*(1+z^2))) := by gcongr <;> apply hb
    _ = prior l k * (normConst/e) * (C^2*(1+k)^2*(normal z*(1+z^2)^2)) := by ring
    _ ≤ _ := by
      rw [show 18*C^2*(1+(k:ℝ))^2 = C^2*(1+k)^2*18 by ring]
      gcongr
      exact normal_mul_one_add_sq_sq z

private lemma exists_score_bound (l a e : ℝ) :
    ∃ C : ℝ, |l⁻¹| ≤ C ∧ |(a^2*e)⁻¹| ≤ C ∧ |e⁻¹| ≤ C ∧ 1 ≤ C := by
  refine ⟨1 + |l⁻¹| + |(a^2*e)⁻¹| + |e⁻¹|, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg l⁻¹, abs_nonneg (a^2*e)⁻¹, abs_nonneg e⁻¹]

private lemma jointScore_summable {l a b e x : ℝ} (hl : 0 < l) (he : 0 < e) (r : Fin 4) :
    Summable (fun k : ℕ => jointScore l a b e r k x) := by
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := exists_score_bound l a e
  apply ((prior_poly hl 1).mul_left (normConst/e*(2*C))).of_norm_bounded
  intro k
  convert jointScore_bound (a := a) (b := b) (x := x) hl he h₁ h₂ h₃ h₄ r k using 1
  · rfl
  · ring

private lemma completeColumn_summable {l a b e x : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) :
    Summable (fun k : ℕ => completeColumn l a b e r s k x) := by
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := exists_score_bound l a e
  apply ((prior_poly hl 2).mul_left (normConst/e*(18*C^2))).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs]
  convert completeColumn_bound (a := a) (b := b) (x := x) hl he h₁ h₂ h₃ h₄ r s k using 1
  ring

private def avgScore (l a b e x : ℝ) (r : Fin 4) : ℝ :=
  (∑' k, jointScore l a b e r k x) / marginal l a b e x

private lemma coord_abs (r s : Fin 4) : |coord r s| ≤ 1 := by
  unfold coord
  split <;> norm_num

/- The component derivatives are uniformly summable on a small parameter interval. -/
private lemma observed_score {l a b e : ℝ} (hl : 0 < l) (ha : a ≠ 0) (he : 0 < e)
    (x : ℝ) (r : Fin 4) : obsPartial l a b e x r = avgScore l a b e x r := by
  let δ := min l (min |a| e) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδl : δ ≤ l/2 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hδa : δ ≤ |a|/2 := div_le_div_of_nonneg_right ((min_le_right ..).trans (min_le_left ..)) (by norm_num)
  have hδe : δ ≤ e/2 := div_le_div_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) (by norm_num)
  let L := fun t : ℝ => l+t*coord r 0
  let A := fun t : ℝ => a+t*coord r 1
  let B := fun t : ℝ => b+t*coord r 2
  let E := fun t : ℝ => e+t*coord r 3
  have hb (t : ℝ) (ht : t ∈ Set.Ioo (-δ) δ) (i : Fin 4) : |t*coord r i| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (coord_abs r i)).trans
      (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  have hL (t) (ht : t ∈ Set.Ioo (-δ) δ) : l/2 ≤ L t ∧ L t ≤ 2*l := by
    have h := abs_le.mp (hb t ht 0)
    dsimp [L]
    constructor <;> linarith
  have hA (t) (ht : t ∈ Set.Ioo (-δ) δ) : |a|/2 ≤ |A t| := by
    have h := abs_sub_abs_le_abs_sub a (A t)
    have heq : a-A t = -(t*coord r 1) := by dsimp [A]; ring
    rw [heq, abs_neg] at h
    linarith [hb t ht 1]
  have hE (t) (ht : t ∈ Set.Ioo (-δ) δ) : e/2 ≤ E t := by
    have h := (abs_le.mp (hb t ht 3)).1
    dsimp [E]
    linarith
  let ca := ((|a|/2)^2 * (e/2))⁻¹
  let cl := (l/2)⁻¹
  let ce := (e/2)⁻¹
  let C := 1 + ca + cl + ce
  have hca : 0 ≤ ca := by dsimp [ca]; positivity
  have hcl : 0 ≤ cl := by dsimp [cl]; positivity
  have hce : 0 ≤ ce := by dsimp [ce]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith
  let U := normConst * ce * Real.exp (4*l) * (2*C)
  have hdom (k t) (ht : t ∈ Set.Ioo (-δ) δ) :
      ‖jointScore (L t) (A t) (B t) (E t) r k x‖ ≤ U * ((1/2 : ℝ)^k * (1+k)) := by
    have hlt : 0 < L t := (by positivity : 0 < l/2).trans_le (hL t ht).1
    have het : 0 < E t := (by positivity : 0 < e/2).trans_le (hE t ht)
    have h₁ : |(L t)⁻¹| ≤ cl := by
      rw [abs_of_pos (inv_pos.mpr hlt)]
      exact (inv_le_inv₀ hlt (by positivity)).2 (hL t ht).1
    have h₃ : |(E t)⁻¹| ≤ ce := by
      rw [abs_of_pos (inv_pos.mpr het)]
      exact (inv_le_inv₀ het (by positivity)).2 (hE t ht)
    have hpos : 0 < (|a|/2)^2*(e/2) := by positivity
    have hden : (|a|/2)^2*(e/2) ≤ (A t)^2 * E t := by
      rw [← sq_abs (A t)]
      gcongr
      · exact hA t ht
      · exact hE t ht
    have h₂ : |((A t)^2*E t)⁻¹| ≤ ca := by
      have hp := hpos.trans_le hden
      rw [abs_of_pos (inv_pos.mpr hp)]
      exact (inv_le_inv₀ hp hpos).2 hden
    rw [Real.norm_eq_abs]
    refine (jointScore_bound (b := B t) (x := x) hlt het (h₁.trans ?_) (h₂.trans ?_)
      (h₃.trans ?_) hC r k).trans ?_
    · dsimp [C]; linarith
    · dsimp [C]; linarith
    · dsimp [C]; linarith
    · have hpr := prior_geometric hlt.le (hL t ht).2 k
      have hn := normConst_pos
      have hc : 0 ≤ C := by linarith
      calc
        _ ≤ (Real.exp (2*(2*l)) * (1/2)^k * (normConst * ce)) * (2*C*(1+k)) := by
          rw [div_eq_mul_inv]
          gcongr
          exact (le_abs_self _).trans h₃
        _ = _ := by dsimp [U]; simp only [show 2*(2*l) = 4*l by ring]; ring
  have hAne (t) (ht : t ∈ Set.Ioo (-δ) δ) : A t ≠ 0 := by
    have hp : 0 < |A t| := (by positivity : 0 < |a|/2).trans_le (hA t ht)
    exact abs_pos.mp hp
  have h0 : 0 ∈ Set.Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  have hbase : Summable (fun k : ℕ => joint (L 0) (A 0) (B 0) (E 0) k x) := by
    simpa [L, A, B, E] using (joint_summable (a := a) (b := b) (x := x) hl he)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ => U * ((1/2 : ℝ)^k * (1+k)))
    (by simpa only [pow_one] using (summable_geometric_poly 1).mul_left U)
    isOpen_Ioo (convex_Ioo (-δ) δ).isPreconnected
    (fun k t ht => joint_deriv_coord (l := l) (a := a) (b := b) (e := e) (x := x) r k
      ((by positivity : 0 < l/2).trans_le (hL t ht).1).ne' (hAne t ht)
      ((by positivity : 0 < e/2).trans_le (hE t ht)).ne') hdom h0 hbase h0
  have hd' : HasDerivAt (fun t => marginal (L t) (A t) (B t) (E t) x)
      (∑' k, jointScore l a b e r k x) 0 := by
    simpa [L, A, B, E, marginal] using hd
  have hm : marginal (L 0) (A 0) (B 0) (E 0) x ≠ 0 := by
    simpa [L, A, B, E] using (marginal_pos (a := a) (b := b) (x := x) hl he).ne'
  simpa [obsPartial, avgScore, L, A, B, E] using (hd'.log hm).deriv

private lemma integrable_nonneg_series {F : ℕ → ℝ → ℝ} (hF : ∀ k, Measurable (F k))
    (hi : ∀ k, Integrable (F k)) (hn : ∀ k x, 0 ≤ F k x)
    (hs : ∀ x, Summable (fun k => F k x)) (ht : Summable (fun k => ∫ x, F k x)) :
    Integrable (fun x => ∑' k, F k x) := by
  refine ⟨(Measurable.tsum hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm (f := fun x => ∑' k, F k x)).2 ?_⟩
  have hpoint (x : ℝ) : ENNReal.ofReal ‖∑' k, F k x‖ = ∑' k, ENNReal.ofReal (F k x) := by
    rw [Real.norm_of_nonneg (tsum_nonneg (fun k => hn k x)),
      ENNReal.ofReal_tsum_of_nonneg (fun k => hn k x) (hs x)]
  simp_rw [hpoint]
  rw [lintegral_tsum (fun k => (hF k).ennreal_ofReal.aemeasurable)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hn _))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hn k)) ht]
  exact ENNReal.ofReal_lt_top

private lemma integrable_poly_normal : Integrable (fun y : ℝ => (1+y^2)^2 * normal y) := by
  refine (integrable_normal_poly 1 0 2 0 1).congr (ae_of_all _ fun y => ?_)
  ring

private lemma score_measurable (l a e : ℝ) (r : Fin 4) {k z : ℝ → ℝ}
    (hk : Measurable k) (hz : Measurable z) : Measurable (fun x => score l a e (k x) (z x) r) := by
  fin_cases r <;> simp [score, coef0, coef1, coef2] <;> fun_prop

private lemma joint_measurable (l a b e : ℝ) (k : ℕ) : Measurable (joint l a b e k) := by
  unfold joint gauss
  fun_prop

private lemma zval_measurable (a b e : ℝ) {k : ℝ → ℝ} (hk : Measurable k) :
    Measurable (fun x => zval a b e (k x) x) := by
  unfold zval
  fun_prop

private lemma jointScore_measurable (l a b e : ℝ) (r : Fin 4) (k : ℕ) :
    Measurable (jointScore l a b e r k) :=
  (joint_measurable l a b e k).mul (score_measurable l a e r measurable_const
    (zval_measurable a b e measurable_const))

private lemma completeColumn_measurable (l a b e : ℝ) (r s : Fin 4) (k : ℕ) :
    Measurable (completeColumn l a b e r s k) :=
  (joint_measurable l a b e k).mul ((score_measurable l a e r measurable_const
    (zval_measurable a b e measurable_const)).mul (score_measurable l a e s measurable_const
    (zval_measurable a b e measurable_const)))

private lemma marginal_measurable (l a b e : ℝ) : Measurable (marginal l a b e) :=
  Measurable.tsum (joint_measurable l a b e)

private lemma avgScore_measurable (l a b e : ℝ) (r : Fin 4) :
    Measurable (fun x => avgScore l a b e x r) :=
  (Measurable.tsum (jointScore_measurable l a b e r)).div (marginal_measurable l a b e)

private lemma completeColumn_integral_norm_summable {l a b e : ℝ} (hl : 0 < l) (he : 0 < e)
    (r s : Fin 4) : Summable (fun k => ∫ x, ‖completeColumn l a b e r s k x‖) := by
  obtain ⟨C, h₁, h₂, h₃, h₄⟩ := exists_score_bound l a e
  let f := fun y : ℝ => (1+y^2)^2 * normal y
  let K := normConst * C^2 * ∫ z, f z
  have hnorm := normConst_pos
  have hC : 0 ≤ C := by linarith
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
    (fun k => ?_) ((prior_poly hl 2).mul_left K)
  let c := (prior l k * (normConst/e)) * (C^2 * (1+(k:ℝ))^2)
  have hi := (integrable_standardized integrable_poly_normal he.ne' (center a b k)).const_mul c
  calc
    _ ≤ ∫ x, c * f ((x-center a b k)/e) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi
      filter_upwards with x
      let z := zval a b e k x
      have hp := (prior_pos hl k).le
      have hn := (normal_pos z).le
      have hb (i : Fin 4) : |score l a e k z i| ≤ C*(1+(k:ℝ))*(1+z^2) := by
        simpa using score_bound (k := (k:ℝ)) (z := z) h₁ h₂ h₃ h₄ i
      rw [Real.norm_eq_abs, completeColumn, abs_mul, abs_mul, abs_of_pos (joint_pos hl he k x),
        joint_normal he.ne']
      change _ ≤ c * f z
      calc
        _ ≤ prior l k * (normConst/e) * normal z *
            ((C*(1+(k:ℝ))*(1+z^2))*(C*(1+(k:ℝ))*(1+z^2))) := by gcongr <;> apply hb
        _ = c * f z := by dsimp [c, f]; ring
    _ = _ := by
      rw [integral_const_mul, integral_standardized f he]
      dsimp [c, K]
      field_simp [he.ne']

private lemma completeColumn_nonneg {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r : Fin 4)
    (k : ℕ) (x : ℝ) : 0 ≤ completeColumn l a b e r r k x := by
  exact mul_nonneg (joint_pos hl he k x).le (mul_self_nonneg _)

private lemma complete_diag_integrable {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r : Fin 4) :
    Integrable (fun x => ∑' k, completeColumn l a b e r r k x) := by
  refine integrable_nonneg_series (completeColumn_measurable l a b e r r)
    (fun k => (completeColumn_integral he k r r).1) (completeColumn_nonneg hl he r)
    (fun x => completeColumn_summable (a := a) (b := b) (x := x) hl he r r) ?_
  simpa only [Real.norm_of_nonneg (completeColumn_nonneg hl he r _ _)] using
    (completeColumn_integral_norm_summable (a := a) (b := b) hl he r r)

private lemma abs_mul_le_sq_add_sq (x y : ℝ) : |x*y| ≤ x*x + y*y := by
  rw [abs_mul, ← sq x, ← sq y, ← sq_abs x, ← sq_abs y]
  nlinarith [sq_nonneg (|x|-|y|), sq_nonneg |x|, sq_nonneg |y|]

private lemma weighted_abs_le {p u v : ℝ} (hp : 0 ≤ p) :
    |p*(u*v)| ≤ p*(u*u) + p*(v*v) := by
  rw [abs_mul, abs_of_nonneg hp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_sq_add_sq u v) hp

private lemma abs_tsum_le_tsum {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ k, |f k| ≤ g k) : |∑' k, f k| ≤ ∑' k, g k := by
  calc
    |∑' k, f k| ≤ ∑' k, |f k| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f)
        (by simpa only [Real.norm_eq_abs] using hf.abs)
    _ ≤ _ := Summable.tsum_le_tsum h hf.abs hg

private lemma complete_integrable {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) :
    Integrable (fun x => ∑' k, completeColumn l a b e r s k x) := by
  refine ((complete_diag_integrable (a := a) (b := b) hl he r).add
    (complete_diag_integrable (a := a) (b := b) hl he s)).mono' (Measurable.tsum
      (completeColumn_measurable l a b e r s)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, ← (completeColumn_summable (a := a) (b := b) (x := x) hl he r r).tsum_add
    (completeColumn_summable (a := a) (b := b) (x := x) hl he s s)]
  apply abs_tsum_le_tsum (completeColumn_summable hl he r s)
    ((completeColumn_summable hl he r r).add (completeColumn_summable hl he s s))
  intro k
  exact weighted_abs_le (u := score l a e k (zval a b e k x) r)
    (v := score l a e k (zval a b e k x) s) (joint_pos hl he k x).le

/- Centering each complete score at its posterior mean gives the missing information. -/
private def residualColumn (l a b e : ℝ) (r s : Fin 4) (k : ℕ) (x u v : ℝ) : ℝ :=
  joint l a b e k x * ((score l a e k (zval a b e k x) r - u) *
    (score l a e k (zval a b e k x) s - v))

private lemma residual_sum {l a b e x : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) (u v : ℝ) :
    Summable (fun k => residualColumn l a b e r s k x u v) ∧
    (∑' k, residualColumn l a b e r s k x u v) =
      (∑' k, completeColumn l a b e r s k x) - u * (∑' k, jointScore l a b e s k x) -
      v * (∑' k, jointScore l a b e r k x) + (u*v) * marginal l a b e x := by
  have h (k : ℕ) : residualColumn l a b e r s k x u v =
      completeColumn l a b e r s k x - u * jointScore l a b e s k x -
        v * jointScore l a b e r k x + (u*v) * joint l a b e k x := by
    unfold residualColumn completeColumn jointScore
    ring
  have a₀ := completeColumn_summable (a := a) (b := b) (x := x) hl he r s
  have a₁ := (jointScore_summable (a := a) (b := b) (x := x) hl he s).mul_left u
  have a₂ := (jointScore_summable (a := a) (b := b) (x := x) hl he r).mul_left v
  have a₃ := (joint_summable (a := a) (b := b) (x := x) hl he).mul_left (u*v)
  simp_rw [h]
  refine ⟨((a₀.sub a₁).sub a₂).add a₃, ?_⟩
  rw [((a₀.sub a₁).sub a₂).tsum_add a₃, (a₀.sub a₁).tsum_sub a₂, a₀.tsum_sub a₁]
  simp only [tsum_mul_left, marginal]

private def missingDensity (l a b e : ℝ) (r s : Fin 4) (x : ℝ) : ℝ :=
  ∑' k, residualColumn l a b e r s k x (avgScore l a b e x r) (avgScore l a b e x s)

private lemma missingDensity_eq {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) (x : ℝ) :
    missingDensity l a b e r s x = (∑' k, completeColumn l a b e r s k x) -
      marginal l a b e x * (avgScore l a b e x r * avgScore l a b e x s) := by
  rw [missingDensity, (residual_sum hl he r s _ _).2]
  unfold avgScore
  field_simp [(marginal_pos hl he : 0 < marginal l a b e x).ne']
  ring

private lemma missingDensity_diag_nonneg {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r : Fin 4) (x : ℝ) :
    0 ≤ missingDensity l a b e r r x := by
  refine tsum_nonneg fun k => ?_
  exact mul_nonneg (joint_pos hl he k x).le (mul_self_nonneg _)

private lemma missingDensity_min {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r : Fin 4) (x u : ℝ) :
    missingDensity l a b e r r x ≤ ∑' k, residualColumn l a b e r r k x u u := by
  have h : (∑' k, residualColumn l a b e r r k x u u) = missingDensity l a b e r r x +
      marginal l a b e x * (avgScore l a b e x r - u)^2 := by
    rw [(residual_sum hl he r r u u).2, missingDensity_eq hl he]
    unfold avgScore
    field_simp [(marginal_pos hl he : 0 < marginal l a b e x).ne']
    ring
  rw [h]
  exact le_add_of_nonneg_right (by positivity [marginal_pos (a := a) (b := b) (x := x) hl he])

private lemma missingDensity_abs {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) (x : ℝ) :
    |missingDensity l a b e r s x| ≤ missingDensity l a b e r r x + missingDensity l a b e s s x := by
  let u := avgScore l a b e x r
  let v := avgScore l a b e x s
  have hr := (residual_sum (a := a) (b := b) (x := x) hl he r r u u).1
  have hs := (residual_sum (a := a) (b := b) (x := x) hl he s s v v).1
  have hrs := (residual_sum (a := a) (b := b) (x := x) hl he r s u v).1
  change |∑' k, residualColumn l a b e r s k x u v| ≤
    (∑' k, residualColumn l a b e r r k x u u) + ∑' k, residualColumn l a b e s s k x v v
  rw [← hr.tsum_add hs]
  apply abs_tsum_le_tsum hrs (hr.add hs)
  intro k
  exact weighted_abs_le (u := score l a e k (zval a b e k x) r - u)
    (v := score l a e k (zval a b e k x) s - v) (joint_pos hl he k x).le

private lemma obs_integrable {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) :
    Integrable (fun x => marginal l a b e x * (avgScore l a b e x r * avgScore l a b e x s)) := by
  have h (i : Fin 4) (x : ℝ) : marginal l a b e x * (avgScore l a b e x i * avgScore l a b e x i) ≤
      ∑' k, completeColumn l a b e i i k x := by
    have h := missingDensity_diag_nonneg hl he i x (a := a) (b := b)
    rwa [missingDensity_eq hl he, sub_nonneg] at h
  refine ((complete_diag_integrable (a := a) (b := b) hl he r).add
      (complete_diag_integrable (a := a) (b := b) hl he s)).mono'
    ((marginal_measurable l a b e).mul ((avgScore_measurable l a b e r).mul
      (avgScore_measurable l a b e s))).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (weighted_abs_le (marginal_pos hl he).le).trans (add_le_add (h r x) (h s x))

private lemma missing_integrable {l a b e : ℝ} (hl : 0 < l) (he : 0 < e) (r s : Fin 4) :
    Integrable (missingDensity l a b e r s) := by
  simp only [show missingDensity l a b e r s = _ from funext (missingDensity_eq hl he r s)]
  exact (complete_integrable hl he r s).sub (obs_integrable hl he r s)

private lemma missing_information {l a b e : ℝ} (hl : 0 < l) (ha : a ≠ 0) (he : 0 < e)
    (r s : Fin 4) : fullMatrix l a e r s - obsFisher l a b e r s =
      ∫ x, missingDensity l a b e r s x := by
  simp only [missingDensity_eq hl he, obsFisher, observed_score hl ha he]
  rw [integral_sub (complete_integrable hl he r s) (obs_integrable hl he r s),
    ← integral_tsum_of_summable_integral_norm (fun k => (completeColumn_integral he k r s).1)
      (completeColumn_integral_norm_summable hl he r s), full_integral hl ha he]

private def raw (a b k x : ℝ) : ℝ := x - (b+k/a)
private def gap (a : ℝ) : ℝ := |1/a|
private def rate (a : ℝ) : ℝ := (1/a)^2/8
/- The nearest integer agrees with the count whenever the noise is less than half the grid spacing. -/
private def roundCount (a b x : ℝ) : ℝ := (⌊a*(x-b)+1/2⌋ : ℤ)

private lemma round_error (a b x : ℝ) : |a*(x-b) - roundCount a b x| ≤ 1/2 := by
  have h₁ := Int.floor_le (a*(x-b)+1/2)
  have h₂ := Int.lt_floor_add_one (a*(x-b)+1/2)
  unfold roundCount
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma raw_abs {a : ℝ} (ha : a ≠ 0) (b k x : ℝ) :
    |raw a b k x| = gap a * |a*(x-b)-k| := by
  unfold gap
  rw [← abs_mul]
  congr 1
  unfold raw
  field_simp
  ring

private lemma round_tail {a : ℝ} (ha : a ≠ 0) (b x : ℝ) (k : ℕ)
    (hk : roundCount a b x ≠ k) : gap a / 2 ≤ |raw a b k x| := by
  rw [raw_abs ha]
  have h : 1/2 ≤ |a*(x-b)-(k:ℝ)| := by
    by_contra! h
    apply hk
    have hb := abs_lt.mp h
    have hf : ⌊a*(x-b)+1/2⌋ = (k : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [roundCount, hf, Int.cast_natCast]
  calc
    gap a / 2 = gap a * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)

private lemma round_raw {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    |raw a b (roundCount a b x) x| ≤ gap a / 2 := by
  rw [raw_abs ha]
  calc
    _ ≤ gap a * (1/2) := mul_le_mul_of_nonneg_left (round_error a b x) (abs_nonneg _)
    _ = _ := by ring

private lemma round_size {a : ℝ} (ha : a ≠ 0) (b x : ℝ) (k : ℕ) :
    1+|roundCount a b x| ≤ (2+|a|) * (1+k) * (1+(raw a b k x)^2) := by
  let y := raw a b k x
  let j := roundCount a b x
  have h1 : |j| ≤ |a*(x-b)| + 1/2 := by
    have h := abs_sub_abs_le_abs_sub j (a*(x-b))
    rw [abs_sub_comm] at h
    linarith [round_error a b x]
  have h2 : a*(x-b) = a*y+k := by dsimp [y, raw]; field_simp; ring
  have hy : 1 ≤ 1+y^2 := by linarith [sq_nonneg y]
  have hk : 1 ≤ (1+(k:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hky : 1 ≤ (1+(k:ℝ))*(1+y^2) := one_le_mul_of_one_le_of_one_le hk hy
  have ha' := abs_nonneg a
  calc
    _ ≤ (1+(k:ℝ)) + (1+|a| * (1+y^2)) := by
      rw [h2] at h1
      have hh := abs_add_le (a*y) (k:ℝ)
      rw [abs_mul, show |(k:ℝ)| = (k:ℝ) from abs_of_nonneg (Nat.cast_nonneg k)] at hh
      linarith [mul_le_mul_of_nonneg_left (abs_le_one_add_sq y) ha']
    _ ≤ (1+(k:ℝ))*(1+y^2) + (1 + |a| * ((1+(k:ℝ))*(1+y^2))) := by
      gcongr
      · exact le_mul_of_one_le_right (by positivity) hy
      · exact le_mul_of_one_le_left (by positivity) hk
    _ ≤ _ := by
      change _ ≤ (2+|a|)*(1+(k:ℝ))*(1+y^2)
      nlinarith only [hky]

private lemma scaled_score {l a e M : ℝ} (he : 0 < e) (h1 : e ≤ 1) (k y : ℝ)
    (hM : 1 ≤ M) (hL : |l⁻¹| ≤ M) (hA : |(a^2)⁻¹| ≤ M) (r : Fin 4) :
    |score l a e k (y/e) r| ≤ M/e^3 * (1+|k|) * (1+y^2) := by
  have hpos : 0 < M := by linarith
  have ht : M ≤ M/e := (le_div_iff₀ he).2 (by nlinarith only [mul_le_mul_of_nonneg_left h1 hpos.le])
  have hA' : |(a^2*e)⁻¹| ≤ M/e := by
    rw [mul_inv, abs_mul, abs_of_pos (inv_pos.mpr he), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hA he.le
  have hE : |e⁻¹| ≤ M/e := by
    rw [abs_of_pos (inv_pos.mpr he), ← one_div]
    exact div_le_div_of_nonneg_right hM he.le
  have hpow : e^2 ≤ 1 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr h1)]
  have hy : 1 + (y/e)^2 ≤ (1+y^2)/e^2 := by
    rw [div_pow, le_div_iff₀ (by positivity : 0 < e^2)]
    field_simp [he.ne']
    nlinarith only [hpow, mul_le_mul_of_nonneg_right hpow (sq_nonneg e)]
  calc
    _ ≤ (M/e) * (1+|k|) * (1+(y/e)^2) := score_bound (hL.trans ht) hA' hE (hM.trans ht) r
    _ ≤ (M/e) * (1+|k|) * ((1+y^2)/e^2) := by gcongr
    _ = _ := by field_simp [he.ne']

private lemma normal_tail {a e y : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hy : gap a/2 ≤ |y|) : normal (y/e) ≤ Real.exp (rate a) * Real.exp (-rate a/e^2) * normal y := by
  have hd : 0 ≤ gap a := abs_nonneg _
  have hd' : gap a ^ 2 = (1/a)^2 := sq_abs _
  have he' : e^2 ≤ 1 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have ht : 0 ≤ 1/e^2-1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity : 0 < e^2), one_mul]
    exact he'
  have hx : gap a ^ 2 / 4 ≤ y^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ gap a/2) hy 2
    rw [sq_abs] at h
    nlinarith
  rw [normal, normal, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ = -y^2*(1/e^2-1)/2 - y^2/2 := by
      field_simp [he.ne']
      ring
    _ ≤ -(gap a ^ 2/4)*(1/e^2-1)/2 - y^2/2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hx ht]
    _ = _ := by rw [hd']; unfold rate; ring

private def upperEnvelope (l a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (prior l k * (1+k)^2) * ((1+(raw a b k x)^2)^2 * normal (raw a b k x))

private lemma upperEnvelope_nonneg {l : ℝ} (hl : 0 < l) (a b : ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ upperEnvelope l a b k x := by
  unfold upperEnvelope
  positivity [prior_pos hl k, normal_pos (raw a b k x)]

private lemma upperEnvelope_summable {l : ℝ} (hl : 0 < l) (a b x : ℝ) :
    Summable (fun k => upperEnvelope l a b k x) := by
  refine Summable.of_nonneg_of_le (fun k => upperEnvelope_nonneg hl a b k x) (fun k => ?_)
    ((prior_poly hl 2).mul_right 18)
  unfold upperEnvelope
  rw [mul_comm ((1 + raw a b (k:ℝ) x ^ 2)^2)]
  exact mul_le_mul_of_nonneg_left (normal_mul_one_add_sq_sq _) (by positivity [prior_pos hl k])

private lemma upperEnvelope_integrable {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    Integrable (fun x => ∑' k, upperEnvelope l a b k x) := by
  let f := fun y : ℝ => (1+y^2)^2 * normal y
  have hf : Integrable f := integrable_poly_normal
  refine integrable_nonneg_series (fun k => ?_) (fun k => ?_)
    (fun k x => upperEnvelope_nonneg hl a b k x) (upperEnvelope_summable hl a b) ?_
  · unfold upperEnvelope raw normal
    fun_prop
  · exact (((measurePreserving_sub_right volume (b+(k:ℝ)/a)).integrable_comp
      hf.aestronglyMeasurable).2 hf).const_mul _
  · have h (k : ℕ) : (∫ x, upperEnvelope l a b k x) =
        (prior l k * (1+k)^2) * ∫ y, f y := by
      change (∫ x, (prior l k * (1+(k:ℝ))^2) * f (x-(b+(k:ℝ)/a))) = _
      rw [integral_const_mul, integral_sub_right_eq_self]
    simp_rw [h]
    exact (prior_poly hl 2).mul_right _

private lemma upper_diag {l a : ℝ} (hl : 0 < l) (ha : a ≠ 0) (b : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (e : ℝ), 0 < e → e ≤ 1 → ∀ r : Fin 4,
      (∫ x, missingDensity l a b e r r x) ≤ K/e^7 * Real.exp (-rate a/e^2) := by
  let M := 1 + |l⁻¹| + |(a^2)⁻¹|
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg l⁻¹, abs_nonneg (a^2)⁻¹]
  have hL : |l⁻¹| ≤ M := by dsimp [M]; linarith [abs_nonneg (a^2)⁻¹]
  have hA : |(a^2)⁻¹| ≤ M := by dsimp [M]; linarith [abs_nonneg l⁻¹]
  let Q := M * (2+|a|) * (1+(gap a/2)^2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hMQ : M ≤ Q := by
    have hm : 0 ≤ M := by linarith
    dsimp [Q]
    calc
      M ≤ M*(2+|a|) := le_mul_of_one_le_right hm (by linarith [abs_nonneg a])
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg (gap a/2)])
  let P := normConst * Real.exp (rate a) * (4*Q^2)
  let I := ∫ x, ∑' k, upperEnvelope l a b k x
  have hP : 0 < P := by dsimp [P]; positivity [normConst_pos]
  have hI : 0 ≤ I := integral_nonneg fun x => tsum_nonneg fun k => upperEnvelope_nonneg hl a b k x
  refine ⟨P*(I+1), by positivity, ?_⟩
  intro e he he₁ r
  let t := P/e^7 * Real.exp (-rate a/e^2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcol (x : ℝ) (k : ℕ) :
      residualColumn l a b e r r k x (score l a e (roundCount a b x) (zval a b e (roundCount a b x) x) r)
        (score l a e (roundCount a b x) (zval a b e (roundCount a b x) x) r) ≤
      t * upperEnvelope l a b k x := by
    let j := roundCount a b x
    let y := raw a b k x
    let u := score l a e j (zval a b e j x) r
    let v := score l a e k (zval a b e k x) r
    have henv := upperEnvelope_nonneg hl a b k x
    change joint l a b e k x * ((v-u)*(v-u)) ≤ _
    by_cases hj : j = (k:ℝ)
    · have h : v = u := by simp [v, u, hj]
      simpa [h] using mul_nonneg ht henv
    have hv : |v| ≤ Q/e^3 * (1+(k:ℝ)) * (1+y^2) := by
      have h := scaled_score he he₁ (k:ℝ) y hM hL hA r
      rw [show |(k:ℝ)| = (k:ℝ) from abs_of_nonneg (Nat.cast_nonneg k)] at h
      apply h.trans
      gcongr
    have hu : |u| ≤ Q/e^3 * (1+(k:ℝ)) * (1+y^2) := by
      have h := scaled_score he he₁ j (raw a b j x) hM hL hA r
      have hr := round_raw ha b x
      have hy : (raw a b j x)^2 ≤ (gap a/2)^2 := by
        rw [← sq_abs (raw a b j x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hr 2
      refine h.trans ?_
      calc
        _ ≤ M/e^3 * ((2+|a|)*(1+(k:ℝ))*(1+y^2)) * (1+(gap a/2)^2) := by
          gcongr
          exact round_size ha b x k
        _ = _ := by dsimp [Q]; ring
    have hab : |v-u| ≤ 2*(Q/e^3*(1+(k:ℝ))*(1+y^2)) := by
      have h := abs_sub v u
      linarith only [h, hv, hu]
    have hs : (v-u)^2 ≤ (2*(Q/e^3*(1+(k:ℝ))*(1+y^2)))^2 := by
      rw [← sq_abs (v-u)]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have htail := normal_tail he he₁ (round_tail ha b x k hj)
    have hp := prior_pos hl k
    have hN := normConst_pos
    have hNorm : 0 < normal y := normal_pos _
    rw [← sq, joint_normal he.ne']
    change prior l k * (normConst/e) * normal (y/e) * (v-u)^2 ≤ _
    calc
      _ ≤ (prior l k*(normConst/e)*(Real.exp (rate a)*Real.exp (-rate a/e^2)*normal y)) *
          (2*(Q/e^3*(1+(k:ℝ))*(1+y^2)))^2 := by gcongr
      _ = _ := by
        change _ = t * (prior l k*(1+(k:ℝ))^2*((1+y^2)^2*normal y))
        dsimp [t, P]
        field_simp [he.ne']
        ring
  have hpt (x : ℝ) : missingDensity l a b e r r x ≤ t * ∑' k, upperEnvelope l a b k x := by
    let u := score l a e (roundCount a b x) (zval a b e (roundCount a b x) x) r
    rw [← tsum_mul_left]
    exact (missingDensity_min hl he r x u).trans ((residual_sum hl he r r u u).1.tsum_le_tsum
      (hcol x) ((upperEnvelope_summable hl a b x).mul_left t))
  calc
    _ ≤ ∫ x, t * ∑' k, upperEnvelope l a b k x := integral_mono
      (missing_integrable hl he r r) ((upperEnvelope_integrable hl a b).const_mul t) hpt
    _ = t*I := integral_const_mul _ _
    _ ≤ _ := by
      rw [show P*(I+1)/e^7 * Real.exp (-rate a/e^2) = t*(I+1) by dsimp [t]; ring]
      gcongr
      linarith

private lemma normal_midpoint {a e y : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hy : |y| ≤ gap a/2+e^2) :
    Real.exp (-gap a/2-1/2) * Real.exp (-rate a/e^2) ≤ normal (y/e) := by
  have hy' : y^2 ≤ (gap a/2+e^2)^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hgap : gap a ^ 2 = (1/a)^2 := sq_abs _
  have he' : e^2 ≤ 1 := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  rw [← Real.exp_add, normal]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -rate a/e^2-gap a/2-e^2/2 := by linarith
    _ = -(gap a/2+e^2)^2/(2*e^2) := by
      unfold rate
      rw [← hgap]
      field_simp [he.ne']
      ring
    _ ≤ _ := by
      rw [div_pow, ← neg_div, div_div, mul_comm (e^2) 2]
      exact div_le_div_of_nonneg_right (neg_le_neg hy') (by positivity)

/- The two components with counts zero and one give a variance lower bound on a midpoint interval. -/
private lemma lower_diag {l a : ℝ} (hl : 0 < l) (b : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (e : ℝ), 0 < e → e ≤ 1 →
      K*e * Real.exp (-rate a/e^2) ≤ ∫ x, missingDensity l a b e 0 0 x := by
  let p := min (prior l 0) (prior l 1)
  let C := p * normConst * Real.exp (-gap a/2-1/2)
  have hp : 0 < p := lt_min (prior_pos hl 0) (prior_pos hl 1)
  have hC : 0 < C := by dsimp [C]; positivity [normConst_pos]
  refine ⟨C/l^2, by positivity, ?_⟩
  intro e he he₁
  let m := b+(1/a)/2
  let B := Set.Icc (m-e^2) (m+e^2)
  let c := C/e * Real.exp (-rate a/e^2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hraw (x : ℝ) (hx : x ∈ B) (k : ℕ) (hk : k = 0 ∨ k = 1) :
      |raw a b k x| ≤ gap a/2+e^2 := by
    have hx' : |x-m| ≤ e^2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsplit : raw a b k x = (x-m) + (m-(b+k/a)) := by unfold raw; ring
    have hm : |m-(b+k/a)| = gap a/2 := by
      rcases hk with rfl | rfl
      · have h : m-(b+(0:ℕ)/a) = (1/a)/2 := by dsimp [m]; simp
        rw [h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), gap]
      · have h : m-(b+(1:ℕ)/a) = -((1/a)/2) := by push_cast; dsimp [m]; ring
        rw [h, abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), gap]
    rw [hsplit]
    linarith only [abs_add_le (x-m) (m-(b+k/a)), hx', hm]
  have hj (x : ℝ) (hx : x ∈ B) (k : ℕ) (hk : k = 0 ∨ k = 1) :
      c ≤ joint l a b e k x := by
    have hprior : p ≤ prior l k := by
      rcases hk with rfl | rfl
      · exact min_le_left ..
      · exact min_le_right ..
    have hn := normal_midpoint he he₁ (hraw x hx k hk)
    have hN := normConst_pos
    have hp' := prior_pos hl k
    rw [joint_normal he.ne']
    change c ≤ prior l k * (normConst/e) * normal (raw a b k x/e)
    calc
      c = p*(normConst/e)*(Real.exp (-gap a/2-1/2)*Real.exp (-rate a/e^2)) := by
        dsimp [c, C]; ring
      _ ≤ _ := by gcongr
  have hpoint (x : ℝ) (hx : x ∈ B) : c/(2*l^2) ≤ missingDensity l a b e 0 0 x := by
    let u := avgScore l a b e x 0
    let f := fun k => residualColumn l a b e 0 0 k x u u
    have hf : Summable f := (residual_sum hl he 0 0 u u).1
    have hnon (k : ℕ) : 0 ≤ f k := by
      exact mul_nonneg (joint_pos hl he k x).le (mul_self_nonneg _)
    have hsum : f 0 + f 1 ≤ missingDensity l a b e 0 0 x := by
      have h := hf.sum_le_tsum ({0, 1} : Finset ℕ) (fun k _ => hnon k)
      simpa [f, u, missingDensity, Finset.sum_pair (by decide : (0:ℕ) ≠ 1)] using h
    have hv (k : ℕ) : f k = joint l a b e k x * ((k:ℝ)/l-1-u)^2 := by
      simp [f, residualColumn, score, coef0, coef1, coef2, sq]
    have hsq : 1/(2*l^2) ≤ ((0:ℝ)/l-1-u)^2 + (1/l-1-u)^2 := by
      have h := sq_nonneg (((0:ℝ)/l-1-u) + (1/l-1-u))
      have heq : (((0:ℝ)/l-1-u) - (1/l-1-u))^2 = 1/l^2 := by simp [div_eq_mul_inv]; ring
      rw [show (1:ℝ)/(2*l^2) = (1/l^2)/2 by ring]
      nlinarith only [h, heq]
    calc
      _ = c * (1/(2*l^2)) := by ring
      _ ≤ c * (((0:ℝ)/l-1-u)^2 + (1/l-1-u)^2) := mul_le_mul_of_nonneg_left hsq hc
      _ ≤ f 0 + f 1 := by rw [hv, hv]; push_cast; rw [mul_add]; gcongr <;> apply hj x hx <;> simp
      _ ≤ _ := hsum
  have hBi : MeasurableSet B := measurableSet_Icc
  have hfin : volume B ≠ ⊤ := by dsimp [B]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
  have hind : Integrable (B.indicator (fun _ : ℝ => c/(2*l^2))) :=
    (integrable_indicator_iff hBi).2 (integrable_const _)
  calc
    _ = ∫ x, B.indicator (fun _ : ℝ => c/(2*l^2)) x := by
      rw [integral_indicator hBi, setIntegral_const]
      change _ = (volume B).toReal • (c/(2*l^2))
      rw [show volume B = ENNReal.ofReal (2*e^2) by
        dsimp [B]; rw [Real.volume_Icc]; congr 1; ring,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      dsimp [c]
      field_simp [he.ne', hl.ne']
    _ ≤ _ := by
      apply integral_mono hind (missing_integrable hl he 0 0)
      intro x
      by_cases hx : x ∈ B
      · simpa [Set.indicator_of_mem hx] using hpoint x hx
      · simpa [Set.indicator_of_notMem hx] using
          (missingDensity_diag_nonneg (a := a) (b := b) hl he 0 x)

private def fisherError (l a b e : ℝ) (r s : Fin 4) : ℝ :=
  fullMatrix l a e r s - obsFisher l a b e r s

private def totalError (l a b e : ℝ) : ℝ :=
  ∑ r : Fin 4, ∑ s : Fin 4, |fisherError l a b e r s|

private lemma entry_le_total (l a b e : ℝ) (r s : Fin 4) :
    |fisherError l a b e r s| ≤ totalError l a b e := by
  apply le_trans (Finset.single_le_sum (f := fun i : Fin 4 => |fisherError l a b e r i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ s))
  exact Finset.single_le_sum (f := fun i : Fin 4 => ∑ j : Fin 4, |fisherError l a b e i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ r)

private lemma entry_le_diag {l a b e : ℝ} (hl : 0 < l) (ha : a ≠ 0) (he : 0 < e)
    (r s : Fin 4) : |fisherError l a b e r s| ≤
      (∫ x, missingDensity l a b e r r x) + (∫ x, missingDensity l a b e s s x) := by
  rw [fisherError, missing_information hl ha he r s, ← integral_add (missing_integrable hl he r r)
    (missing_integrable hl he s s)]
  calc
    _ ≤ ∫ x, ‖missingDensity l a b e r s x‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (missingDensity l a b e r s)
    _ ≤ _ := integral_mono (missing_integrable (a := a) (b := b) hl he r s).norm
      ((missing_integrable (a := a) (b := b) hl he r r).add (missing_integrable (a := a) (b := b) hl he s s))
      (fun x => missingDensity_abs hl he r s x)

private lemma error_bounds {l a : ℝ} (hl : 0 < l) (ha : a ≠ 0) (b : ℝ) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      L*e * Real.exp (-rate a/e^2) ≤ totalError l a b e ∧
      totalError l a b e ≤ U/e^8 * Real.exp (-rate a/e^2) := by
  obtain ⟨L, hL, hlow⟩ := lower_diag (a := a) hl b
  obtain ⟨K, hK, hup⟩ := upper_diag hl ha b
  refine ⟨L, 32*K, hL, by positivity, ?_⟩
  intro e he he₁
  constructor
  · have h := hlow e he he₁
    rw [← missing_information hl ha he 0 0] at h
    apply ((h.trans (le_abs_self _)).trans (entry_le_total l a b e 0 0))
  · let t := K/e^7 * Real.exp (-rate a/e^2)
    have hb (r s : Fin 4) : |fisherError l a b e r s| ≤ 2*t := by
      rw [two_mul]
      exact (entry_le_diag hl ha he r s).trans (add_le_add (hup e he he₁ r) (hup e he he₁ s))
    calc
      _ ≤ ∑ _r : Fin 4, ∑ _s : Fin 4, 2*t := Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum fun s _ => hb r s
      _ = 32*K/e^7*Real.exp (-rate a/e^2) := by simp [t]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [show (8:ℕ) = 7+1 by decide, pow_succ]
        exact mul_le_of_le_one_right (by positivity) he₁

private lemma exp_bound_tendsto {c : ℝ} (hc : 0 < c) (U : ℝ) :
    Tendsto (fun e : ℝ => U/e^8 * Real.exp (-c/e^2)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) c hc).comp ht
  have h' := h.const_mul U
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with e hpos
  change U * (((e⁻¹)^2 : ℝ) ^ (4:ℝ) * Real.exp (-c*((e⁻¹)^2))) =
    U/e^8 * Real.exp (-c/e^2)
  have heq : -c*(e⁻¹)^2 = -c/e^2 := by rw [div_eq_mul_inv, inv_pow]
  rw [heq, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  norm_num [div_eq_mul_inv, inv_pow, mul_assoc]

private lemma log_limit_aux (c u v : ℝ) :
    Tendsto (fun e : ℝ => -c + u*e^2 + v*(e^2*Real.log e)) (𝓝[>] 0) (𝓝 (-c)) := by
  have h0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝 0) := by simpa using h0.pow 2
  have hl : Tendsto (fun e : ℝ => e^2*Real.log e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_comm, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 2) (by norm_num))
  simpa using ((hp.const_mul u).const_add (-c)).add (hl.const_mul v)

private lemma log_lower_limit (c : ℝ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun e : ℝ => e^2*Real.log (L*e*Real.exp (-c/e^2))) (𝓝[>] 0) (𝓝 (-c)) := by
  refine (log_limit_aux c (Real.log L) 1).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with e (he : 0 < e)
  rw [Real.log_mul (mul_ne_zero hL.ne' he.ne') (Real.exp_ne_zero _), Real.log_mul hL.ne' he.ne', Real.log_exp]
  field_simp [he.ne']
  ring

private lemma log_upper_limit (c : ℝ) {U : ℝ} (hU : 0 < U) :
    Tendsto (fun e : ℝ => e^2*Real.log (U/e^8*Real.exp (-c/e^2))) (𝓝[>] 0) (𝓝 (-c)) := by
  refine (log_limit_aux c (Real.log U) (-8)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with e (he : 0 < e)
  rw [Real.log_mul (div_ne_zero hU.ne' (pow_ne_zero _ he.ne')) (Real.exp_ne_zero _),
    Real.log_div hU.ne' (pow_ne_zero _ he.ne'), Real.log_pow, Real.log_exp]
  push_cast
  field_simp [he.ne']
  ring

/-- The diagonal missing information is bounded below by the overlap at one midpoint.
Rounding to the nearest lattice point gives a matching exponential upper bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_441823.main := by
  intro l a b hl ha
  obtain ⟨L, U, hL, hU, hbounds⟩ := error_bounds hl ha b
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Set.Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  have hc : 0 < rate a := by unfold rate; positivity
  constructor
  · intro r s
    apply squeeze_zero_norm' _ (exp_bound_tendsto hc U)
    filter_upwards [hsmall] with e he
    rw [Real.norm_eq_abs]
    exact (entry_le_total l a b e r s).trans (hbounds e he.1 he.2).2
  · rw [neg_div]
    change Tendsto (fun e => e^2 * Real.log (totalError l a b e)) (𝓝[>] 0) (𝓝 (-rate a))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_lower_limit (rate a) hL)
      (log_upper_limit (rate a) hU)
    · filter_upwards [hsmall] with e he
      have he' := he.1
      have hh := (hbounds e he.1 he.2).1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hh) (sq_nonneg _)
    · filter_upwards [hsmall] with e he
      have he' := he.1
      have hh := hbounds e he.1 he.2
      have hpos : 0 < totalError l a b e := (by positivity : 0 < L*e*Real.exp (-rate a/e^2)).trans_le hh.1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hh.2) (sq_nonneg _)
