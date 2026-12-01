import OMAStatements.S_mo_154562

/-!
The power tilt of the uniform-input sum law is obtained by passing a uniform
word through two conditionally independent binary symmetric channels. The
reciprocal of the product of the smoothed input densities gives a posterior
weight on the sum. A two-point negative power inequality and Minkowski's
inequality bound its negative moment, and weighted AM–GM gives the power sum
inequality.
-/

open scoped BigOperators
open Finset

namespace Mo154562

open Real in
private theorem hasDerivAt_tanh' (x : ℝ) :
    HasDerivAt tanh (1 / cosh x ^ 2) x := by
  rw [show tanh = (fun t => sinh t / cosh t) from funext tanh_eq_sinh_div_cosh]
  have h := (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rwa [← pow_two, ← pow_two, cosh_sq_sub_sinh_sq] at h

open Real in
private theorem cosh_mul_le_rpow {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    cosh (r * x) ≤ cosh x ^ (r * r) := by
  wlog hx : 0 ≤ x generalizing x
  · simpa only [mul_neg, cosh_neg] using this (-x) (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have hlin (v : ℝ) : HasDerivAt (fun w : ℝ => r * w) r v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul r
  have hscale (y : ℝ) (hy : 0 ≤ y) : tanh (r * y) ≤ r * tanh y := by
    let f : ℝ → ℝ := fun v => r * tanh v - tanh (r * v)
    have hd (v : ℝ) : HasDerivAt f
        (r * (1 / cosh v ^ 2) - (1 / cosh (r * v) ^ 2) * r) v :=
      ((hasDerivAt_tanh' v).const_mul r).sub
        ((hasDerivAt_tanh' (r * v)).comp v (hlin v))
    have hm : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (show Differentiable ℝ f from fun v => (hd v).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ f from fun v => (hd v).differentiableAt).differentiableOn
      intro v hv
      have hv0 : 0 ≤ v := interior_subset (s := Set.Ici 0) hv
      have hvle : v ≤ r * v := by nlinarith
      have hc := cosh_strictMonoOn.monotoneOn hv0 (by positivity : 0 ≤ r * v) hvle
      have hs := pow_le_pow_left₀ (cosh_pos v).le hc 2
      have h := one_div_le_one_div_of_le (sq_pos_of_pos (cosh_pos v)) hs
      rw [(hd v).deriv, mul_comm (1 / cosh (r * v) ^ 2), ← mul_sub]
      exact mul_nonneg hr0 (sub_nonneg.mpr h)
    have h := hm (Set.mem_Ici.mpr le_rfl) hy hy
    simpa [f, tanh_eq_sinh_div_cosh, sub_nonneg] using h
  let f : ℝ → ℝ := fun v => r * r * log (cosh v) - log (cosh (r * v))
  have hd (v : ℝ) : HasDerivAt f (r * r * tanh v - tanh (r * v) * r) v := by
    have hlog (u : ℝ) : HasDerivAt (fun w => log (cosh w)) (tanh u) u := by
      rw [tanh_eq_sinh_div_cosh]
      exact (hasDerivAt_cosh u).log (cosh_pos u).ne'
    exact ((hlog v).const_mul (r * r)).sub
      ((hlog (r * v)).comp v (hlin v))
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (show Differentiable ℝ f from fun v => (hd v).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ f from fun v => (hd v).differentiableAt).differentiableOn
    intro v hv
    have h := hscale v (interior_subset (s := Set.Ici 0) hv)
    rw [(hd v).deriv]
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr h)]
  have h := hm (Set.mem_Ici.mpr le_rfl) hx hx
  have hlog : log (cosh (r * x)) ≤ log (cosh x) * (r * r) := by
    simpa [f, sub_nonneg, mul_comm] using h
  simpa [exp_log (cosh_pos _), ← rpow_def_of_pos (cosh_pos x)] using exp_le_exp.mpr hlog

open Real in
private theorem negPowerPair {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 1 ≤ r) :
    (a ^ (-r) + b ^ (-r)) / 2 ≤
      ((a + b) / 2) ^ (r * r) * (a * b) ^ (-(r * (r + 1) / 2)) := by
  let u := (log a + log b) / 2
  let v := (log a - log b) / 2
  have havg (s : ℝ) :
      (a ^ s + b ^ s) / 2 = exp (u * s) * cosh (v * s) := by
    rw [rpow_def_of_pos ha, rpow_def_of_pos hb, cosh_eq, ← mul_div_assoc, mul_add,
      ← exp_add, ← exp_add]
    rw [show u * s + v * s = log a * s by dsimp [u, v]; ring,
      show u * s + -(v * s) = log b * s by dsimp [u, v]; ring]
  have hm : (a + b) / 2 = exp u * cosh v := by simpa using havg 1
  have hp : a * b = exp (2 * u) := by
    rw [show 2 * u = log a + log b by dsimp [u]; ring, exp_add, exp_log ha, exp_log hb]
  calc
    _ = exp (u * (-r)) * cosh (r * v) := by
      rw [havg, show v * (-r) = -(r * v) by ring, cosh_neg]
    _ ≤ exp (u * (-r)) * cosh v ^ (r * r) :=
      mul_le_mul_of_nonneg_left (cosh_mul_le_rpow hr v) (exp_pos _).le
    _ = _ := by
      rw [hm, hp, mul_rpow (exp_pos _).le (cosh_pos _).le, ← exp_mul, ← exp_mul]
      rw [mul_right_comm, ← exp_add]
      congr 2
      ring

open Real in
private theorem negativeMeanLower {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    (1 - x ^ 2) ^ (-(3 / 4 : ℝ)) ≤
      (((1 + x) ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) / 2) ^ 2 := by
  have ha : 0 < 1 + x := by linarith
  have hb : 0 < 1 - x := by linarith
  have hprod : (1 + x) * (1 - x) = 1 - x ^ 2 := by ring
  have hd : 0 < 1 - x ^ 2 := hprod ▸ mul_pos ha hb
  have hroot : √(1 + x) * √(1 - x) = √(1 - x ^ 2) := by
    rw [← sqrt_mul ha.le, hprod]
  have hnum : (√(1 - x ^ 2) + 1) = (√(1 + x) + √(1 - x)) ^ 2 / 2 := by
    nlinarith [sq_sqrt ha.le, sq_sqrt hb.le]
  have hnorm :
      (((1 + x) ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) / 2) ^ 2 =
        (1 + √(1 - x ^ 2)) / (2 * (1 - x ^ 2)) := by
    rw [rpow_neg ha.le, rpow_neg hb.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
    have hsum : (√(1 + x))⁻¹ + (√(1 - x))⁻¹ =
        (√(1 + x) + √(1 - x)) / √(1 - x ^ 2) := by
      rw [← hroot]
      field_simp [ne_of_gt (sqrt_pos.2 ha), ne_of_gt (sqrt_pos.2 hb)]
      ring
    rw [hsum, div_pow, div_pow, sq_sqrt hd.le]
    rw [show (√(1 + x) + √(1 - x)) ^ 2 = 2 * (√(1 - x ^ 2) + 1) by linarith]
    field_simp [hd.ne']
    ring
  rw [hnorm, le_div_iff₀ (by positivity)]
  have hquarter : √(1 - x ^ 2) = ((1 - x ^ 2) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← rpow_natCast ((1 - x ^ 2) ^ (1 / 4 : ℝ)) 2, ← rpow_mul hd.le]
    norm_num [sqrt_eq_rpow]
  have hmul :
      (1 - x ^ 2) ^ (-(3 / 4 : ℝ)) * (1 - x ^ 2) = (1 - x ^ 2) ^ (1 / 4 : ℝ) := by
    calc
      _ = (1 - x ^ 2) ^ (-(3 / 4 : ℝ)) * (1 - x ^ 2) ^ (1 : ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hd]; norm_num
  rw [mul_comm (2 : ℝ), ← mul_assoc, hmul, hquarter]
  nlinarith [sq_nonneg ((1 - x ^ 2) ^ (1 / 4 : ℝ) - 1)]


open Real in
private theorem normalizedTwoPoint {x η r : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1)
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hr : 1 ≤ r) (hηr : (r + 1) * η ^ 2 ≤ 3 / 2) :
    ((1 + η * x) ^ (-r) + (1 - η * x) ^ (-r)) / 2 ≤
      (((1 + x) ^ (-(1 / 2 : ℝ)) + (1 - x) ^ (-(1 / 2 : ℝ))) / 2) ^ (2 * r) := by
  have hηx : |η * x| < 1 := by
    rw [abs_mul, abs_of_nonneg hη₀]
    have h := abs_lt.mpr ⟨hx₁, hx₂⟩
    nlinarith [mul_nonneg hη₀ (sub_nonneg.mpr h.le)]
  obtain ⟨hl, hh⟩ := abs_lt.mp hηx
  have hprod := mul_pos (show 0 < 1 + x by linarith) (show 0 < 1 - x by linarith)
  have hx : 0 < 1 - x ^ 2 := by nlinarith only [hprod]
  have hηsq : η ^ 2 ≤ 1 := by nlinarith
  have hbase : (1 - x ^ 2) ^ (η ^ 2) ≤ 1 - η ^ 2 * x ^ 2 := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(x ^ 2))
      (show -1 ≤ -(x ^ 2) by linarith) (sq_nonneg η) hηsq
    simpa only [show 1 + -(x ^ 2) = 1 - x ^ 2 by ring,
      show 1 + η ^ 2 * -(x ^ 2) = 1 - η ^ 2 * x ^ 2 by ring] using h
  calc
    _ ≤ 1 ^ (r * r) * (1 - η ^ 2 * x ^ 2) ^ (-(r * (r + 1) / 2)) := by
      have h := negPowerPair (a := 1 + η * x) (b := 1 - η * x)
        (by linarith) (by linarith) hr
      simpa only [show (1 + η * x + (1 - η * x)) / 2 = 1 by ring,
        show (1 + η * x) * (1 - η * x) = 1 - η ^ 2 * x ^ 2 by ring] using h
    _ ≤ ((1 - x ^ 2) ^ (η ^ 2)) ^ (-(r * (r + 1) / 2)) := by
      rw [one_rpow, one_mul]
      exact rpow_le_rpow_of_nonpos (rpow_pos_of_pos hx _) hbase (by nlinarith)
    _ ≤ ((1 - x ^ 2) ^ (-(3 / 4 : ℝ))) ^ r := by
      rw [← rpow_mul hx.le, ← rpow_mul hx.le]
      apply rpow_le_rpow_of_exponent_ge hx (by linarith [sq_nonneg x])
      nlinarith [mul_nonneg (by linarith : 0 ≤ r) (sub_nonneg.mpr hηr)]
    _ ≤ _ := by
      rw [rpow_mul _ (2 : ℝ) r, rpow_two]
      · exact rpow_le_rpow (rpow_nonneg hx.le _) (negativeMeanLower hx₁ hx₂) (by linarith)
      · have ha : 0 ≤ 1 + x := by linarith
        have hb : 0 ≤ 1 - x := by linarith
        positivity

open Real in
private theorem twoPoint {a b η r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hr : 1 ≤ r) (hηr : (r + 1) * η ^ 2 ≤ 3 / 2) :
    ((((1 + η) / 2 * a + (1 - η) / 2 * b) ^ (-r)) +
      (((1 - η) / 2 * a + (1 + η) / 2 * b) ^ (-r))) / 2 ≤
      ((a ^ (-(1 / 2 : ℝ)) + b ^ (-(1 / 2 : ℝ))) / 2) ^ (2 * r) := by
  let m := (a + b) / 2
  let x := (a - b) / (a + b)
  have hm : 0 < m := by dsimp [m]; positivity
  have hx₀ : -1 < x := by dsimp [x]; apply (lt_div_iff₀ (by positivity)).2; linarith
  have hx₁ : x < 1 := by dsimp [x]; apply (div_lt_iff₀ (by positivity)).2; linarith
  have ha' : m * (1 + x) = a := by
    dsimp [m, x]
    field_simp [ne_of_gt (show 0 < a + b by positivity)]
    ring
  have hb' : m * (1 - x) = b := by linarith [ha', show m = (a + b) / 2 from rfl]
  have h0 : (1 + η) / 2 * a + (1 - η) / 2 * b = m * (1 + η * x) := by
    rw [← ha', ← hb']; ring
  have h1 : (1 - η) / 2 * a + (1 + η) / 2 * b = m * (1 - η * x) := by
    rw [← ha', ← hb']; ring
  have hnon₀ : 0 ≤ 1 + η * x := by nlinarith [mul_nonneg hη₀ (show 0 ≤ 1 + x by linarith)]
  have hnon₁ : 0 ≤ 1 - η * x := by nlinarith [mul_nonneg hη₀ (show 0 ≤ 1 - x by linarith)]
  have hx₀' : 0 ≤ 1 + x := by linarith
  have hx₁' : 0 ≤ 1 - x := by linarith
  rw [h0, h1, mul_rpow hm.le hnon₀, mul_rpow hm.le hnon₁, ← mul_add, mul_div_assoc]
  conv_rhs => rw [← ha', ← hb', mul_rpow hm.le hx₀', mul_rpow hm.le hx₁',
    ← mul_add, mul_div_assoc, mul_rpow (rpow_nonneg hm.le _) (by positivity),
    ← rpow_mul hm.le, show -(1 / 2 : ℝ) * (2 * r) = -r by ring]
  exact mul_le_mul_of_nonneg_left (normalizedTwoPoint hx₀ hx₁ hη₀ hη₁ hr hηr)
    (rpow_nonneg hm.le _)


noncomputable section

private def productWeight {ι : Type} {n : ℕ} (w : ι → ℝ) (x : Fin n → ι) : ℝ :=
  ∏ i, w (x i)

private def productApply {ι κ : Type} [Fintype κ] {n : ℕ} (K : ι → κ → ℝ)
    (f : (Fin n → κ) → ℝ) (x : Fin n → ι) : ℝ :=
  ∑ y, (∏ i, K (x i) (y i)) * f y

private theorem sum_cons {ι : Type} [Fintype ι] {n : ℕ}
    (f : (Fin (n + 1) → ι) → ℝ) :
    ∑ x, f x = ∑ b : ι, ∑ y : Fin n → ι, f (Fin.cons b y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp f]
  exact Fintype.sum_prod_type _

private theorem productApply_cons {ι κ : Type} [Fintype κ] {n : ℕ} (K : ι → κ → ℝ)
    (f : (Fin (n + 1) → κ) → ℝ) (a : ι) (x : Fin n → ι) :
    productApply K f (Fin.cons a x) =
      ∑ b : κ, K a b * productApply K (fun y => f (Fin.cons b y)) x := by
  unfold productApply
  rw [sum_cons]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp [Fin.prod_univ_succ, mul_assoc]

private theorem weightedLp_average {ι : Type} [Fintype ι] (w u v : ι → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, w i * ((u i + v i) / 2) ^ p) ^ (1 / p) ≤
      ((∑ i, w i * u i ^ p) ^ (1 / p) + (∑ i, w i * v i ^ p) ^ (1 / p)) / 2 := by
  have hp0 : 0 < p := by linarith
  let f := fun i => w i ^ (1 / p) * u i
  let g := fun i => w i ^ (1 / p) * v i
  have hf i : 0 ≤ f i := mul_nonneg (Real.rpow_nonneg (hw i) _) (hu i)
  have hg i : 0 ≤ g i := mul_nonneg (Real.rpow_nonneg (hw i) _) (hv i)
  have hpow (i) (t : ℝ) (ht : 0 ≤ t) :
      (w i ^ (1 / p) * t) ^ p = w i * t ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) ht, ← Real.rpow_mul (hw i),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h := Real.Lp_add_le_of_nonneg (s := univ) (f := f) (g := g) hp
    (fun i _ => hf i) (fun i _ => hg i)
  have hsum : ∑ i, (f i + g i) ^ p = ∑ i, w i * (u i + v i) ^ p := by
    apply sum_congr rfl
    intro i _
    dsimp [f, g]
    rw [← mul_add, hpow i _ (add_nonneg (hu i) (hv i))]
  simp_rw [hsum, show ∀ i, f i ^ p = w i * u i ^ p from fun i => hpow i _ (hu i),
    show ∀ i, g i ^ p = w i * v i ^ p from fun i => hpow i _ (hv i)] at h
  have heq : ∑ i, w i * ((u i + v i) / 2) ^ p =
      (∑ i, w i * (u i + v i) ^ p) * (2⁻¹ : ℝ) ^ p := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [div_eq_mul_inv, Real.mul_rpow (add_nonneg (hu i) (hv i)) (by norm_num), mul_assoc]
  rw [heq, Real.mul_rpow (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (add_nonneg (hu i) (hv i)) _)) (by positivity),
    ← Real.rpow_mul (by norm_num : 0 ≤ (2⁻¹ : ℝ)), mul_one_div_cancel hp0.ne', Real.rpow_one]
  linarith

/-- The two-point negative power bound is preserved by products. -/
private theorem negativeProduct {ι : Type} [Fintype ι] (w : ι → ℝ) (K : ι → Fin 2 → ℝ)
    {r : ℝ} (hr : 1 ≤ r) (hw : ∀ i, 0 ≤ w i) (hK : ∀ i b, 0 < K i b)
    (hbit : ∀ a b : ℝ, 0 < a → 0 < b →
      (∑ i, w i * (K i 0 * a + K i 1 * b) ^ (-r)) ≤
        ((a ^ (-(1 / 2 : ℝ)) + b ^ (-(1 / 2 : ℝ))) / 2) ^ (2 * r))
    (n : ℕ) (f : (Fin n → Fin 2) → ℝ) (hf : ∀ x, 0 < f x) :
    (∑ x : Fin n → ι, productWeight w x * (productApply K f x) ^ (-r)) ^ (1 / (2 * r)) ≤
      ∑ y, (1 / 2 : ℝ) ^ n * (f y) ^ (-(1 / 2 : ℝ)) := by
  have hr0 : 0 < r := by linarith
  induction n with
  | zero =>
    simp only [productWeight, productApply, Finset.univ_unique, Finset.sum_singleton,
      Finset.univ_eq_empty, prod_empty, one_mul, pow_zero]
    rw [← Real.rpow_mul (hf _).le,
      show -r * (1 / (2 * r)) = -(1 / 2 : ℝ) by field_simp [hr0.ne']]
  | succ n ih =>
    let F (b : Fin 2) (x : Fin n → ι) :=
      productApply K (fun y => f (Fin.cons b y)) x
    have hF (b) (x) : 0 < F b x := by
      unfold F productApply
      exact sum_pos (fun y _ => mul_pos (prod_pos fun i _ => hK (x i) (y i)) (hf _))
        univ_nonempty
    have hW (x : Fin n → ι) : 0 ≤ productWeight w x := prod_nonneg fun i _ => hw _
    have hsum i x : 0 ≤ K i 0 * F 0 x + K i 1 * F 1 x := by
      positivity [hK i 0, hK i 1, hF 0 x, hF 1 x]
    let U (b : Fin 2) (x : Fin n → ι) := (F b x) ^ (-(1 / 2 : ℝ))
    have hU b x : 0 ≤ U b x := Real.rpow_nonneg (hF b x).le _
    calc
      _ = (∑ x : Fin n → ι, productWeight w x *
          ∑ i : ι, w i * (K i 0 * F 0 x + K i 1 * F 1 x) ^ (-r)) ^ (1 / (2 * r)) := by
        congr 1
        rw [sum_cons, sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [productApply_cons, Fin.sum_univ_two]
        simp only [productWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, F]
        ring
      _ ≤ (∑ x : Fin n → ι, productWeight w x * ((U 0 x + U 1 x) / 2) ^ (2 * r)) ^
          (1 / (2 * r)) := by
        exact Real.rpow_le_rpow (sum_nonneg fun x _ => mul_nonneg (hW x) (sum_nonneg
          fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hsum i x) _)))
          (sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hbit _ _ (hF 0 x) (hF 1 x)) (hW x)) (by positivity)
      _ ≤ ((∑ x, productWeight w x * (U 0 x) ^ (2 * r)) ^ (1 / (2 * r)) +
          (∑ x, productWeight w x * (U 1 x) ^ (2 * r)) ^ (1 / (2 * r))) / 2 :=
        weightedLp_average _ _ _ (by linarith) hW (hU 0) (hU 1)
      _ ≤ ((∑ y : Fin n → Fin 2, (1 / 2 : ℝ) ^ n * (f (Fin.cons 0 y)) ^ (-(1 / 2 : ℝ))) +
          (∑ y : Fin n → Fin 2, (1 / 2 : ℝ) ^ n * (f (Fin.cons 1 y)) ^ (-(1 / 2 : ℝ)))) / 2 := by
        simp_rw [U, ← Real.rpow_mul (hF _ _).le, show -(1 / 2 : ℝ) * (2 * r) = -r by ring]
        exact div_le_div_of_nonneg_right
          (add_le_add (ih _ fun y => hf (Fin.cons 0 y)) (ih _ fun y => hf (Fin.cons 1 y)))
          (by norm_num)
      _ = _ := by
        rw [sum_cons, Fin.sum_univ_two, pow_succ']
        simp_rw [mul_assoc, ← mul_sum]
        ring

private abbrev Bits (n : ℕ) := Fin n → Fin 2
private abbrev Trits (n : ℕ) := Fin n → Fin 3

private def addBit (a b : Fin 2) : Fin 3 :=
  ⟨a.val + b.val, by omega⟩

private def addWords {n : ℕ} (a b : Bits n) : Trits n :=
  fun i => addBit (a i) (b i)

private def bitNoise (t : ℝ) (a b : Fin 2) : ℝ :=
  if a = b then (1 + t) / 2 else (1 - t) / 2

private def posterior (t : ℝ) (z : Fin 3) (v : Fin 2) : ℝ :=
  if z = 0 then bitNoise t 0 v else if z = 2 then bitNoise t 1 v else 1 / 2

private def outputWeight (t : ℝ) (z : Fin 3) : ℝ :=
  if z = 1 then (1 - t ^ 2) / 2 else (1 + t ^ 2) / 4

private def reference (z : Fin 3) : ℝ :=
  if z = 1 then 1 / 2 else 1 / 4

private theorem bitNoise_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (a b : Fin 2) :
    0 < bitNoise t a b := by
  unfold bitNoise
  split <;> linarith

private theorem posterior_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (z : Fin 3) (v : Fin 2) :
    0 < posterior t z v := by
  unfold posterior
  split
  · exact bitNoise_pos ht₀ ht₁ _ _
  split
  · exact bitNoise_pos ht₀ ht₁ _ _
  · norm_num

private theorem outputWeight_pos {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) (z : Fin 3) :
    0 < outputWeight t z := by
  unfold outputWeight
  have ht := mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 + t by linarith)
  split <;> nlinarith [sq_nonneg t]

private theorem reference_pos (z : Fin 3) : 0 < reference z := by
  unfold reference
  split <;> norm_num

private theorem bitNoise_sum (t : ℝ) (b : Fin 2) : ∑ a, bitNoise t a b = 1 := by
  fin_cases b <;> norm_num [Fin.sum_univ_two, bitNoise] <;> ring

private theorem trit_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem trit_two_ne_one : (2 : Fin 3) ≠ 1 := by decide
private theorem trit_one_ne_two : (1 : Fin 3) ≠ 2 := trit_two_ne_one.symm
private theorem trit_zero_ne_two : (0 : Fin 3) ≠ 2 := trit_two_ne_zero.symm

private theorem outputWeight_sum (t : ℝ) : ∑ z, outputWeight t z = 1 := by
  norm_num [Fin.sum_univ_three, outputWeight, trit_two_ne_one]
  ring

private theorem posterior_bit_bound {σ η r a b : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hr : 1 ≤ r) (hηr : (r + 1) * η ^ 2 ≤ 3 / 2)
    (ha : 0 < a) (hb : 0 < b) :
    (∑ z, outputWeight σ z * (posterior η z 0 * a + posterior η z 1 * b) ^ (-r)) ≤
      ((a ^ (-(1 / 2 : ℝ)) + b ^ (-(1 / 2 : ℝ))) / 2) ^ (2 * r) := by
  have H := twoPoint ha hb hη₀ hη₁ hr hηr
  have H₀ := twoPoint (η := 0) ha hb le_rfl (by norm_num) hr (by norm_num)
  rw [Fin.sum_univ_three]
  norm_num [posterior, bitNoise, outputWeight, trit_two_ne_zero, trit_two_ne_one,
    trit_one_ne_two, trit_zero_ne_two] at H₀ ⊢
  have hw₀ : 0 ≤ (1 + σ ^ 2) / 2 := by positivity
  have hw₁ : 0 ≤ (1 - σ ^ 2) / 2 := (outputWeight_pos hσ₀ hσ₁ 1).le
  have h₀ := mul_le_mul_of_nonneg_left H hw₀
  have h₁ := mul_le_mul_of_nonneg_left H₀ hw₁
  nlinarith only [h₀, h₁]

/-- The uniform hidden bit makes the two input bits independent conditionally on its value. -/
private theorem bit_balance {σ η : ℝ} (hη : η * (1 + σ ^ 2) = 2 * σ)
    (a b v : Fin 2) :
    outputWeight σ (addBit a b) * posterior η (addBit a b) v / reference (addBit a b) =
      2 * bitNoise σ v a * bitNoise σ v b := by
  have h00 : addBit 0 0 = 0 := rfl
  have h01 : addBit 0 1 = 1 := rfl
  have h10 : addBit 1 0 = 1 := rfl
  have h11 : addBit 1 1 = 2 := rfl
  fin_cases a <;> fin_cases b <;> fin_cases v <;>
    norm_num [h00, h01, h10, h11, outputWeight, posterior, reference, bitNoise,
      trit_two_ne_zero, trit_two_ne_one, trit_one_ne_two, trit_zero_ne_two] <;>
    nlinarith only [hη]

private def mass {n : ℕ} (p q : Bits n → ℝ) (z : Trits n) : ℝ :=
  ∑ ab ∈ univ.filter (fun ab : Bits n × Bits n =>
    ∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val), p ab.1 * q ab.2

private theorem sum_mass_mul {n : ℕ} (p q : Bits n → ℝ) (f : Trits n → ℝ) :
    ∑ z, mass p q z * f z = ∑ x, ∑ y, p x * q y * f (addWords x y) := by
  classical
  have h (ab : Bits n × Bits n) (z : Trits n) :
      (∀ i, (ab.1 i).val + (ab.2 i).val = (z i).val) ↔ addWords ab.1 ab.2 = z := by
    simp [addWords, funext_iff, Fin.ext_iff, addBit]
  simp only [mass, sum_mul, sum_filter]
  rw [sum_comm, ← Fintype.sum_prod_type (fun ab : Bits n × Bits n =>
    p ab.1 * q ab.2 * f (addWords ab.1 ab.2))]
  apply sum_congr rfl
  intro ab _
  simp [h, ite_mul]

private theorem product_balance {n : ℕ} {σ η : ℝ} (hη : η * (1 + σ ^ 2) = 2 * σ)
    (x y v : Bits n) :
    productWeight (outputWeight σ) (addWords x y) *
      (∏ i, posterior η (addWords x y i) (v i)) / productWeight reference (addWords x y) =
      (2 : ℝ) ^ n * (∏ i, bitNoise σ (v i) (x i)) * (∏ i, bitNoise σ (v i) (y i)) := by
  unfold productWeight
  rw [← prod_mul_distrib, ← prod_div_distrib]
  simp_rw [addWords, bit_balance hη, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

private theorem mass_balance {n : ℕ} {σ η : ℝ} (hη : η * (1 + σ ^ 2) = 2 * σ)
    (p q b : Bits n → ℝ) :
    (∑ z, productWeight (outputWeight σ) z *
        (mass p q z / productWeight reference z) * productApply (posterior η) b z) =
      (2 : ℝ) ^ n *
        ∑ v, productApply (bitNoise σ) p v * productApply (bitNoise σ) q v * b v := by
  let L (v x : Bits n) := ∏ i, bitNoise σ (v i) (x i)
  let A (x y v : Bits n) := (2 : ℝ) ^ n * ((L v x * p x) * (L v y * q y)) * b v
  calc
    _ = ∑ z, mass p q z *
        (productWeight (outputWeight σ) z * productApply (posterior η) b z /
          productWeight reference z) := by
      apply sum_congr rfl
      intro z _
      ring
    _ = ∑ x, ∑ y, p x * q y *
        (productWeight (outputWeight σ) (addWords x y) *
          productApply (posterior η) b (addWords x y) / productWeight reference (addWords x y)) :=
      sum_mass_mul p q _
    _ = ∑ x, ∑ y, ∑ v, A x y v := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [productApply, mul_sum, sum_div, mul_sum]
      apply sum_congr rfl
      intro v _
      calc
        _ = p x * q y * ((productWeight (outputWeight σ) (addWords x y) *
            (∏ i, posterior η (addWords x y i) (v i)) / productWeight reference (addWords x y)) *
              b v) := by ring
        _ = _ := by rw [product_balance hη]; dsimp [A, L]; ring
    _ = ∑ x, ∑ v, ∑ y, A x y v := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ v, ∑ x, ∑ y, A x y v := sum_comm
    _ = _ := by
      simp only [productApply]
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [sum_mul, sum_mul, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro y _
      dsimp [A, L]
      ring

private theorem productWeight_pos {ι : Type} {n : ℕ} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (x : Fin n → ι) : 0 < productWeight w x :=
  prod_pos fun i _ => hw (x i)

private theorem productWeight_sum {ι : Type} [Fintype ι] {n : ℕ} {w : ι → ℝ}
    (hw : ∑ i, w i = 1) : ∑ x : Fin n → ι, productWeight w x = 1 := by
  classical
  simp [productWeight, ← Fintype.prod_sum, hw]

private theorem sum_noise {n : ℕ} (σ : ℝ) (f : Bits n → ℝ) :
    ∑ v, productApply (bitNoise σ) f v = ∑ x, f x := by
  unfold productApply
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, ← Fintype.prod_sum (fun i (v : Fin 2) => bitNoise σ v (x i))]
  simp only [bitNoise_sum, prod_const_one, one_mul]

private theorem productApply_pos {ι κ : Type} [Fintype κ] {n : ℕ} {K : ι → κ → ℝ}
    (hK : ∀ a b, 0 < K a b) {f : (Fin n → κ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hpos : ∃ x, 0 < f x) (z : Fin n → ι) : 0 < productApply K f z := by
  obtain ⟨x, hx⟩ := hpos
  apply sum_pos'
  · exact fun y _ => mul_nonneg (prod_nonneg fun i _ => (hK _ _).le) (hf y)
  · exact ⟨x, mem_univ x, mul_pos (prod_pos fun i _ => hK _ _) hx⟩

private def oneBitPower (α : ℝ) : ℝ :=
  (1 / 4 : ℝ) ^ α + (1 / 2 : ℝ) ^ α + (1 / 4 : ℝ) ^ α

private theorem noise_parameters {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ σ η : ℝ, 0 ≤ σ ∧ σ < 1 ∧ 0 ≤ η ∧ η < 1 ∧
      η * (1 + σ ^ 2) = 2 * σ ∧
      (max 1 (α / (1 - α)) + 1) * η ^ 2 ≤ 3 / 2 ∧
      ∀ z, outputWeight σ z * oneBitPower α = (reference z) ^ α := by
  let θ := (2 : ℝ) ^ (α - 1)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ₁ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 + θ := by positivity
  let σ := Real.sqrt ((1 - θ) / (1 + θ))
  have hs : σ ^ 2 = (1 - θ) / (1 + θ) := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ σ := Real.sqrt_nonneg _
  have hs₁ : σ < 1 := by
    have hfrac : (1 - θ) / (1 + θ) < 1 := (div_lt_iff₀ hden).2 (by linarith)
    nlinarith [sq_nonneg (σ - 1)]
  have hsAdd : 1 + σ ^ 2 = 2 / (1 + θ) := by
    rw [hs]
    field_simp
    ring
  have hsSub : 1 - σ ^ 2 = 2 * θ / (1 + θ) := by
    rw [hs]
    field_simp
    ring
  let η := 2 * σ / (1 + σ ^ 2)
  have hη : η * (1 + σ ^ 2) = 2 * σ :=
    div_mul_cancel₀ _ (by positivity)
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hηsq : η ^ 2 = 1 - θ ^ 2 := by
    dsimp [η]
    rw [div_pow, mul_pow, hsAdd, hs]
    field_simp
    ring
  have hη₁ : η < 1 := by
    have : 0 < θ ^ 2 := by positivity
    nlinarith [sq_nonneg (η - 1)]
  have hθ₂ : 1 / 2 ≤ θ := by
    calc
      _ = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hηsimple : η ^ 2 ≤ 3 / 4 := by
    rw [hηsq]
    nlinarith [mul_nonneg hθ.le (show 0 ≤ θ - 1 / 2 by linarith)]
  have hηlinear : η ^ 2 ≤ (3 / 2) * (1 - α) := by
    have hlog : Real.log 2 ≤ 3 / 4 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hpow : θ ^ 2 = Real.exp (-(2 * (1 - α) * Real.log 2)) := by
      dsimp [θ]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) 2, ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hηsq, hpow]
    linarith [Real.one_sub_le_exp_neg (2 * (1 - α) * Real.log 2),
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * (1 - α) by linarith)]
  have hbound : (max 1 (α / (1 - α)) + 1) * η ^ 2 ≤ 3 / 2 := by
    rcases le_total (α / (1 - α)) 1 with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      have hpos : 0 < 1 - α := by linarith
      have heq : (α / (1 - α) + 1) * (1 - α) = 1 := by
        field_simp
        ring
      calc
        _ ≤ (α / (1 - α) + 1) * ((3 / 2) * (1 - α)) :=
          mul_le_mul_of_nonneg_left hηlinear (by linarith)
        _ = _ := by linear_combination (3 / 2) * heq
  have hratio : (1 / 2 : ℝ) ^ α = 2 * θ * (1 / 4 : ℝ) ^ α := by
    calc
      _ = (2 * (1 / 4 : ℝ)) ^ α := by norm_num
      _ = (2 : ℝ) ^ α * (1 / 4 : ℝ) ^ α := Real.mul_rpow (by norm_num) (by norm_num)
      _ = _ := by
        have h := Real.rpow_add (x := (2 : ℝ)) (by norm_num) 1 (α - 1)
        rw [show 1 + (α - 1) = α by ring, Real.rpow_one] at h
        rw [h]
  refine ⟨σ, η, hs₀, hs₁, hη₀, hη₁, hη, hbound, ?_⟩
  intro z
  have hC : oneBitPower α = (2 * (1 + θ)) * (1 / 4 : ℝ) ^ α := by
    rw [oneBitPower, hratio]
    ring
  by_cases hz : z = 1
  · rw [outputWeight, reference, if_pos hz, if_pos hz, hsSub, hC, hratio]
    field_simp
  · rw [outputWeight, reference, if_neg hz, if_neg hz, hsAdd, hC]
    field_simp
    ring

private theorem rpow_prod_nonneg {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, f i ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (hf i) (prod_nonneg fun j _ => hf j), ih]

private theorem bound {n : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (p q : Bits n → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x, p x = 1) (hq_sum : ∑ x, q x = 1) :
    (∑ z, (mass p q z) ^ α) ≤ (oneBitPower α) ^ n := by
  obtain ⟨σ, η, hσ₀, hσ₁, hη₀, hη₁, hη, hηr, htilt⟩ := noise_parameters hα hα₁
  let r := max 1 (α / (1 - α))
  have hr : 1 ≤ r := le_max_left _ _
  have hr₀ : 0 < r := by linarith
  have hα₁' : 0 < 1 - α := by linarith
  let c : ℝ := (1 / 2) ^ n
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_scale : c * (2 : ℝ) ^ n = 1 := by
    dsimp [c]
    rw [← mul_pow]
    norm_num
  have hc_sum : ∑ v : Bits n, c = 1 := by
    have h := productWeight_sum (n := n) (w := fun _ : Fin 2 => (1 / 2 : ℝ))
      (by norm_num [Fin.sum_univ_two])
    simpa only [c, productWeight, prod_const, card_univ, Fintype.card_fin] using h
  let A (v : Bits n) := productApply (bitNoise σ) p v / c
  let D (v : Bits n) := productApply (bitNoise σ) q v / c
  have some_pos (f : Bits n → ℝ) (h : ∑ x, f x = 1) : ∃ x, 0 < f x := by
    by_contra! h'
    have h'' : ∑ x, f x ≤ 0 := sum_nonpos fun x _ => h' x
    linarith
  have hA (v) : 0 < A v :=
    div_pos (productApply_pos (bitNoise_pos hσ₀ hσ₁) hp (some_pos p hp_sum) v) hc
  have hD (v) : 0 < D v :=
    div_pos (productApply_pos (bitNoise_pos hσ₀ hσ₁) hq (some_pos q hq_sum) v) hc
  have hAc (v) : c * A v = productApply (bitNoise σ) p v := by
    simp only [A, ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
  have hDc (v) : c * D v = productApply (bitNoise σ) q v := by
    simp only [D, ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
  have hAs : ∑ v, c * A v = 1 := by simp only [hAc, sum_noise, hp_sum]
  have hDs : ∑ v, c * D v = 1 := by simp only [hDc, sum_noise, hq_sum]
  let b (v : Bits n) := (A v * D v)⁻¹
  have hb (v) : 0 < b v := inv_pos.mpr (mul_pos (hA v) (hD v))
  let H := productApply (posterior η) b
  have hH (z) : 0 < H z := productApply_pos (posterior_pos hη₀ hη₁)
    (fun x => (hb x).le) ⟨fun _ => 0, hb _⟩ z
  let W := productWeight (outputWeight σ) (n := n)
  have hW (z) : 0 ≤ W z := (productWeight_pos (outputWeight_pos hσ₀ hσ₁) z).le
  have hWsum : ∑ z, W z = 1 := productWeight_sum (outputWeight_sum σ)
  let G := productWeight reference (n := n)
  have hG (z) : 0 < G z := productWeight_pos reference_pos z
  let R (z : Trits n) := mass p q z / G z
  have hR (z) : 0 ≤ R z := div_nonneg
    (sum_nonneg fun ab _ => mul_nonneg (hp ab.1) (hq ab.2)) (hG z).le
  -- The posterior weight normalizes the tilted output mass.
  have h_balance : ∑ z, W z * (R z * H z) = 1 := by
    simp_rw [← mul_assoc]
    calc
      _ = (2 : ℝ) ^ n *
          ∑ v, productApply (bitNoise σ) p v * productApply (bitNoise σ) q v * b v :=
        mass_balance hη _ _ _
      _ = (2 : ℝ) ^ n * ∑ _v : Bits n, c * c := by
        congr 1
        apply sum_congr rfl
        intro v _
        rw [← hAc v, ← hDc v]
        dsimp [b]
        field_simp [(hA v).ne', (hD v).ne']
      _ = 1 := by
        rw [← mul_sum, hc_sum, mul_one, mul_comm, hc_scale]
  have hinput : ∑ v, c * (b v) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ v, c * ((A v + D v) / 2) := by
        apply sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ hc.le
        have h := Real.geom_mean_le_arith_mean2_weighted (p₁ := A v) (p₂ := D v)
          (w₁ := 1 / 2) (w₂ := 1 / 2) (by norm_num) (by norm_num)
          (hA v).le (hD v).le (by norm_num)
        dsimp [b]
        rw [Real.rpow_neg_eq_inv_rpow, inv_inv, Real.mul_rpow (hA v).le (hD v).le]
        linarith
      _ = (∑ v, (c * A v + c * D v)) / 2 := by
        rw [sum_div]
        apply sum_congr rfl
        intro v _
        ring
      _ = 1 := by rw [sum_add_distrib, hAs, hDs]; norm_num
  let M := ∑ z, W z * (H z) ^ (-r)
  have hM₀ : 0 ≤ M := sum_nonneg fun z _ => mul_nonneg (hW z) (Real.rpow_nonneg (hH z).le _)
  have hM : M ≤ 1 := by
    have Hnorm : M ^ (1 / (2 * r)) ≤ 1 := (negativeProduct
      (outputWeight σ) (posterior η) hr (fun z => (outputWeight_pos hσ₀ hσ₁ z).le)
      (posterior_pos hη₀ hη₁)
      (fun a b => posterior_bit_bound hσ₀ hσ₁ hη₀ hη₁ hr hηr) n b hb).trans hinput
    have Hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM₀ _) Hnorm (show 0 ≤ 2 * r by positivity)
    rwa [← Real.rpow_mul hM₀, one_div_mul_cancel (by positivity), Real.rpow_one, Real.one_rpow] at Hpow
  have hthird : 0 ≤ 1 - α - α / r := by
    have hle : α / (1 - α) ≤ r := le_max_right _ _
    have hmul := (div_le_iff₀ hα₁').mp hle
    exact sub_nonneg.mpr ((div_le_iff₀ hr₀).mpr (by simpa only [mul_comm] using hmul))
  have hpoint (z) :
      (R z) ^ α ≤ α * (R z * H z) + α / r * (H z) ^ (-r) + (1 - α - α / r) := by
    have heq : (H z) ^ α * ((H z) ^ (-r)) ^ (α / r) = 1 := by
      rw [← Real.rpow_mul (hH z).le, ← Real.rpow_add (hH z),
        show α + -r * (α / r) = 0 by field_simp [hr₀.ne']; ring, Real.rpow_zero]
    have h := Real.geom_mean_le_arith_mean3_weighted
      (w₁ := α) (w₂ := α / r) (w₃ := 1 - α - α / r)
      (p₁ := R z * H z) (p₂ := (H z) ^ (-r)) (p₃ := 1)
      hα.le (div_nonneg hα.le hr₀.le) hthird (mul_nonneg (hR z) (hH z).le)
      (Real.rpow_nonneg (hH z).le _) (by norm_num) (by ring)
    rwa [Real.one_rpow, mul_one, Real.mul_rpow (hR z) (hH z).le,
      mul_assoc, heq, mul_one, mul_one] at h
  have hnorm : ∑ z, W z * (R z) ^ α ≤ 1 := by
    calc
      _ ≤ ∑ z, W z * (α * (R z * H z) + α / r * (H z) ^ (-r) + (1 - α - α / r)) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (hW z)
      _ = α + (α / r) * M + (1 - α - α / r) := by
        simp_rw [mul_add, sum_add_distrib, mul_left_comm (W _) α, mul_left_comm (W _) (α / r),
          mul_comm (W _) (1 - α - α / r), ← mul_sum, h_balance, hWsum, mul_one]
        rfl
      _ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hM (div_nonneg hα.le hr₀.le)]
  have hwpow (z) : W z * (oneBitPower α) ^ n = (G z) ^ α := by
    calc
      _ = ∏ i : Fin n, outputWeight σ (z i) * oneBitPower α := by
        simp [W, productWeight, prod_mul_distrib]
      _ = _ := by
        simp_rw [htilt]
        exact (rpow_prod_nonneg univ _ (fun i => (reference_pos (z i)).le) α).symm
  have hC : 0 ≤ (oneBitPower α) ^ n := by unfold oneBitPower; positivity
  calc
    _ = (oneBitPower α) ^ n * ∑ z, W z * (R z) ^ α := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      have h : G z * R z = mass p q z := by
        simp only [R, ← mul_div_assoc, mul_div_cancel_left₀ _ (hG z).ne']
      rw [← h, Real.mul_rpow (hG z).le (hR z), ← hwpow z]
      ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm hC

end

end Mo154562

theorem OMA.solution : type_of% @OMA.S_mo_154562.main := by
  intro n α hα hα₁ p q hp hq
  change (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 at hp
  change (∀ x, 0 ≤ q x) ∧ (∑ x, q x) = 1 at hq
  exact Mo154562.bound hα hα₁ p q hp.1 hq.1 hp.2 hq.2

