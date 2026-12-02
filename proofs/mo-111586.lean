import OMAStatements.S_mo_111586

open OMA.S_mo_111586
open MeasureTheory Set

private lemma gaussianIntegrable : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
  simpa only [neg_mul, one_mul] using
    (integrable_exp_neg_mul_sq (b := 1) zero_lt_one)

private lemma erf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erf x := by
  unfold erf
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg_of_forall hx fun _ => Real.exp_nonneg _)

-- Splitting the half-line Gaussian integral at x gives the deficit.
private lemma erf_deficit (x : ℝ) :
    1 - erf x = 2 / Real.sqrt Real.pi * ∫ t in Ioi x, Real.exp (-t ^ 2) := by
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (a := 0) (b := x) gaussianIntegrable.integrableOn gaussianIntegrable.integrableOn
  have hgaussian : (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa only [neg_mul, one_mul, div_one] using integral_gaussian_Ioi 1
  rw [hgaussian] at hsplit
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  unfold erf
  calc
    _ = 2 / Real.sqrt Real.pi *
        (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) := by
      field_simp
    _ = _ := by rw [← hsplit]; ring

private lemma erf_le_one (x : ℝ) : erf x ≤ 1 := by
  apply sub_nonneg.mp
  rw [erf_deficit]
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
    fun t _ => Real.exp_nonneg (-t ^ 2))

private lemma sqrt_pi_lower : (177 / 100 : ℝ) < Real.sqrt Real.pi := by
  apply (Real.lt_sqrt (by norm_num)).2
  exact lt_trans (by norm_num) Real.pi_gt_d2

private lemma sqrt_pi_upper : Real.sqrt Real.pi < (71 / 40 : ℝ) := by
  apply (Real.sqrt_lt' (by norm_num)).2
  exact Real.pi_lt_d2.trans (by norm_num)

private lemma gaussian_integral_one :
    (746 / 1000 : ℝ) ≤ (∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)) ∧
      (∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)) ≤ (748 / 1000 : ℝ) := by
  let p (t : ℝ) := ∑ m ∈ Finset.range 7, (-1 : ℝ) ^ m / m.factorial * t ^ (2 * m)
  have hp : (∫ t in (0 : ℝ)..1, p t) = 1614779 / 2162160 := by
    unfold p
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · intro m _
      exact (by fun_prop : Continuous (fun t : ℝ =>
        (-1 : ℝ) ^ m / m.factorial * t ^ (2 * m))).intervalIntegrable _ _
  have hpoint : ∀ t ∈ Ioc (0 : ℝ) 1, |Real.exp (-t ^ 2) - p t| ≤ 1 / 4000 := by
    intro t ht
    have habs : |-t ^ 2| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg t)]
      exact pow_le_one₀ ht.1.le ht.2
    have h := Real.exp_bound habs (n := 7) (by decide)
    have hsum : (∑ m ∈ Finset.range 7, (-t ^ 2) ^ m / (m.factorial : ℝ)) = p t := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← neg_one_mul, mul_pow, pow_mul]
      ring
    rw [hsum] at h
    refine h.trans ?_
    have hpow : |-t ^ 2| ^ 7 ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
    norm_num [Nat.factorial] at h hpow ⊢
    linarith
  have herror : |(∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) - p t)| ≤ 1 / 4000 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => Real.exp (-t ^ 2) - p t) (C := 1 / 4000)
      (a := 0) (b := 1)
    rw [uIoc_of_le zero_le_one] at h
    simpa [Real.norm_eq_abs] using h hpoint
  have hcp : Continuous p := by unfold p; fun_prop
  rw [intervalIntegral.integral_sub gaussianIntegrable.intervalIntegrable
    (hcp.intervalIntegrable _ _), hp] at herror
  obtain ⟨hl, hu⟩ := abs_le.mp herror
  constructor <;> linarith

private lemma erf_one_bounds : (84 / 100 : ℝ) < erf 1 ∧ erf 1 < 85 / 100 := by
  obtain ⟨hl, hu⟩ := gaussian_integral_one
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  unfold erf
  rw [div_mul_eq_mul_div]
  constructor
  · apply (lt_div_iff₀ hs).2
    linarith [sqrt_pi_upper]
  · apply (div_lt_iff₀ hs).2
    linarith [sqrt_pi_lower]

private lemma exp_neg_four_le : Real.exp (-4) ≤ (1 / 50 : ℝ) := by
  have h : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    simpa using Real.exp_nat_mul (-1) 4
  rw [h]
  calc
    Real.exp (-1) ^ 4 ≤ (37 / 100 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ 1 / 50 := by norm_num

-- The tangent-line bound -t² ≤ 4 - 4t makes the Gaussian tail geometric.
private lemma erf_deficit_nat (n : ℕ) :
    1 - erf ((n : ℝ) + 2) ≤ (1 / 100 : ℝ) * (1 / 50 : ℝ) ^ n := by
  let x : ℝ := (n : ℝ) + 2
  have he : IntegrableOn (fun t : ℝ => Real.exp ((-4 : ℝ) * t)) (Ioi x) :=
    integrableOn_exp_mul_Ioi (by norm_num) x
  have htail :
      (∫ t in Ioi x, Real.exp (-t ^ 2)) ≤ Real.exp (-4 * (x - 1)) / 4 := by
    calc
      (∫ t in Ioi x, Real.exp (-t ^ 2)) ≤
          ∫ t in Ioi x, Real.exp 4 * Real.exp ((-4 : ℝ) * t) := by
        apply setIntegral_mono_on gaussianIntegrable.integrableOn
          (he.const_mul _) measurableSet_Ioi
        intro t _
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - 2)])
      _ = Real.exp (-4 * (x - 1)) / 4 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num), neg_div_neg_eq,
          ← mul_div_assoc, ← Real.exp_add]
        rw [show (4 : ℝ) + -4 * x = -4 * (x - 1) by ring]
  have hs : (1 : ℝ) ≤ Real.sqrt Real.pi := by linarith [sqrt_pi_lower]
  have hc : 2 / Real.sqrt Real.pi ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hpow : Real.exp (-4 * (x - 1)) ≤ (1 / 50 : ℝ) ^ (n + 1) := by
    rw [show -4 * (x - 1) = ((n + 1 : ℕ) : ℝ) * -4 by dsimp [x]; push_cast; ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_four_le _
  rw [erf_deficit]
  change 2 / Real.sqrt Real.pi * (∫ t in Ioi x, Real.exp (-t ^ 2)) ≤ _
  calc
    _ ≤ 2 * (Real.exp (-4 * (x - 1)) / 4) :=
      mul_le_mul hc htail (setIntegral_nonneg measurableSet_Ioi
        fun t _ => Real.exp_nonneg (-t ^ 2)) (by positivity)
    _ ≤ 2 * ((1 / 50 : ℝ) ^ (n + 1) / 4) := by gcongr
    _ = _ := by rw [pow_succ]; ring

private lemma one_sub_sum_le_prod {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n)
    (h1 : ∀ n, f n ≤ 1) (s : Finset ℕ) :
    1 - ∑ n ∈ s, (1 - f n) ≤ ∏ n ∈ s, f n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hp : (∏ n ∈ s, f n) ≤ 1 :=
      Finset.prod_le_one (fun n _ => h0 n) (fun n _ => h1 n)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1 a)) (sub_nonneg.mpr hp)]

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := by
  let f (n : ℕ) := erf ((n : ℝ) + 1)
  let g (n : ℕ) := f (n + 1)
  let b (n : ℕ) := (1 / 100 : ℝ) * (1 / 50 : ℝ) ^ n
  change Multipliable f ∧ (83 / 100 : ℝ) < (∏' n, f n) ∧ (∏' n, f n) < 85 / 100
  have hg0 (n : ℕ) : 0 ≤ g n := erf_nonneg (by positivity)
  have hg1 (n : ℕ) : g n ≤ 1 := erf_le_one _
  have hb (n : ℕ) : 1 - g n ≤ b n := by
    simpa only [g, f, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      using erf_deficit_nat n
  have hgeom : HasSum b (1 / 98 : ℝ) := by
    have h := (hasSum_geometric_of_lt_one (r := (1 / 50 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (1 / 100)
    rwa [show (1 / 100 : ℝ) * (1 - 1 / 50)⁻¹ = 1 / 98 by norm_num] at h
  have hd : Summable (fun n => 1 - g n) :=
    hgeom.summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (hg1 n)) hb
  have hg : Multipliable g := by
    simpa only [neg_sub, add_sub_cancel] using Real.multipliable_one_add_of_summable hd.neg
  have hf : Multipliable f := hg.hasProd.zero_mul.multipliable
  have hsplit : (∏' n, f n) = erf 1 * ∏' n, g n := by
    simpa [f, g] using tprod_eq_zero_mul' hg
  have hupper : (∏' n, g n) ≤ 1 :=
    hasProd_le_of_prod_le hg.hasProd fun s =>
      Finset.prod_le_one (fun n _ => hg0 n) (fun n _ => hg1 n)
  have hlower : (97 / 98 : ℝ) ≤ ∏' n, g n := by
    apply le_hasProd_of_le_prod hg.hasProd
    intro s
    have hsum : ∑ n ∈ s, (1 - g n) ≤ (1 / 98 : ℝ) := by
      rw [← hgeom.tsum_eq]
      exact (Finset.sum_le_sum fun n _ => hb n).trans
        (hgeom.summable.sum_le_tsum s fun _ _ => by dsimp [b]; positivity)
    exact (by linarith : (97 / 98 : ℝ) ≤ 1 - ∑ n ∈ s, (1 - g n)).trans
      (one_sub_sum_le_prod hg0 hg1 s)
  refine ⟨hf, ?_, ?_⟩ <;> rw [hsplit]
  · calc
      (83 / 100 : ℝ) < (84 / 100 : ℝ) * (97 / 98 : ℝ) := by norm_num
      _ ≤ erf 1 * (∏' n, g n) :=
        mul_le_mul erf_one_bounds.1.le hlower (by norm_num) (erf_nonneg (by norm_num))
  · calc
      erf 1 * (∏' n, g n) ≤ erf 1 * 1 :=
        mul_le_mul_of_nonneg_left hupper (erf_nonneg (by norm_num))
      _ < 85 / 100 := by simpa using erf_one_bounds.2
