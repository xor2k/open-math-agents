import OMAStatements.S_mo_291186

namespace Aux291186
open OMA.S_mo_291186 MeasureTheory Set Real
open scoped Interval

private lemma logs : 0.69 < log 2 ∧ log 2 < 0.7 := by
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

private lemma base : 0.7 < li 2 ∧ li 2 ≤ 3 := by
  have hp : 0 < log 2 := by linarith [logs]
  have hn (n : ℕ) : 0 ≤ liTerm n := by unfold liTerm; positivity
  have hu (n : ℕ) : liTerm n ≤ (0.7 : ℝ) ^ n * 0.7 := by
    rw [← pow_succ]
    unfold liTerm
    refine le_trans (div_le_self (by positivity) ?_) (pow_le_pow_left₀ hp.le logs.2.le _)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity : (n+1)*(n+1).factorial ≠ 0)
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 0.7 by norm_num)
    (by norm_num)).mul_right 0.7
  have hs := Summable.of_nonneg_of_le hn hu hg.summable
  have hl := hs.le_tsum 0 (fun i _ => hn i)
  rw [show liTerm 0 = log 2 by norm_num [liTerm] ] at hl
  have ht := hs.tsum_le_tsum hu hg.summable
  rw [hg.tsum_eq] at ht
  have hi : (log 2)⁻¹ ≤ 1.45 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith [logs]
  simp only [li, intervalIntegral.integral_same, add_zero]
  constructor
  · linarith [one_half_lt_eulerMascheroniConstant, one_sub_inv_le_log_of_pos hp, logs]
  · linarith [eulerMascheroniConstant_lt_two_thirds, log_le_sub_one_of_pos hp, logs]

private lemma triv {y : ℝ} (hy : 2 ≤ y) :
    -0.7 ≤ trivialTerm y ∧ trivialTerm y ≤ 0 := by
  have h (t : ℝ) (ht : t ∈ Ioi y) : 0 ≤ OMA.S_mo_291186.tail t ∧
      OMA.S_mo_291186.tail t ≤ t ^ (-2 : ℝ) := by
    have h2 := hy.trans (le_of_lt (mem_Ioi.mp ht))
    have ht0 : 0 < t := by linarith
    have hl := log_le_log (by norm_num) h2
    unfold OMA.S_mo_291186.tail
    rw [Real.rpow_neg ht0.le, Real.rpow_two]
    have hm : t ≤ (t^2 - 1) * log t := by
      nlinarith [mul_nonneg (show 0 ≤ t^2-1 by nlinarith) (show 0 ≤ log t - 0.69 by linarith [logs])]
    have hh : t^2 ≤ t * (t^2 - 1) * log t := by nlinarith [mul_le_mul_of_nonneg_left hm ht0.le]
    exact ⟨inv_nonneg.mpr (by nlinarith), inv_anti₀ (by positivity) hh⟩
  unfold trivialTerm
  constructor
  · have hh : 0 ≤ ∫ t in Ioi y, OMA.S_mo_291186.tail t :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => (h t ht).1
    linarith [logs]
  by_cases hi : IntegrableOn OMA.S_mo_291186.tail (Ioi y)
  · have hp : 0 < y := by linarith
    have hm := setIntegral_mono_on hi (integrableOn_Ioi_rpow_of_lt
      (show (-2:ℝ) < -1 by norm_num) hp) measurableSet_Ioi fun t ht => (h t ht).2
    rw [integral_Ioi_rpow_of_lt (by norm_num) hp] at hm
    norm_num at hm
    rw [Real.rpow_neg_one] at hm
    have : y⁻¹ ≤ 0.5 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
    linarith [logs]
  · rw [integral_undef hi]; linarith [logs]

private lemma intlog {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (fun t => (log t)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb]
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  exact ((continuousAt_log (by linarith : t ≠ 0)).inv₀ (log_pos ht1).ne').continuousWithinAt

private lemma mono {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) : li a ≤ li b := by
  unfold li
  rw [← intervalIntegral.integral_add_adjacent_intervals (intlog le_rfl ha) (intlog ha hb)]
  have h : 0 ≤ ∫ t in a..b, (log t)⁻¹ :=
    intervalIntegral.integral_nonneg hb fun t ht => inv_nonneg.mpr (log_nonneg (by linarith [ht.1]))
  linarith

private lemma upper {y : ℝ} (hy : 2 ≤ y) : li y ≤ 1.5 * y := by
  have h := intervalIntegral.integral_mono_on hy (intlog le_rfl hy)
    (intervalIntegrable_const (c := (1.5 : ℝ))) fun t ht => by
      have hl := log_le_log (by norm_num) ht.1
      rw [inv_le_iff_one_le_mul₀ (show 0 < log t by linarith [logs])]
      linarith [logs]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have hb := base.2
  simp only [li, intervalIntegral.integral_same, add_zero] at hb ⊢
  linarith

private lemma lower {z : ℝ} (hz : 2 ≤ z) :
    z - 2 ≤ (li z - 0.7) * (0.75 * √z) := by
  have hp : 0 < log z := log_pos (by linarith)
  have h := intervalIntegral.integral_mono_on hz
    (intervalIntegrable_const (c := (log z)⁻¹)) (intlog le_rfl hz)
    fun t ht => inv_anti₀ (log_pos (by linarith [ht.1])) (log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at h
  have hi : (z - 2) / log z ≤ li z - 0.7 := by
    have hb := base.1
    simp only [li, intervalIntegral.integral_same, add_zero] at hb ⊢
    linarith
  have hs : 0 < √z := sqrt_pos.2 (by linarith)
  have hl := log_le_sub_one_of_pos (show 0 < √z / (8/3) by positivity)
  rw [log_div hs.ne' (by norm_num), log_sqrt (by linarith)] at hl
  have he : log (8/3) ≤ 1 := (log_le_iff_le_exp (by norm_num)).2 (by linarith [exp_one_gt_d9])
  exact ((div_le_iff₀ hp).mp hi).trans (mul_le_mul_of_nonneg_left (by linarith)
    (by linarith [mono le_rfl hz, base.1]))

private lemma rt {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ cutoff x) :
    2 ≤ root x n ∧ root x n ^ n = x := by
  have hp : 0 < x := by linarith
  have he : root x n ^ n = x := Real.rpow_inv_natCast_pow hp.le (by omega)
  refine ⟨?_, he⟩
  have h : (n : ℝ) ≤ log x / log 2 :=
    (Nat.le_floor_iff (div_nonneg (log_pos hx).le (by positivity))).mp hu
  rw [le_div_iff₀ (log_pos (by norm_num)), ← log_pow] at h
  have hr : 0 < root x n := by unfold root; positivity
  apply (pow_le_pow_iff_left₀ (by norm_num) hr.le (show n ≠ 0 by omega)).mp
  rw [he]
  exact (log_le_log_iff (by positivity) hp).mp h

private lemma small {n : ℕ} (hn : 3 ≤ n) (hu : n < 10) (hne : n ≠ 6) :
    muWeight n ≤ 0 := by
  unfold muWeight
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hp (p : ℕ) (h : Nat.Prime p) : (ArithmeticFunction.moebius p : ℝ) ≤ 0 := by
    rw [ArithmeticFunction.moebius_apply_prime h]; norm_num
  have hq (p k : ℕ) (h : Nat.Prime p) (hk : 2 ≤ k) :
      (ArithmeticFunction.moebius (p^k) : ℝ) ≤ 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow h (by omega)]
    simp [show k ≠ 1 by omega]
  interval_cases n
  · exact hp 3 (by decide)
  · exact hq 2 2 (by decide) le_rfl
  · exact hp 5 (by decide)
  · contradiction
  · exact hp 7 (by decide)
  · exact hq 2 3 (by decide) (by decide)
  · exact hq 3 2 (by decide) le_rfl

private lemma decay {y w : ℝ} {n : ℕ} (hy : 2 ≤ y) (hw : 0 ≤ w)
    (he : y ^ n = w ^ 4) (hn : 10 ≤ n) :
    5 ≤ w ∧ y ≤ 2 * 0.842 ^ n * w := by
  have h2 : (2:ℝ)^n ≤ w^4 := he ▸ pow_le_pow_left₀ (by norm_num) hy n
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num) hw (by decide : 4 ≠ 0)).mp
    exact le_trans (by norm_num : (5:ℝ)^4 ≤ 2^10)
      ((pow_le_pow_right₀ (by norm_num) hn).trans h2)
  have hq : (1:ℝ) ≤ (0.842^4 * 2)^n := one_le_pow₀ (by norm_num)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul] at hq
  have hm : y^4 * 2^n ≤ 2^4 * w^4 := by
    rw [← he, ← Nat.sub_add_cancel (show 4 ≤ n by omega), pow_add, pow_add y]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hy (n-4))
      (show 0 ≤ 2^4 * y^4 by positivity)]
  apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ y) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ ((0.842:ℝ)^n)^4 by positivity),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ y^4 by positivity)]

private lemma total {m : ℕ} (f : ℕ → ℝ) {A : ℝ} (ha : 0 < A)
    (h6 : 6 < m → f 6 ≤ 0.21 * A)
    (hs : ∀ n, 3 ≤ n → n < m → n < 10 → n ≠ 6 → f n ≤ 0)
    (ht : ∀ n, 10 ≤ n → n < m → f n ≤ 0.25 * A * 0.842^n) :
    ∑ n ∈ Finset.Ico 3 m, f n < A / 2 := by
  let g (n : ℕ) := 0.25 * A * 0.842^n
  calc
    _ ≤ ∑ n ∈ Finset.Ico 3 m, ((if 6 = n then 0.21 * A else 0) +
        (if 10 ≤ n then g n else 0)) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
      by_cases he : 6 = n
      · subst n; simpa using h6 hu
      by_cases h : 10 ≤ n
      · simpa [he,h,g] using ht n h hu
      · simpa [he,h] using hs n hl hu (by omega) (Ne.symm he)
    _ ≤ 0.21 * A + ∑ n ∈ Finset.Ico 10 (max 10 m), g n := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.sum_filter]
      apply add_le_add
      · split <;> first | exact le_rfl | positivity
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
          omega
        · intros; unfold g; positivity
    _ < _ := by
      unfold g
      rw [← Finset.mul_sum, geom_sum_Ico' (by norm_num : (0.842:ℝ) ≠ 1) (le_max_left _ _)]
      ring_nf
      linarith only [ha, show 0 ≤ A * (0.842:ℝ)^(max 10 m) by positivity]

private lemma bound {x : ℝ} (hx : 1 < x) (hc : 2 ≤ cutoff x)
    (s : ℕ → ℝ) (hs : ∀ n, 2 ≤ n → n ≤ cutoff x →
      li (root x n) - 0.7 ≤ s n ∧ s n ≤ li (root x n)) :
    (∑ n ∈ Finset.Ico 2 (cutoff x + 1), muWeight n * s n) < 0 := by
  let z := root x 2
  let w := √z
  obtain ⟨hz,he⟩ := rt hx (by decide : 1 ≤ 2) hc
  change 2 ≤ z at hz
  change z^2 = x at he
  have hw : 0 ≤ w := sqrt_nonneg _
  have hw2 : w^2 = z := sq_sqrt (by linarith)
  have hw4 : w^4 = x := by rw [show 4 = 2*2 by decide, pow_mul, hw2, he]
  have hl : z - 2 ≤ s 2 * (0.75 * w) :=
    (lower hz).trans (mul_le_mul_of_nonneg_right (hs 2 le_rfl hc).1 (by positivity))
  have pos (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ cutoff x) : 0 < s n := by
    linarith [(hs n hn hu).1, base.1, mono le_rfl (rt hx (by omega : 1 ≤ n) hu).1]
  have ha := pos 2 le_rfl hc
  have ub (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ cutoff x) :
      muWeight n * s n ≤ s n / n := by
    have hm : (ArithmeticFunction.moebius n : ℝ) ≤ 1 := by
      exact_mod_cast (le_abs_self _).trans (ArithmeticFunction.abs_moebius_le_one (n := n))
    unfold muWeight
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pos n hn hu).le hm) (by positivity)
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < cutoff x + 1)]
  have hm : muWeight 2 = -1/2 := by
    unfold muWeight
    rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num
  rw [hm, ← lt_sub_iff_add_lt', show 0 - -1 / 2 * s 2 = s 2 / 2 by ring]
  apply total _ ha
  · intro hn
    have hu : 6 ≤ cutoff x := by omega
    obtain ⟨hy,hy6⟩ := rt hx (by decide : 1 ≤ 6) hu
    have h8 : 8 ≤ z := by
      apply (pow_le_pow_iff_left₀ (by norm_num) (by linarith : 0 ≤ z) two_ne_zero).mp
      rw [he, ← hy6]
      exact le_trans (by norm_num : (8:ℝ)^2 ≤ 2^6) (pow_le_pow_left₀ (by norm_num) hy _)
    have hw' : 2.82 ≤ w := by nlinarith
    have ha' : 2.8 ≤ s 2 := by
      apply le_of_mul_le_mul_right _ (show 0 < 0.75 * w by linarith)
      nlinarith
    have hyz : root x 6 ≤ z := by
      apply (pow_le_pow_iff_left₀ (by linarith : 0 ≤ root x 6) (by linarith : 0 ≤ z) two_ne_zero).mp
      rw [he]
      refine le_trans ?_ hy6.le
      exact pow_le_pow_right₀ (by linarith : 1 ≤ root x 6) (by decide : 2 ≤ 6)
    have h := ub 6 (by decide) hu
    norm_num at h
    have hh : li z - 0.7 ≤ s 2 := (hs 2 le_rfl hc).1
    linarith [mono hy hyz, (hs 6 (by decide) hu).2]
  · intro n hn hu h10 hne
    exact mul_nonpos_of_nonpos_of_nonneg (small hn h10 hne) (pos n (by omega) (by omega)).le
  · intro n hn hu
    obtain ⟨hy,hyn⟩ := rt hx (by omega : 1 ≤ n) (by omega)
    obtain ⟨hw',hd⟩ := decay hy hw (hyn.trans hw4.symm) hn
    have ha' : 1.2 * w ≤ s 2 := by
      apply le_of_mul_le_mul_right _ (show 0 < 0.75 * w by linarith)
      nlinarith
    refine (ub n (by omega) (by omega)).trans ?_
    have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hn' (by positivity))
    linarith [(hs n (by omega) (by omega)).2, upper hy,
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ (0.842:ℝ)^n by positivity)]

end Aux291186

open Aux291186 OMA.S_mo_291186

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291186.main) := by
  rintro ⟨x, hx, _, hp, hf, hv⟩
  have hc : 2 ≤ cutoff x := by
    by_contra! h
    apply hp
    simp [primePowerTerm, Finset.Ico_eq_empty_of_le (by omega : cutoff x + 1 ≤ 2)]
  have he : primePowerTerm x =
      -(∑ n ∈ Finset.Ico 2 (cutoff x + 1), muWeight n * li (root x n)) := by
    simp [primePowerTerm, Finset.sum_neg_distrib]
  have hpos : 0 < primePowerTerm x := by
    rw [he, neg_pos]
    exact bound hx hc (fun n => li (root x n)) fun n _ _ => ⟨by linarith, le_rfl⟩
  have hcor : correction x < primePowerTerm x := by
    have h := bound hx hc (fun n => li (root x n) + trivialTerm (root x n)) (by
      intro n hn hu
      obtain ⟨hl,hr⟩ := Aux291186.triv (rt hx (by omega : 1 ≤ n) hu).1
      constructor <;> linarith)
    simp only [mul_add, Finset.sum_add_distrib] at h
    have ht := (Aux291186.triv (rt hx le_rfl (by omega : 1 ≤ cutoff x)).1).2
    have hm : muWeight 1 = 1 := by simp [muWeight]
    unfold correction
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < cutoff x + 1), hm, one_mul, he]
    norm_num at h ht ⊢
    linarith
  have hr := (rt hx (by decide : 1 ≤ 2) hc).1
  have hs : Real.sqrt x = root x 2 := by
    exact (congrArg Real.sqrt (rt hx (by decide : 1 ≤ 2) hc).2.symm).trans
      (Real.sqrt_sq (by linarith))
  have hn : li x - piCount x < 0 := by
    by_contra! hd
    unfold F at hf
    rw [hs] at hf
    exact hf.not_ge (div_nonneg (by linarith [Aux291186.mono le_rfl hr, base.1]) hd)
  unfold V at hv
  have hh := (lt_div_iff₀ hpos).mp (sub_pos.mp hv)
  linarith
