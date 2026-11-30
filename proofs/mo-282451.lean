import OMAStatements.S_mo_282451
import Mathlib

namespace P282451
open Filter Topology OMA.S_mo_282451

/-- the product of cosines -/
noncomputable def P (d r m : ℕ) (θ : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, Real.cos (θ * (term d r k : ℝ) / 2)

/-- sum of squares of the terms -/
noncomputable def Q (d r m : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 m, ((term d r k : ℝ)) ^ 2

lemma prod_cos (s : Finset ℕ) (a : ℕ → ℝ) (φ : ℝ) : ∏ k ∈ s, Real.cos (φ * a k) =
    (1/2 : ℝ) ^ s.card * ∑ A ∈ s.powerset, Real.cos (φ * (2 * ∑ k ∈ A, a k - ∑ k ∈ s, a k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.sum_powerset_insert hj, Finset.card_insert_of_notMem hj,
      Finset.sum_insert hj]
    have : ∀ A ∈ s.powerset, Real.cos (φ * (2 * ∑ k ∈ insert j A, a k - (a j + ∑ k ∈ s, a k))) =
        Real.cos (φ * (2 * ∑ k ∈ A, a k - ∑ k ∈ s, a k) + φ * a j) := by
      intro A hA
      have hjA : j ∉ A := fun h => hj (Finset.mem_powerset.mp hA h)
      rw [Finset.sum_insert hjA]; ring_nf
    rw [Finset.sum_congr rfl this]
    have : ∀ A ∈ s.powerset, Real.cos (φ * (2 * ∑ k ∈ A, a k - (a j + ∑ k ∈ s, a k))) =
        Real.cos (φ * (2 * ∑ k ∈ A, a k - ∑ k ∈ s, a k) - φ * a j) := by
      intro A hA; ring_nf
    rw [Finset.sum_congr rfl this, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Real.cos_add, Real.cos_sub]; ring

lemma int_cos (j : ℤ) : ∫ θ in (-Real.pi)..Real.pi, Real.cos (θ * j) =
    if j = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hj : (j : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_right (fun x => Real.cos x) hj, integral_cos]
    rw [neg_mul, Real.sin_neg, mul_comm Real.pi, Real.sin_int_mul_pi]; simp

/-- Fourier counting identity (Lemma A). -/
lemma count_eq (d r m : ℕ) (h : Even (total d r m)) :
    (f d r m : ℝ) = 2 ^ m / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, P d r m θ := by
  obtain ⟨t, ht⟩ := h
  have hP : ∀ θ, P d r m θ = (1/2 : ℝ) ^ m * ∑ A ∈ (Finset.Icc 1 m).powerset,
      Real.cos (θ * (((∑ k ∈ A, term d r k : ℕ) : ℤ) - (t : ℤ) : ℤ)) := by
    intro θ
    unfold P
    have := prod_cos (Finset.Icc 1 m) (fun k => (term d r k : ℝ) / 2) θ
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    rw [show (fun k => Real.cos (θ * (term d r k : ℝ) / 2)) =
      fun k => Real.cos (θ * ((term d r k : ℝ) / 2)) from funext fun k => by ring_nf]
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    congr 1
    have htot : (∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ)) = 2 * t := by
      have : (total d r m : ℝ) = t + t := by exact_mod_cast ht
      unfold total at this; push_cast at this; linarith
    push_cast
    rw [← Finset.sum_div, ← Finset.sum_div, htot]; ring
  simp_rw [hP]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [int_cos]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    unfold f
    have : (Finset.filter (fun A => 2 * ∑ k ∈ A, term d r k = total d r m) (Finset.Icc 1 m).powerset)
        = Finset.filter (fun A => (((∑ k ∈ A, term d r k : ℕ) : ℤ) - (t : ℤ) : ℤ) = 0)
          (Finset.Icc 1 m).powerset := by
      refine Finset.filter_congr fun A _ => ?_
      rw [ht]; omega
    rw [this]
    have hpi := Real.pi_pos
    field_simp
    rw [mul_assoc, ← mul_pow]; norm_num
  · intro A _
    exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _

lemma P_cont (d r m : ℕ) : Continuous (P d r m) := by
  unfold P
  exact continuous_finsetProd _ fun k _ => Real.continuous_cos.comp (by fun_prop)

/-- the rescaled integrand -/
noncomputable def F (d r m : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (-(Real.pi * Real.sqrt (Q d r m))) (Real.pi * Real.sqrt (Q d r m)))
    (fun x => P d r m (x / Real.sqrt (Q d r m))) x

lemma Q_pos (d r : ℕ) (hrd : r < d) (m : ℕ) (hm : 0 < m) : 0 < Q d r m := by
  unfold Q
  apply Finset.sum_pos'
  · intros; positivity
  · refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
    have : 0 < term d r m := by
      unfold term; exact Nat.sub_pos_of_lt (lt_of_lt_of_le hrd (Nat.le_mul_of_pos_left d hm))
    positivity

lemma prod_diff (s : Finset ℕ) (a b : ℕ → ℝ) (ha : ∀ k ∈ s, |a k| ≤ 1)
    (hb : ∀ k ∈ s, |b k| ≤ 1) :
    |∏ k ∈ s, a k - ∏ k ∈ s, b k| ≤ ∑ k ∈ s, |a k - b k| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
      (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have haj := ha j (Finset.mem_insert_self j s)
    have hpb : |∏ k ∈ s, b k| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
        (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have e : a j * ∏ k ∈ s, a k - b j * ∏ k ∈ s, b k =
        a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a j - b j) * ∏ k ∈ s, b k := by ring
    rw [e]
    calc _ ≤ |a j * (∏ k ∈ s, a k - ∏ k ∈ s, b k)| + |(a j - b j) * ∏ k ∈ s, b k| :=
          abs_add_le _ _
      _ = |a j| * |∏ k ∈ s, a k - ∏ k ∈ s, b k| + |a j - b j| * |∏ k ∈ s, b k| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ k ∈ s, |a k - b k|) + |a j - b j| * 1 := by
          gcongr
      _ = _ := by ring

lemma cos_exp_close (y : ℝ) (hy : |y| ≤ 1) : |Real.cos y - Real.exp (-(y ^ 2 / 2))| ≤ y ^ 4 := by
  have h1 := Real.cos_bound hy
  have hu : |-(y ^ 2 / 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have : y ^ 2 ≤ 1 := by nlinarith [abs_nonneg y, sq_abs y]
    linarith
  have h2 := Real.abs_exp_sub_one_sub_id_le hu
  have hy4 : |y| ^ 4 = y ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [hy4] at h1
  have e : Real.cos y - Real.exp (-(y ^ 2 / 2)) =
      (Real.cos y - (1 - y ^ 2 / 2)) - (Real.exp (-(y ^ 2 / 2)) - 1 - -(y ^ 2 / 2)) := by ring
  rw [e]
  calc _ ≤ |Real.cos y - (1 - y ^ 2 / 2)| + |Real.exp (-(y ^ 2 / 2)) - 1 - -(y ^ 2 / 2)| :=
        abs_sub _ _
    _ ≤ y ^ 4 * (5 / 96) + (-(y ^ 2 / 2)) ^ 2 := add_le_add h1 h2
    _ ≤ y ^ 4 := by nlinarith [sq_nonneg (y ^ 2)]

lemma Q_closed (d r : ℕ) (hrd : r < d) (m : ℕ) : Q d r m =
    (d : ℝ) ^ 2 * (m * (m + 1) * (2 * m + 1) / 6) - 2 * d * r * (m * (m + 1) / 2) + r ^ 2 * m := by
  induction m with
  | zero => simp [Q]
  | succ n ih =>
    unfold Q at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : ((term d r (n + 1) : ℕ) : ℝ) = (n + 1 : ℝ) * d - r := by
      unfold term
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    rw [this]; push_cast; ring

/-- Lemma C. -/
lemma Q_asymp (d r : ℕ) (hrd : r < d) :
    Tendsto (fun m : ℕ => Q d r m / (m : ℝ) ^ 3) atTop (𝓝 ((d : ℝ) ^ 2 / 3)) := by
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have key : Tendsto (fun m : ℕ => (d : ℝ) ^ 2 * ((1 + 1 / m) * (2 + 1 / m) / 6)
      - 2 * d * r * ((1 / m) * (1 + 1 / m) / 2) + r ^ 2 * ((1 / m) * (1 / m))) atTop
      (𝓝 ((d : ℝ) ^ 2 * ((1 + 0) * (2 + 0) / 6) - 2 * d * r * (0 * (1 + 0) / 2)
        + r ^ 2 * (0 * 0))) := by
    refine Tendsto.add (Tendsto.sub ?_ ?_) ?_
    · exact ((tendsto_const_nhds.add h1).mul (tendsto_const_nhds.add h1)).div_const _ |>.const_mul _
    · exact ((h1.mul (tendsto_const_nhds.add h1)).div_const _).const_mul _
    · exact (h1.mul h1).const_mul _
  have e : (d : ℝ) ^ 2 * ((1 + 0) * (2 + 0) / 6) - 2 * d * r * (0 * (1 + 0) / 2)
        + r ^ 2 * (0 * 0) = (d : ℝ) ^ 2 / 3 := by ring
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Q_closed d r hrd m]
  field_simp

lemma m_div_s (d r : ℕ) (hrd : r < d) :
    Tendsto (fun m : ℕ => (m : ℝ) / Real.sqrt (Q d r m)) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : Tendsto (fun m : ℕ => (Q d r m / (m : ℝ) ^ 3)⁻¹ * (1 / (m : ℝ))) atTop
      (𝓝 (((d : ℝ) ^ 2 / 3)⁻¹ * 0)) :=
    ((Q_asymp d r hrd).inv₀ (by positivity)).mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at h1
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ := Q_pos d r hrd m hm
  rw [show (Q d r m / (m : ℝ) ^ 3)⁻¹ * (1 / (m : ℝ)) = ((m : ℝ) / Real.sqrt (Q d r m)) ^ 2 by
    rw [div_pow, Real.sq_sqrt hQ.le]; field_simp]
  exact Real.sqrt_sq (by positivity)

/-- B1: pointwise Gaussian limit. -/
lemma B1 (d r : ℕ) (hrd : r < d) (x : ℝ) :
    Tendsto (fun m => F d r m x) atTop (𝓝 (Real.exp (-(1/8) * x ^ 2))) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hms := m_div_s d r hrd
  -- ε_m = |x| * d * m / (2 s) → 0
  have heps : Tendsto (fun m : ℕ => |x| * d / 2 * ((m : ℝ) / Real.sqrt (Q d r m))) atTop (𝓝 0) := by
    simpa using hms.const_mul (|x| * d / 2)
  have hbound : Tendsto (fun m : ℕ => (|x| * d / 2 * ((m : ℝ) / Real.sqrt (Q d r m))) ^ 2 *
      (x ^ 2 / 4)) atTop (𝓝 0) := by
    simpa using (heps.pow 2).mul_const (x ^ 2 / 4)
  -- s → ∞
  have hs : Tendsto (fun m : ℕ => Real.sqrt (Q d r m)) atTop atTop := by
    have : Tendsto (fun m : ℕ => (m : ℝ) / Real.sqrt (Q d r m)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hms, by
        filter_upwards [eventually_gt_atTop 0] with m hm
        have := Q_pos d r hrd m hm
        exact div_pos (by exact_mod_cast hm) (Real.sqrt_pos.mpr this)⟩
    have h2 := (tendsto_inv_nhdsGT_zero.comp this)
    have h3 := h2.atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [Function.comp_apply]
    rw [inv_div]; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop 0, hs.eventually_gt_atTop (|x| / Real.pi),
    heps.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with m hm hxs hep
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ := Q_pos d r hrd m hm
  set sq := Real.sqrt (Q d r m) with hsq
  have hsp : 0 < sq := Real.sqrt_pos.mpr hQ
  have hss : sq ^ 2 = Q d r m := Real.sq_sqrt hQ.le
  set ε := |x| * d / 2 * ((m : ℝ) / sq) with hε
  have hxs' : |x| < Real.pi * sq := by
    rw [div_lt_iff₀ Real.pi_pos] at hxs; linarith
  have hF : F d r m x = P d r m (x / sq) := by
    unfold F
    rw [Set.indicator_of_mem]
    rw [Set.mem_Ioc]
    constructor
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  rw [hF, Real.norm_eq_abs]
  set y : ℕ → ℝ := fun k => x / sq * (term d r k : ℝ) / 2 with hy
  have hyb : ∀ k ∈ Finset.Icc 1 m, |y k| ≤ ε := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have ht : (term d r k : ℝ) ≤ m * d := by
      have : term d r k ≤ m * d := le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right d hk'.2)
      exact_mod_cast this
    simp only [hy, hε]
    rw [abs_div, abs_mul, abs_div, abs_of_pos hsp, Nat.abs_cast]
    rw [abs_two]
    have : |x| / sq * (term d r k : ℝ) ≤ |x| / sq * (m * d) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    calc |x| / sq * (term d r k : ℝ) / 2 ≤ |x| / sq * (m * d) / 2 := by linarith
      _ = _ := by ring
  have hsum : ∑ k ∈ Finset.Icc 1 m, y k ^ 2 = x ^ 2 / 4 := by
    simp only [hy]
    have : ∀ k, (x / sq * (term d r k : ℝ) / 2) ^ 2 = x ^ 2 / (4 * sq ^ 2) * (term d r k : ℝ) ^ 2 := by
      intro k; ring
    simp_rw [this]
    rw [← Finset.mul_sum, hss]
    have hQ' : Q d r m = ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 := rfl
    rw [← hQ']
    field_simp
  have hexp : Real.exp (-(1 / 8) * x ^ 2) = ∏ k ∈ Finset.Icc 1 m, Real.exp (-(y k ^ 2 / 2)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, hsum]; ring_nf
  have hP : P d r m (x / sq) = ∏ k ∈ Finset.Icc 1 m, Real.cos (y k) := by
    unfold P; rfl
  rw [hP, hexp]
  calc _ ≤ ∑ k ∈ Finset.Icc 1 m, |Real.cos (y k) - Real.exp (-(y k ^ 2 / 2))| :=
        prod_diff _ _ _ (fun k _ => Real.abs_cos_le_one _)
          (fun k _ => by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y k)]))
    _ ≤ ∑ k ∈ Finset.Icc 1 m, ε ^ 2 * y k ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h1 := hyb k hk
        have h2 : |y k| ≤ 1 := le_trans h1 hep
        refine le_trans (cos_exp_close _ h2) ?_
        have : y k ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [sq_nonneg (y k)]
    _ = ε ^ 2 * (x ^ 2 / 4) := by rw [← Finset.mul_sum, hsum]

/-- B2a: Gaussian zone. -/
lemma B2a (d r : ℕ) (hrd : r < d) (m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : |x / Real.sqrt (Q d r m)| ≤ 1 / ((d : ℝ) * m)) :
    |P d r m (x / Real.sqrt (Q d r m))| ≤ 16 / (1 + x ^ 2) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ := Q_pos d r hrd m hm
  set sq := Real.sqrt (Q d r m) with hsq
  have hsp : 0 < sq := Real.sqrt_pos.mpr hQ
  have hss : sq ^ 2 = Q d r m := Real.sq_sqrt hQ.le
  set y : ℕ → ℝ := fun k => x / sq * (term d r k : ℝ) / 2 with hy
  have hyb : ∀ k ∈ Finset.Icc 1 m, |y k| ≤ 1 / 2 := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have ht : (term d r k : ℝ) ≤ m * d := by
      have : term d r k ≤ m * d := le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right d hk'.2)
      exact_mod_cast this
    simp only [hy]
    rw [abs_div, abs_mul, Nat.abs_cast, abs_two]
    have h1 : |x / sq| * (term d r k : ℝ) ≤ 1 / ((d : ℝ) * m) * (m * d) :=
      mul_le_mul hx ht (by positivity) (by positivity)
    have h2 : 1 / ((d : ℝ) * m) * (m * d) = 1 := by field_simp
    linarith
  have hsum : ∑ k ∈ Finset.Icc 1 m, y k ^ 2 = x ^ 2 / 4 := by
    simp only [hy]
    have : ∀ k, (x / sq * (term d r k : ℝ) / 2) ^ 2 = x ^ 2 / (4 * sq ^ 2) * (term d r k : ℝ) ^ 2 := by
      intro k; ring
    simp_rw [this]
    rw [← Finset.mul_sum, hss]
    have hQ' : Q d r m = ∑ k ∈ Finset.Icc 1 m, (term d r k : ℝ) ^ 2 := rfl
    rw [← hQ']
    field_simp
  have hP : P d r m (x / sq) = ∏ k ∈ Finset.Icc 1 m, Real.cos (y k) := by
    unfold P; rfl
  have hc1 : ∀ k ∈ Finset.Icc 1 m, |Real.cos (y k)| ≤ Real.exp (-(y k ^ 2 / 3)) := by
    intro k hk
    have h := hyb k hk
    have h1 : |y k| ≤ 1 := by linarith
    have hb := Real.cos_bound h1
    have hy4 : |y k| ^ 4 = y k ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [hy4] at hb
    have hy2 : y k ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg (y k), sq_abs (y k)]
    have hlo : 0 ≤ Real.cos (y k) := by
      have := (abs_le.mp hb).1
      nlinarith [sq_nonneg (y k), sq_nonneg (y k ^ 2)]
    have hhi : Real.cos (y k) ≤ 1 - y k ^ 2 / 3 := by
      have := (abs_le.mp hb).2
      nlinarith [sq_nonneg (y k), sq_nonneg (y k ^ 2)]
    rw [abs_of_nonneg hlo]
    have := Real.add_one_le_exp (-(y k ^ 2 / 3))
    linarith
  rw [hP, Finset.abs_prod]
  calc _ ≤ ∏ k ∈ Finset.Icc 1 m, Real.exp (-(y k ^ 2 / 3)) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) hc1
    _ = Real.exp (-(x ^ 2 / 12)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, hsum]; ring_nf
    _ ≤ 16 / (1 + x ^ 2) := by
        have h1 := Real.add_one_le_exp (x ^ 2 / 12)
        have h2 : Real.exp (-(x ^ 2 / 12)) = (Real.exp (x ^ 2 / 12))⁻¹ := Real.exp_neg _
        rw [h2, le_div_iff₀ (by positivity)]
        have h3 : 0 < Real.exp (x ^ 2 / 12) := Real.exp_pos _
        rw [inv_mul_eq_div, div_le_iff₀ h3]
        nlinarith [sq_nonneg x]

lemma pair_sq (m J : ℕ) (y : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 1 m, |Real.cos (y k)|) ^ 2 ≤
      ∏ k ∈ Finset.Icc 1 (m - J), (|Real.cos (y k)| * |Real.cos (y (k + J))|) := by
  rw [Finset.prod_mul_distrib, sq]
  have h0 : ∀ k, 0 ≤ |Real.cos (y k)| := fun k => abs_nonneg _
  have h1 : ∀ k, |Real.cos (y k)| ≤ 1 := fun k => Real.abs_cos_le_one _
  have hA : ∏ k ∈ Finset.Icc 1 m, |Real.cos (y k)| ≤ ∏ k ∈ Finset.Icc 1 (m - J), |Real.cos (y k)| :=
    Finset.prod_le_prod_of_subset_of_le_one (Finset.Icc_subset_Icc le_rfl (Nat.sub_le _ _))
      (fun k _ => h0 k) (fun k _ _ => h1 k)
  have hB : ∏ k ∈ Finset.Icc 1 m, |Real.cos (y k)| ≤
      ∏ k ∈ Finset.Icc 1 (m - J), |Real.cos (y (k + J))| := by
    have e : ∏ k ∈ Finset.Icc 1 (m - J), |Real.cos (y (k + J))| =
        ∏ k ∈ (Finset.Icc 1 (m - J)).map (addRightEmbedding J), |Real.cos (y k)| := by
      rw [Finset.prod_map]; rfl
    rw [e]
    refine Finset.prod_le_prod_of_subset_of_le_one ?_ (fun k _ => h0 k) (fun k _ _ => h1 k)
    intro k hk
    simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply] at hk
    obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := hk
    rw [Finset.mem_Icc]; omega
  exact mul_le_mul hA hB (Finset.prod_nonneg fun k _ => h0 k)
    (Finset.prod_nonneg fun k _ => h0 k)

lemma cos_mul_le (A B : ℝ) : |Real.cos A| * |Real.cos B| ≤ (1 + |Real.cos (A - B)|) / 2 := by
  rw [← abs_mul]
  have : Real.cos A * Real.cos B = (Real.cos (A - B) + Real.cos (A + B)) / 2 := by
    rw [Real.cos_sub, Real.cos_add]; ring
  rw [this, abs_div, abs_two]
  have := abs_add_le (Real.cos (A - B)) (Real.cos (A + B))
  have := Real.abs_cos_le_one (A + B)
  linarith

lemma term_cast (d r k : ℕ) (hrd : r < d) (hk : 1 ≤ k) : (term d r k : ℝ) = k * d - r := by
  unfold term
  rw [Nat.cast_sub (by nlinarith)]; push_cast; ring

lemma pair_bound (d r m J : ℕ) (hrd : r < d) (t : ℝ) :
    |P d r m t| ^ 2 ≤ ((1 + |Real.cos (t * d * J / 2)|) / 2) ^ (m - J) := by
  have e : |P d r m t| = ∏ k ∈ Finset.Icc 1 m, |Real.cos (t * (term d r k : ℝ) / 2)| := by
    unfold P; rw [Finset.abs_prod]
  rw [e]
  refine le_trans (pair_sq m J (fun k => t * (term d r k : ℝ) / 2)) ?_
  calc _ ≤ ∏ k ∈ Finset.Icc 1 (m - J), ((1 + |Real.cos (t * d * J / 2)|) / 2) := by
        refine Finset.prod_le_prod (fun k _ => by positivity) fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        refine le_trans (cos_mul_le _ _) (le_of_eq ?_)
        rw [term_cast d r k hrd hk1, term_cast d r (k + J) hrd (by omega)]
        congr 3
        rw [← Real.cos_neg (t * d * J / 2)]
        congr 1; push_cast; ring
    _ = _ := by rw [Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]

lemma cos_window (α x : ℝ) (h0 : 0 ≤ α) (hα : α ≤ Real.pi / 2) (h1 : α ≤ x)
    (h2 : x ≤ Real.pi - α) : |Real.cos x| ≤ Real.cos α := by
  rw [abs_le]; constructor
  · have := Real.cos_le_cos_of_nonneg_of_le_pi (x := x) (y := Real.pi - α) (by linarith)
      (by linarith) h2
    rw [Real.cos_pi_sub] at this; linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1

lemma abs_cos_int (x : ℝ) (n : ℤ) : |Real.cos (x + n * Real.pi)| = |Real.cos x| := by
  rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

lemma prod_sub_bound (d r m : ℕ) (t ρ : ℝ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 m)
    (hρ : 0 ≤ ρ) (hb : ∀ k ∈ S, |Real.cos (t * (term d r k : ℝ) / 2)| ≤ ρ) :
    |P d r m t| ≤ ρ ^ S.card := by
  unfold P; rw [Finset.abs_prod]
  calc _ ≤ ∏ k ∈ S, |Real.cos (t * (term d r k : ℝ) / 2)| :=
        Finset.prod_le_prod_of_subset_of_le_one hS (fun _ _ => abs_nonneg _)
          (fun _ _ _ => Real.abs_cos_le_one _)
    _ ≤ ∏ k ∈ S, ρ := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hb
    _ = ρ ^ S.card := Finset.prod_const _

/-- case D: t near 2 pi j / d with 1 <= j < d; coprimality. -/
lemma caseD (d r : ℕ) (hrd : r < d) (hc : Nat.Coprime d r) (m : ℕ) (hm : 10 * d ≤ m)
    (t v : ℝ) (j : ℕ) (huv : t * d / 2 = v + j * Real.pi) (hv : |v| < 2 / m) (hj1 : 1 ≤ j)
    (hjd : j < d) :
    |P d r m t| ≤ (Real.cos (Real.pi / (2 * d))) ^ (⌊(m : ℝ) / (4 * d)⌋₊) := by
  have hd0 : 0 < d := by omega
  have hd : (0 : ℝ) < d := by exact_mod_cast hd0
  have hmpos : (0 : ℝ) < m := by
    have : (10 * d : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set K := ⌊(m : ℝ) / (4 * d)⌋₊ with hKdef
  have hK : (K : ℝ) ≤ m / (4 * d) := Nat.floor_le (by positivity)
  have hKm : K ≤ m := by
    have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have : (K : ℝ) ≤ m := le_trans hK (by
      rw [div_le_iff₀ (by positivity)]; nlinarith)
    exact_mod_cast this
  have hcard : (Finset.Icc 1 K).card = K := by simp
  rw [← hcard]
  refine prod_sub_bound d r m t _ _ (Finset.Icc_subset_Icc le_rfl hKm)
    (Real.cos_nonneg_of_mem_Icc ⟨by
      have : 0 ≤ Real.pi / (2 * d) := by positivity
      linarith [Real.pi_pos], by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
      nlinarith [Real.pi_pos]⟩) ?_
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  set s := j * r % d with hs
  set q := j * r / d with hq
  have hdiv : j * r = d * q + s := (Nat.div_add_mod _ _).symm
  have hs0 : s ≠ 0 := by
    intro h
    have h1 : d ∣ j * r := Nat.dvd_of_mod_eq_zero h
    have h2 : d ∣ j := hc.dvd_of_dvd_mul_right h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hsd : s < d := Nat.mod_lt _ hd0
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
  have hsd' : (s : ℝ) ≤ d - 1 := by
    have : s + 1 ≤ d := hsd
    have : ((s + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast this
    push_cast at this; linarith
  have hdivR : (j : ℝ) * r = d * q + s := by exact_mod_cast hdiv
  have ht : t = 2 * (v + j * Real.pi) / d := by
    field_simp; linarith
  set x := (s : ℝ) * Real.pi / d - v * (k - r / d) with hx
  have hθ : t * (term d r k : ℝ) / 2 = -x + (((j * k : ℕ) : ℤ) - (q : ℤ) : ℤ) * Real.pi := by
    rw [term_cast d r k hrd hk'.1, ht, hx]
    push_cast
    field_simp
    linear_combination (-Real.pi) * hdivR
  rw [hθ, abs_cos_int, Real.cos_neg]
  have hkr : 0 ≤ (k : ℝ) - r / d ∧ (k : ℝ) - r / d ≤ K := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'.1
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk'.2
    have hr : (r : ℝ) / d ≤ 1 := by
      rw [div_le_one hd]; exact_mod_cast hrd.le
    have hr0 : 0 ≤ (r : ℝ) / d := by positivity
    constructor <;> linarith
  have hvk : |v * (k - r / d)| ≤ Real.pi / (2 * d) := by
    rw [abs_mul, abs_of_nonneg hkr.1]
    calc |v| * ((k : ℝ) - r / d) ≤ (2 / m) * (m / (4 * d)) := by
          apply mul_le_mul hv.le (le_trans hkr.2 hK) hkr.1 (by positivity)
      _ = 1 / (2 * d) := by field_simp; ring
      _ ≤ Real.pi / (2 * d) := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith [Real.pi_gt_three]
  rw [abs_le] at hvk
  have e1 : (s : ℝ) * Real.pi / d ≥ Real.pi / d := by
    rw [ge_iff_le, div_le_div_iff_of_pos_right hd]; nlinarith [Real.pi_pos]
  have e2 : (s : ℝ) * Real.pi / d ≤ Real.pi - Real.pi / d := by
    rw [div_le_iff₀ hd]
    have : Real.pi - Real.pi / d = Real.pi * (d - 1) / d := by field_simp
    rw [this, div_mul_cancel₀ _ hd.ne']
    nlinarith [Real.pi_pos]
  have e3 : Real.pi / d = 2 * (Real.pi / (2 * d)) := by field_simp
  apply cos_window
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    nlinarith [Real.pi_pos]
  · rw [hx]; linarith
  · rw [hx]; linarith

lemma caseAB (d r m : ℕ) (hrd : r < d) (hm : 10 * d ≤ m) (t v : ℝ) (j : ℤ)
    (huv : t * d / 2 = v + j * Real.pi) (hv1 : 2 / m ≤ |v|) (hv2 : |v| ≤ Real.pi / 2) :
    ∃ J : ℕ, 2 * J ≤ m ∧
      |P d r m t| ^ 2 ≤ ((1 + Real.cos (Real.pi / 4)) / 2) ^ (m - J) := by
  have hd0 : 0 < d := by omega
  have hm10 : (10 : ℝ) ≤ m := by
    have : (10 * d : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    nlinarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hvpos : 0 < |v| := lt_of_lt_of_le (by positivity) hv1
  obtain ⟨J, hJ1, hJ2, hJm⟩ : ∃ J : ℕ, Real.pi / 4 ≤ |v| * J ∧ |v| * J ≤ Real.pi / 2 ∧
      2 * J ≤ m := by
    by_cases hA : Real.pi / 4 ≤ |v|
    · refine ⟨1, by simpa using hA, by simpa using hv2, by omega⟩
    · push Not at hA
      refine ⟨⌈Real.pi / (4 * |v|)⌉₊, ?_, ?_, ?_⟩
      · have := Nat.le_ceil (Real.pi / (4 * |v|))
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      · have := Nat.ceil_lt_add_one (show 0 ≤ Real.pi / (4 * |v|) by positivity)
        have h2 : |v| * ⌈Real.pi / (4 * |v|)⌉₊ < |v| * (Real.pi / (4 * |v|) + 1) :=
          mul_lt_mul_of_pos_left this hvpos
        have h3 : |v| * (Real.pi / (4 * |v|) + 1) = Real.pi / 4 + |v| := by
          field_simp
        linarith
      · have h1 := Nat.ceil_lt_add_one (show 0 ≤ Real.pi / (4 * |v|) by positivity)
        have h2 : Real.pi / (4 * |v|) ≤ Real.pi * m / 8 := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hmpos] at hv1
          nlinarith [Real.pi_pos]
        have h3 : (2 * ⌈Real.pi / (4 * |v|)⌉₊ : ℝ) ≤ m := by
          nlinarith [Real.pi_lt_d2]
        exact_mod_cast h3
  refine ⟨J, hJm, le_trans (pair_bound d r m J hrd t) ?_⟩
  apply pow_le_pow_left₀ (by positivity)
  have e : t * d * J / 2 = v * J + ((j * J : ℤ) : ℝ) * Real.pi := by
    push_cast; linear_combination (J : ℝ) * huv
  rw [e, abs_cos_int]
  have hc : |Real.cos (v * J)| ≤ Real.cos (Real.pi / 4) := by
    rw [← Real.cos_abs (v * J), abs_mul, Nat.abs_cast]
    exact cos_window _ _ (by positivity) (by linarith [Real.pi_pos]) hJ1
      (by linarith [Real.pi_pos])
  linarith

lemma caseC (d r m : ℕ) (hrd : r < d) (hm : 10 * d ≤ m) (t : ℝ) (ht1 : 1 / ((d : ℝ) * m) < t)
    (ht2 : t * d / 2 < 2 / m) :
    |P d r m t| ≤ (Real.cos (1 / 5)) ^ (m - m / 2) := by
  have hd0 : 0 < d := by omega
  have hd : (0 : ℝ) < d := by exact_mod_cast hd0
  have hm10 : (10 : ℝ) ≤ m := by
    have : (10 * d : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    nlinarith
  have hmpos : (0 : ℝ) < m := by linarith
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  have hcard : (Finset.Icc (m / 2 + 1) m).card = m - m / 2 := by simp
  rw [← hcard]
  refine prod_sub_bound d r m t _ _ (Finset.Icc_subset_Icc (by omega) le_rfl)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩) ?_
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  rw [term_cast d r k hrd (by omega)]
  have hk2 : (m : ℝ) + 1 ≤ 2 * k := by
    have : m + 1 ≤ 2 * k := by omega
    exact_mod_cast this
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk'.2
  have hr : (r : ℝ) + 1 ≤ d := by
    have : r + 1 ≤ d := hrd
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ r := by positivity
  apply cos_window
  · norm_num
  · linarith [Real.pi_gt_three]
  · -- lower bound
    have h1 : t * ((k : ℝ) * d - r) / 2 ≥ t * (((k : ℝ) - 1) * d) / 2 := by
      have : ((k : ℝ) - 1) * d ≤ (k : ℝ) * d - r := by nlinarith
      nlinarith
    have h2 : t * (((k : ℝ) - 1) * d) ≥ 1 / ((d : ℝ) * m) * (((k : ℝ) - 1) * d) := by
      apply mul_le_mul_of_nonneg_right ht1.le; nlinarith
    have h3 : 1 / ((d : ℝ) * m) * (((k : ℝ) - 1) * d) = ((k : ℝ) - 1) / m := by
      field_simp
    have h4 : ((k : ℝ) - 1) / m ≥ 2 / 5 := by
      rw [ge_iff_le, le_div_iff₀ hmpos]; nlinarith
    linarith
  · have h1 : t * ((k : ℝ) * d - r) / 2 ≤ t * d / 2 * m := by
      have : (k : ℝ) * d - r ≤ m * d := by nlinarith
      nlinarith
    have h2 : t * d / 2 * m < 2 := by
      have := mul_lt_mul_of_pos_right ht2 hmpos
      rwa [div_mul_cancel₀ _ hmpos.ne'] at this
    linarith [Real.pi_gt_three]

lemma P_abs_le_one (d r m : ℕ) (t : ℝ) : |P d r m t| ≤ 1 := by
  simpa using prod_sub_bound d r m t 1 (Finset.Icc 1 m) subset_rfl zero_le_one
    (fun k _ => Real.abs_cos_le_one _)

lemma P_even (d r m : ℕ) (t : ℝ) : P d r m (-t) = P d r m t := by
  unfold P
  exact Finset.prod_congr rfl fun k _ => by rw [neg_mul, neg_div, Real.cos_neg]

lemma tail_sq (d r : ℕ) (hrd : r < d) (hc : Nat.Coprime d r) (m : ℕ) (hm : 10 * d ≤ m) (t : ℝ)
    (ht1 : 1 / ((d : ℝ) * m) < t) (ht2 : t ≤ Real.pi) :
    ∃ n : ℕ, (m : ℝ) / (4 * d) - 1 ≤ n ∧
      |P d r m t| ^ 2 ≤ (Real.cos (min (1 / 5) (Real.pi / (2 * d)))) ^ n := by
  have hd0 : 0 < d := by omega
  have hd : (0 : ℝ) < d := by exact_mod_cast hd0
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hm10 : (10 : ℝ) ≤ m := by
    have : (10 * d : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hmpos : (0 : ℝ) < m := by linarith
  have ht0 : 0 < t := lt_trans (by positivity) ht1
  set β := min (1 / 5) (Real.pi / (2 * d)) with hβ
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 5 := min_le_left _ _
  have hβ2 : β ≤ Real.pi / (2 * d) := min_le_right _ _
  have hpd : Real.pi / (2 * d) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hpi2d : Real.pi / (2 * d) ≤ Real.pi := by linarith [Real.pi_pos]
  set ρ := Real.cos β with hρ
  have hρ0 : 0 ≤ ρ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_gt_three]⟩
  have hC : Real.cos (1 / 5) ≤ ρ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le (by linarith [Real.pi_gt_three]) hβ1
  have hD : Real.cos (Real.pi / (2 * d)) ≤ ρ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le hpi2d hβ2
  have hA : (1 + Real.cos (Real.pi / 4)) / 2 ≤ ρ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 5 : ℝ))
    rw [Real.cos_pi_div_four]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hs0 := Real.sqrt_nonneg 2
    nlinarith
  have hP1 := P_abs_le_one d r m t
  have hPsq : |P d r m t| ^ 2 ≤ |P d r m t| := by nlinarith [abs_nonneg (P d r m t)]
  set u := t * d / 2 with hu
  set j := round (u / Real.pi) with hj
  set v := u - j * Real.pi with hv
  have huv : t * d / 2 = v + j * Real.pi := by rw [hv]; ring
  have hv2 : |v| ≤ Real.pi / 2 := by
    have h := abs_sub_round (u / Real.pi)
    have e : v = Real.pi * (u / Real.pi - j) := by rw [hv]; field_simp
    rw [e, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    linarith
  have hm4 : (m : ℝ) / (4 * d) ≤ m / 2 := by
    apply div_le_div_of_nonneg_left hmpos.le (by norm_num); linarith
  by_cases h : 2 / m ≤ |v|
  · obtain ⟨J, hJm, hb⟩ := caseAB d r m hrd hm t v j huv h hv2
    have hbase : 0 ≤ (1 + Real.cos (Real.pi / 4)) / 2 := by
      have := Real.neg_one_le_cos (Real.pi / 4); linarith
    refine ⟨m - J, ?_, le_trans hb (pow_le_pow_left₀ hbase hA _)⟩
    have : ((m - J : ℕ) : ℝ) = m - J := Nat.cast_sub (by omega)
    rw [this]
    have : (2 * J : ℝ) ≤ m := by exact_mod_cast hJm
    linarith
  · push Not at h
    by_cases hj0 : j = 0
    · have ht2' : t * d / 2 < 2 / m := by
        rw [huv, hj0]; simp only [Int.cast_zero, zero_mul, add_zero]
        exact lt_of_le_of_lt (le_abs_self v) h
      refine ⟨m - m / 2, ?_, ?_⟩
      · have h1 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
          have := Nat.cast_div_le (α := ℝ) (m := m) (n := 2); simpa using this
        have : ((m - m / 2 : ℕ) : ℝ) = m - ((m / 2 : ℕ) : ℝ) := Nat.cast_sub (by omega)
        rw [this]; linarith
      · refine le_trans hPsq (le_trans (caseC d r m hrd hm t ht1 ht2') ?_)
        exact pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
          by linarith [Real.pi_gt_three]⟩) hC _
    · have hu0 : 0 < u := by rw [hu]; positivity
      have hj1 : 1 ≤ j := by
        by_contra hc'
        push Not at hc'
        have : j ≤ -1 := by omega
        have : (j : ℝ) ≤ -1 := by exact_mod_cast this
        have : v + j * Real.pi < 0 := by
          have := le_abs_self v
          nlinarith [Real.pi_pos]
        rw [← huv] at this; linarith
      have hjd : j < d := by
        by_contra hc'
        push Not at hc'
        have : (d : ℝ) ≤ j := by exact_mod_cast hc'
        have hle : t * d / 2 ≤ Real.pi * d / 2 := by nlinarith
        have h2m : 2 / (m : ℝ) ≤ 1 / 5 := by rw [div_le_iff₀ hmpos]; linarith
        have h3 := neg_abs_le v
        have h4 : Real.pi * d ≤ j * Real.pi := by nlinarith [Real.pi_pos]
        have : Real.pi * d - 1 / 5 ≤ v + j * Real.pi := by linarith
        rw [← huv] at this
        nlinarith [Real.pi_gt_three]
      lift j to ℕ using (by omega) with jn
      have hjd' : jn < d := by exact_mod_cast hjd
      have hj1' : 1 ≤ jn := by exact_mod_cast hj1
      have huv' : t * d / 2 = v + (jn : ℝ) * Real.pi := by simpa using huv
      refine ⟨⌊(m : ℝ) / (4 * d)⌋₊, (Nat.sub_one_lt_floor _).le, ?_⟩
      refine le_trans hPsq (le_trans (caseD d r hrd hc m hm t v jn huv' h hj1' hjd') ?_)
      exact pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by
        have : 0 ≤ Real.pi / (2 * d) := by positivity
        linarith [Real.pi_pos], hpd⟩) hD _

/-- tail with exponential decay (cases A to D of PLAN.md). -/
lemma tail_exp (d r : ℕ) (hrd : r < d) (hc : Nat.Coprime d r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℝ, 1 / ((d : ℝ) * m) < |t| → |t| ≤ Real.pi →
      |P d r m t| ≤ Real.exp (-(c * m)) := by
  have hd0 : 0 < d := by omega
  have hd : (0 : ℝ) < d := by exact_mod_cast hd0
  set β := min (1 / 5) (Real.pi / (2 * d)) with hβ
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 / 5 := min_le_left _ _
  refine ⟨β ^ 2 / (64 * d), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (10 * d)] with m hm t ht1 ht2
  have hm10 : (10 * d : ℝ) ≤ m := by exact_mod_cast hm
  have hPt : P d r m t = P d r m |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, P_even]
  rw [hPt]
  obtain ⟨n, hn, hb⟩ := tail_sq d r hrd hc m hm |t| ht1 ht2
  -- cos β ≤ exp (-β^2/4)
  have hcb : Real.cos β ≤ Real.exp (-(β ^ 2 / 4)) := by
    have hb1 : |β| ≤ 1 := by rw [abs_of_pos hβ0]; linarith
    have h := Real.cos_bound hb1
    rw [abs_of_pos hβ0] at h
    have h2 := (abs_le.mp h).2
    have h3 := Real.add_one_le_exp (-(β ^ 2 / 4))
    have h4 : β ^ 4 ≤ β ^ 2 / 25 := by
      have : β ^ 2 ≤ 1 / 25 := by nlinarith
      have : β ^ 4 = β ^ 2 * β ^ 2 := by ring
      nlinarith [pow_pos hβ0 2]
    nlinarith [pow_pos hβ0 2]
  have hρ0 : 0 ≤ Real.cos β :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have h1 : |P d r m (|t|)| ^ 2 ≤ Real.exp (-(β ^ 2 / 4)) ^ n :=
    le_trans hb (pow_le_pow_left₀ hρ0 hcb n)
  rw [← Real.exp_nat_mul] at h1
  have h2 : Real.exp ((n : ℝ) * -(β ^ 2 / 4)) ≤ Real.exp (-(β ^ 2 / (64 * d) * m)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hb2 : 0 < β ^ 2 := by positivity
    have : (m : ℝ) / (4 * d) - 1 ≥ m / (8 * d) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have : (m : ℝ) / (4 * d) * (8 * d) = 2 * m := by field_simp; ring
      nlinarith
    have hmd : (m : ℝ) / (8 * d) ≤ n := by linarith
    have e : 2 * -(β ^ 2 / (64 * d) * m) = -(β ^ 2 / 4) * (m / (8 * d)) := by
      field_simp; ring
    rw [e]
    nlinarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.exp_pos _).le two_ne_zero).mp
    (le_trans h1 h2)

/-- B2b: tail zone (the number theoretic core, uses coprimality). -/
lemma B2b (d r : ℕ) (hrd : r < d) (hc : Nat.Coprime d r) :
    ∀ᶠ m : ℕ in atTop, ∀ t : ℝ, 1 / ((d : ℝ) * m) < |t| → |t| ≤ Real.pi →
      |P d r m t| ≤ 1 / (1 + Real.pi ^ 2 * Q d r m) := by
  obtain ⟨c, hc0, hT⟩ := tail_exp d r hrd hc
  -- exp(-c m) * (1 + pi^2 Q) -> 0 since Q / m^3 converges
  have hQ := Q_asymp d r hrd
  have h1 : Tendsto (fun m : ℕ => Real.exp (-(c * m)) * (m : ℝ) ^ 3) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
    have h2 := this.div_const (c ^ 3)
    rw [zero_div] at h2
    refine h2.congr' (Eventually.of_forall fun m => ?_)
    simp only [Function.comp_apply]
    field_simp
  have h3 : Tendsto (fun m : ℕ => Real.exp (-(c * m)) * (1 + Real.pi ^ 2 * Q d r m)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun m : ℕ => Real.exp (-(c * m))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc0)
    have h5 := h4.add ((h1.mul (hQ.const_mul (Real.pi ^ 2))))
    rw [zero_add, zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    field_simp
  filter_upwards [hT, h3.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with m hm hle hm0 t ht1 ht2
  have hQp := Q_pos d r hrd m hm0
  refine le_trans (hm t ht1 ht2) ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- B2: integrable domination (contains the tail estimate). -/
lemma B2 (d r : ℕ) (hrd : r < d) (hc : Nat.Coprime d r) :
    ∃ g : ℝ → ℝ, MeasureTheory.Integrable g ∧ ∀ᶠ m in atTop, ∀ x, ‖F d r m x‖ ≤ g x := by
  refine ⟨fun x => 17 * (1 + x ^ 2)⁻¹, integrable_inv_one_add_sq.const_mul 17, ?_⟩
  filter_upwards [B2b d r hrd hc, eventually_gt_atTop 0] with m hT hm
  intro x
  have hQ := Q_pos d r hrd m hm
  have hs : 0 < Real.sqrt (Q d r m) := Real.sqrt_pos.mpr hQ
  have hss : Real.sqrt (Q d r m) ^ 2 = Q d r m := Real.sq_sqrt hQ.le
  have hpos : 0 < (1 + x ^ 2)⁻¹ := by positivity
  unfold F
  by_cases hxm : x ∈ Set.Ioc (-(Real.pi * Real.sqrt (Q d r m))) (Real.pi * Real.sqrt (Q d r m))
  · rw [Set.indicator_of_mem hxm, Real.norm_eq_abs]
    by_cases hz : |x / Real.sqrt (Q d r m)| ≤ 1 / ((d : ℝ) * m)
    · have := B2a d r hrd m hm x hz
      have e : (16 : ℝ) / (1 + x ^ 2) = 16 * (1 + x ^ 2)⁻¹ := div_eq_mul_inv _ _
      rw [e] at this
      linarith
    · push Not at hz
      have hxle : |x / Real.sqrt (Q d r m)| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
        exact ⟨by linarith [hxm.1], hxm.2⟩
      have h1 := hT _ hz hxle
      have hx2 : x ^ 2 ≤ Real.pi ^ 2 * Q d r m := by
        rw [← hss, ← mul_pow, ← sq_abs]
        have : |x| ≤ Real.pi * Real.sqrt (Q d r m) := by
          rw [abs_le]; exact ⟨by linarith [hxm.1], hxm.2⟩
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : 1 / (1 + Real.pi ^ 2 * Q d r m) ≤ (1 + x ^ 2)⁻¹ := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      linarith
  · rw [Set.indicator_of_notMem hxm, norm_zero]; positivity

lemma integral_F (d r : ℕ) (hrd : r < d) (m : ℕ) (hm : 0 < m) :
    ∫ x, F d r m x = (∫ θ in (-Real.pi)..Real.pi, P d r m θ) * Real.sqrt (Q d r m) := by
  have hs : 0 < Real.sqrt (Q d r m) := Real.sqrt_pos.mpr (Q_pos d r hrd m hm)
  unfold F
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (by nlinarith [Real.pi_pos]), intervalIntegral.integral_comp_div _ hs.ne', smul_eq_mul,
    neg_div, mul_div_assoc, div_self hs.ne', mul_one, mul_comm]

/-- Laplace asymptotic of the integral (Lemma B, the hard analytic part). -/
lemma laplace (d r : ℕ) (hrd : r < d) (hc : Nat.Coprime d r) :
    Tendsto (fun m => (∫ θ in (-Real.pi)..Real.pi, P d r m θ) * Real.sqrt (Q d r m))
      atTop (𝓝 (Real.sqrt (8 * Real.pi))) := by
  obtain ⟨g, hg, hb⟩ := B2 d r hrd hc
  have hmeas : ∀ᶠ m in atTop, MeasureTheory.AEStronglyMeasurable (F d r m) := by
    refine Eventually.of_forall fun m => ?_
    unfold F
    exact ((P_cont d r m).comp (continuous_id.div_const _)).aestronglyMeasurable.indicator
      measurableSet_Ioc
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence g hmeas
    (hb.mono fun m hm => MeasureTheory.ae_of_all _ hm) hg
    (MeasureTheory.ae_of_all _ (B1 d r hrd))
  rw [integral_gaussian, show Real.pi / (1 / 8) = 8 * Real.pi by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact integral_F d r hrd m hm

end P282451

open Filter Topology OMA.S_mo_282451 P282451 in
theorem OMA.solution : type_of% @OMA.S_mo_282451.main := by
  intro d r hrd hc
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- the ratio equals I * sqrt Q * sqrt (m^3 / Q) * d / (2 π sqrt (6/π))
  have hQ := Q_asymp d r hrd
  have hL := laplace d r hrd hc
  have hsq : Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) ^ 3 / Q d r m)) atTop
      (𝓝 (Real.sqrt (3 / (d : ℝ) ^ 2))) := by
    have h1 : Tendsto (fun m : ℕ => (Q d r m / (m : ℝ) ^ 3)⁻¹) atTop
        (𝓝 (((d : ℝ) ^ 2 / 3)⁻¹)) := hQ.inv₀ (by positivity)
    have h2 := h1.sqrt
    refine h2.congr' ?_ |>.trans (by rw [inv_div])
    exact Eventually.of_forall fun m => by simp only [inv_div]
  have hlim : Tendsto (fun m : ℕ => (∫ θ in (-Real.pi)..Real.pi, P d r m θ) * Real.sqrt (Q d r m)
      * Real.sqrt ((m : ℝ) ^ 3 / Q d r m) * ((d : ℝ) / (2 * Real.pi * Real.sqrt (6 / Real.pi))))
      atTop (𝓝 1) := by
    have := (hL.mul hsq).mul_const ((d : ℝ) / (2 * Real.pi * Real.sqrt (6 / Real.pi)))
    convert this using 2
    have hpi := Real.pi_pos
    rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ (d:ℝ)^2), Real.sqrt_sq hd.le,
      Real.sqrt_div' _ hpi.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8:ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6:ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hs3 : 0 < Real.sqrt 3 := by positivity
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    have hspp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    rw [h8, h6]
    field_simp
    nlinarith [hspp]
  apply (hlim.mono_left inf_le_left).congr'
  rw [EventuallyEq, eventually_inf_principal]
  filter_upwards [eventually_gt_atTop 0] with m hm he
  rw [count_eq d r m he]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hQpos : 0 < Q d r m := by
    unfold Q
    apply Finset.sum_pos'
    · intros; positivity
    · refine ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
      have : 0 < term d r m := by
        unfold term; exact Nat.sub_pos_of_lt (lt_of_lt_of_le hrd (Nat.le_mul_of_pos_left d hm))
      positivity
  have hpi := Real.pi_pos
  have h32 : (m : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt ((m : ℝ) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le]; norm_num
  rw [h32, Real.sqrt_div' _ hQpos.le]
  have hsQ : 0 < Real.sqrt (Q d r m) := Real.sqrt_pos.mpr hQpos
  have hs6 : 0 < Real.sqrt (6 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hm3 : 0 < Real.sqrt ((m : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
  field_simp
