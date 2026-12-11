import OMAStatements.S_mo_277384

namespace OMA.Mo277384Counterexample

open Set MeasureTheory OMA.S_mo_277384

private noncomputable def e : E 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))

private lemma e_coord (i : Fin 1) : e i = 1 := rfl

private lemma norm_e : ‖e‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e_coord]

private noncomputable def P (i : Fin 2) : MatrixMap 1 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight e

private noncomputable def M (a b : ℝ) : MatrixMap 1 2 := a • P 0 - b • P 1

private lemma M_apply (a b : ℝ) (v : E 2) :
    M a b v = (a * v 0 - b * v 1) • e := by
  simp [M, P, smul_smul, sub_smul]

private lemma coord_le {n : ℕ} (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma norm_P (i : Fin 2) : ‖P i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simpa [P, norm_smul, norm_e, Real.norm_eq_abs] using coord_le v i

private lemma norm_M (a b : ℝ) : ‖M a b‖ ≤ |a| + |b| := by
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  calc
    |a| * ‖P 0‖ + |b| * ‖P 1‖ ≤ |a| * 1 + |b| * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_P _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_P _) (abs_nonneg _))
    _ = _ := by simp

private lemma norm_M_sub (a b c d : ℝ) :
    ‖M a b - M c d‖ ≤ |a - c| + |b - d| := by
  have he : M a b - M c d = M (a - c) (b - d) := by
    ext v i
    simp [M_apply, e_coord]
    ring
  rw [he]
  exact norm_M _ _

private lemma norm_two_le (v : E 2) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]⟩

private noncomputable def phase (t : ℝ) : ℝ := (t ^ 2)⁻¹

private noncomputable def W (t : ℝ) : E 2 :=
  WithLp.toLp 2 ![t ^ 2 * Real.cos (phase t), t ^ 2 * Real.sin (phase t)]

private lemma W_zero : W 0 = 0 := by
  ext i
  fin_cases i <;> simp [W]

private lemma phase_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    phase s - phase t = (t ^ 2 - s ^ 2) / (s ^ 2 * t ^ 2) := by
  dsimp [phase]
  field_simp [hs.ne', ht.ne']

private lemma square_gap {s t : ℝ} (_hs : 0 ≤ s) (_hst : s ≤ t) :
    t ^ 2 - s ^ 2 ≤ 2 * t * (t - s) := by
  nlinarith [sq_nonneg (t - s)]

private lemma weighted_trig {q : ℝ → ℝ} (hq : ∀ a b, |q a - q b| ≤ |a - b|)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    s ^ 2 * |q (phase t) - q (phase s)| ≤ (t ^ 2 - s ^ 2) / t ^ 2 := by
  have hd : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
  rcases hs.eq_or_lt with rfl | hs
  · simpa using div_nonneg hd (sq_nonneg t)
  calc
    _ ≤ s ^ 2 * |phase t - phase s| := mul_le_mul_of_nonneg_left (hq _ _) (sq_nonneg _)
    _ = _ := by
      rw [abs_sub_comm, phase_sub hs ht, abs_of_nonneg (by positivity)]
      field_simp [hs.ne', ht.ne']

private lemma holder_trig {q : ℝ → ℝ} (hq : ∀ z, |q z| ≤ 1)
    (hq' : ∀ a b, |q a - q b| ≤ |a - b|)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |t ^ 2 * q (phase t) - s ^ 2 * q (phase s)| ≤ 4 * (t - s) ^ (2 / 3 : ℝ) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have ht0 : 0 < t := hs.trans_lt hst
  have hh : 0 < t - s := sub_pos.mpr hst
  have hd : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
  let r := (t - s) ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hrpow (n : ℕ) : r ^ n = (t - s) ^ ((1 / 3 : ℝ) * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
  have hr2 : r ^ 2 = (t - s) ^ (2 / 3 : ℝ) := by norm_num [hrpow]
  have hr3 : r ^ 3 = t - s := by norm_num [hrpow]
  rw [← hr2]
  by_cases htr : t ≤ r
  · calc
      _ ≤ |t ^ 2 * q (phase t)| + |s ^ 2 * q (phase s)| := abs_sub _ _
      _ ≤ r ^ 2 * 1 + r ^ 2 * 1 := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg s)]
        gcongr <;> first | exact hq _ | linarith
      _ ≤ _ := by nlinarith
  · have hgap := square_gap hs hst.le
    have hdiv : (t ^ 2 - s ^ 2) / t ^ 2 ≤ 2 * (t - s) / t := by
      apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
      calc
        _ ≤ 2 * t * (t - s) := hgap
        _ = 2 * (t - s) / t * t ^ 2 := by field_simp [ht0.ne']
    have hsq : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht
    calc
      _ = |(t ^ 2 - s ^ 2) * q (phase t) + s ^ 2 * (q (phase t) - q (phase s))| := by
        congr 1
        ring
      _ ≤ (t ^ 2 - s ^ 2) + (t ^ 2 - s ^ 2) / t ^ 2 := by
        refine (abs_add_le ..).trans (add_le_add ?_ (by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact weighted_trig hq' hs hst.le ht0))
        rw [abs_mul, abs_of_nonneg hd]
        simpa using mul_le_mul_of_nonneg_left (hq (phase t)) hd
      _ ≤ 4 * (t - s) / t := by
        have hfirst : t ^ 2 - s ^ 2 ≤ 2 * (t - s) / t := by
          apply (le_div_iff₀ ht0).mpr
          calc
            _ ≤ (2 * t * (t - s)) * t := mul_le_mul_of_nonneg_right hgap ht0.le
            _ = (2 * (t - s)) * t ^ 2 := by ring
            _ ≤ (2 * (t - s)) * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = _ := mul_one _
        calc
          _ ≤ 2 * (t - s) / t + 2 * (t - s) / t := add_le_add hfirst hdiv
          _ = _ := by ring
      _ ≤ 4 * (t - s) / r :=
        div_le_div_of_nonneg_left (by positivity) hr (le_of_not_ge htr)
      _ = _ := by rw [← hr3]; field_simp [hr.ne']

private lemma holder_W : IsHolderPath 1 (2 / 3) W := by
  refine ⟨8, by norm_num, fun s hs t ht => ?_⟩
  wlog hst : s ≤ t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  refine (norm_two_le _).trans ?_
  have hcos := holder_trig Real.abs_cos_le_one Real.abs_cos_sub_cos_le hs.1 hst ht.2
  have hsin := holder_trig Real.abs_sin_le_one Real.abs_sin_sub_sin_le hs.1 hst ht.2
  change |t ^ 2 * Real.cos (phase t) - s ^ 2 * Real.cos (phase s)| +
      |t ^ 2 * Real.sin (phase t) - s ^ 2 * Real.sin (phase s)| ≤ _
  linarith

private noncomputable def cap (t u : ℝ) : ℝ := 2 * max 0 (min u (t ^ 4))

private noncomputable def sigma (t : ℝ) (x : E 1) : MatrixMap 1 2 :=
  M (cap t (x 0 - 1) * Real.sin (phase t)) (cap t (x 0 - 1) * Real.cos (phase t))

private lemma cap_nonneg (t u : ℝ) : 0 ≤ cap t u := by unfold cap; positivity

private lemma cap_le (t u : ℝ) : cap t u ≤ 2 * t ^ 4 := by
  have h : max 0 (min u (t ^ 4)) ≤ t ^ 4 :=
    max_le (by positivity) (min_le_right _ _)
  unfold cap
  linarith

private lemma cap_diff (a b u v : ℝ) :
    |cap a u - cap b v| ≤ 2 * max |u - v| |a ^ 4 - b ^ 4| := by
  unfold cap
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  gcongr
  exact ((abs_max_sub_max_le_max 0 (min u (a ^ 4)) 0 (min v (b ^ 4))).trans
    (by simpa using abs_min_sub_min_le_max u (a ^ 4) v (b ^ 4)))

private lemma fourth_gap {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    t ^ 4 - s ^ 4 ≤ 4 * (t - s) := by
  have ht0 : 0 ≤ t := hs.trans hst
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs (hst.trans ht)
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht
  calc
    _ = (t ^ 2 - s ^ 2) * (t ^ 2 + s ^ 2) := by ring
    _ ≤ (2 * t * (t - s)) * 2 :=
      mul_le_mul (square_gap hs hst) (by linarith) (by positivity) (by positivity)
    _ = (4 * (t - s)) * t := by ring
    _ ≤ (4 * (t - s)) * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := mul_one _

private lemma coeff_time {q : ℝ → ℝ} (hq : ∀ z, |q z| ≤ 1)
    (hq' : ∀ a b, |q a - q b| ≤ |a - b|)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (u : ℝ) :
    |cap t u * q (phase t) - cap s u * q (phase s)| ≤ 12 * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have ht0 := hs.trans_lt hst
  have hs4 : 0 ≤ t ^ 4 - s ^ 4 := sub_nonneg.mpr (by gcongr)
  have hs2 : s ^ 2 ≤ t ^ 2 := by gcongr
  have hd : 0 ≤ (t ^ 2 - s ^ 2) / t ^ 2 := div_nonneg (sub_nonneg.mpr hs2) (sq_nonneg _)
  have hcap : |cap t u - cap s u| ≤ 8 * (t - s) := by
    have h := cap_diff t s u u
    rw [sub_self, abs_zero, abs_of_nonneg hs4, max_eq_right hs4] at h
    linarith [fourth_gap hs hst.le ht]
  have hw : cap s u * |q (phase t) - q (phase s)| ≤ 4 * (t - s) := by
    calc
      _ ≤ (2 * s ^ 4) * |q (phase t) - q (phase s)| :=
        mul_le_mul_of_nonneg_right (cap_le _ _) (abs_nonneg _)
      _ = (2 * s ^ 2) * (s ^ 2 * |q (phase t) - q (phase s)|) := by ring
      _ ≤ (2 * s ^ 2) * ((t ^ 2 - s ^ 2) / t ^ 2) :=
        mul_le_mul_of_nonneg_left (weighted_trig hq' hs hst.le ht0) (by positivity)
      _ ≤ (2 * t ^ 2) * ((t ^ 2 - s ^ 2) / t ^ 2) := by gcongr
      _ = 2 * (t ^ 2 - s ^ 2) := by field_simp [ht0.ne']
      _ ≤ 2 * (2 * t * (t - s)) := by gcongr; exact square_gap hs hst.le
      _ = (4 * (t - s)) * t := by ring
      _ ≤ (4 * (t - s)) * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := mul_one _
  calc
    _ = |(cap t u - cap s u) * q (phase t) + cap s u * (q (phase t) - q (phase s))| := by
      congr 1
      ring
    _ ≤ |cap t u - cap s u| * 1 + cap s u * |q (phase t) - q (phase s)| := by
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (cap_nonneg _ _)]
    _ ≤ _ := by linarith

private lemma admissible : Admissible 1 1 24 (fun _ _ => (0 : E 1)) sigma := by
  refine ⟨measurable_const, ?_, ⟨4, ?_⟩, ?_, ?_, ?_⟩
  · unfold sigma M cap phase
    fun_prop
  · intro t ht x
    refine ⟨by simp, (norm_M _ _).trans ?_⟩
    have hc : cap t (x 0 - 1) ≤ 2 := by
      have h := cap_le t (x 0 - 1)
      linarith [pow_le_one₀ ht.1 ht.2 (n := 4)]
    rw [abs_mul, abs_mul, abs_of_nonneg (cap_nonneg _ _)]
    calc
      _ ≤ 2 * 1 + 2 * 1 :=
        add_le_add (mul_le_mul hc (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num))
          (mul_le_mul hc (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num))
      _ = _ := by norm_num
  · intro t ht x y
    simp only [sub_self, norm_zero]
    positivity
  · intro t ht x y
    refine (norm_M_sub ..).trans ?_
    have hcap : |cap t (x 0 - 1) - cap t (y 0 - 1)| ≤ 2 * ‖x - y‖ := by
      have h := cap_diff t t (x 0 - 1) (y 0 - 1)
      rw [sub_self (t ^ 4), abs_zero, max_eq_left (abs_nonneg _)] at h
      rw [show x 0 - 1 - (y 0 - 1) = (x - y) 0 by change _ = x 0 - y 0; ring] at h
      exact h.trans (mul_le_mul_of_nonneg_left (coord_le (x - y) 0) (by norm_num))
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]
    calc
      _ ≤ (2 * ‖x - y‖) * 1 + (2 * ‖x - y‖) * 1 :=
        add_le_add (mul_le_mul hcap (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
          (mul_le_mul hcap (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
      _ ≤ _ := by linarith [norm_nonneg (x - y)]
  · intro s hs t ht x
    wlog hst : s ≤ t
    · rw [norm_sub_rev, abs_sub_comm]
      exact this t ht s hs x (le_of_not_ge hst)
    rw [Real.rpow_one, abs_of_nonneg (sub_nonneg.mpr hst)]
    refine (norm_M_sub ..).trans ?_
    have hsin := coeff_time Real.abs_sin_le_one Real.abs_sin_sub_sin_le hs.1 hst ht.2 (x 0 - 1)
    have hcos := coeff_time Real.abs_cos_le_one Real.abs_cos_sub_cos_le hs.1 hst ht.2 (x 0 - 1)
    linarith

private noncomputable def F (t : ℝ) : MatrixMap 1 2 :=
  M (2 * t ^ 4 * Real.sin (phase t)) (2 * t ^ 4 * Real.cos (phase t))

private noncomputable def incr (s t : ℝ) : ℝ :=
  2 * s ^ 4 * t ^ 2 * Real.sin (phase s - phase t)

private lemma F_apply_delta (s t : ℝ) : F s (W t - W s) = incr s t • e := by
  rw [F, M_apply]
  congr 1
  change 2 * s ^ 4 * Real.sin (phase s) *
      (t ^ 2 * Real.cos (phase t) - s ^ 2 * Real.cos (phase s)) -
    2 * s ^ 4 * Real.cos (phase s) *
      (t ^ 2 * Real.sin (phase t) - s ^ 2 * Real.sin (phase s)) = incr s t
  rw [incr, Real.sin_sub]
  ring

private lemma sin_error (z : ℝ) : |Real.sin z - z| ≤ 2 * z ^ 2 := by
  by_cases h : |z| ≤ 1
  · rw [abs_sub_comm]
    have h3 : |z| ^ 3 ≤ z ^ 2 := by
      calc
        _ = |z| ^ 2 * |z| := by ring
        _ ≤ |z| ^ 2 * 1 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = _ := by rw [mul_one, sq_abs]
    exact (Real.abs_sub_sin_le z).trans (by linarith [sq_nonneg z])
  · have h1 : 1 ≤ |z| := le_of_not_ge h
    have hz : |z| ≤ z ^ 2 := by
      simpa [← pow_two, sq_abs] using mul_le_mul_of_nonneg_right h1 (abs_nonneg z)
    exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one z])

private lemma incr_error {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    |incr s t - (t ^ 4 - s ^ 4)| ≤ 20 * (t - s) ^ 2 := by
  have ht0 := hs.trans_lt hst
  rcases hs.eq_or_lt with rfl | hs
  · have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht
    have h4 : t ^ 4 ≤ t ^ 2 := by
      have h := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
      nlinarith
    simpa [incr, abs_of_nonneg (pow_nonneg ht0.le 4)] using
      h4.trans (show t ^ 2 ≤ 20 * t ^ 2 by nlinarith)
  let B := 2 * s ^ 4 * t ^ 2
  let θ := phase s - phase t
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlin : B * θ - (t ^ 4 - s ^ 4) = -(t ^ 2 - s ^ 2) ^ 2 := by
    dsimp [B, θ]
    rw [phase_sub hs ht0]
    field_simp [hs.ne', ht0.ne']
    ring
  have hquad : B * (2 * θ ^ 2) = 4 * ((t ^ 2 - s ^ 2) / t) ^ 2 := by
    dsimp [B, θ]
    rw [phase_sub hs ht0]
    field_simp [hs.ne', ht0.ne']
    ring
  have hd : 0 ≤ t ^ 2 - s ^ 2 := sub_nonneg.mpr (by gcongr)
  have hratio : (t ^ 2 - s ^ 2) / t ≤ 2 * (t - s) := by
    apply (div_le_iff₀ ht0).mpr
    calc
      _ ≤ 2 * t * (t - s) := square_gap hs.le hst.le
      _ = _ := by ring
  have hgap : t ^ 2 - s ^ 2 ≤ 2 * (t - s) := by
    calc
      _ ≤ 2 * t * (t - s) := square_gap hs.le hst.le
      _ = (2 * (t - s)) * t := by ring
      _ ≤ (2 * (t - s)) * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := mul_one _
  change |B * Real.sin θ - (t ^ 4 - s ^ 4)| ≤ _
  calc
    _ = |B * (Real.sin θ - θ) + (B * θ - (t ^ 4 - s ^ 4))| := by congr 1; ring
    _ ≤ B * (2 * θ ^ 2) + (t ^ 2 - s ^ 2) ^ 2 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg hB, hlin, abs_neg, abs_of_nonneg (sq_nonneg (t ^ 2 - s ^ 2))]
      exact add_le_add (mul_le_mul_of_nonneg_left (sin_error θ) hB) le_rfl
    _ ≤ 4 * (2 * (t - s)) ^ 2 + (2 * (t - s)) ^ 2 := by
      rw [hquad]
      have hnonneg : 0 ≤ (t ^ 2 - s ^ 2) / t := div_nonneg hd ht0.le
      gcongr
    _ = _ := by ring

private lemma hasYoung_F {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasYoungIntegral F W t ((t ^ 4) • e) := by
  intro ε hε
  refine ⟨ε / 21, by positivity, fun n p hp0 hpn mesh => ?_⟩
  have mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : p i ≤ p j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih => exact (ih (by omega)).trans (mesh k (by omega)).1.le
  have htel (f : ℝ → ℝ) :
      ∑ i ∈ Finset.range n, (f (p (i + 1)) - f (p i)) = f t - f 0 := by
    rw [Finset.sum_range_sub (fun i => f (p i)), hp0, hpn]
  simp only [F_apply_delta, ← Finset.sum_smul, ← sub_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  have hpow := htel (fun u => u ^ 4)
  simp only [zero_pow (by decide : (4 : ℕ) ≠ 0), sub_zero] at hpow
  rw [← hpow, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |incr (p i) (p (i + 1)) - (p (i + 1) ^ 4 - p i ^ 4)| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le (Finset.range n) (fun i => incr (p i) (p (i + 1)) - (p (i + 1) ^ 4 - p i ^ 4))
    _ ≤ ∑ i ∈ Finset.range n, (20 * (ε / 21)) * (p (i + 1) - p i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hin := Finset.mem_range.mp hi
      have hs : 0 ≤ p i := by rw [← hp0]; exact mono (Nat.zero_le i) hin.le
      have hb : p (i + 1) ≤ 1 := by rw [← hpn] at ht; exact (mono (by omega) le_rfl).trans ht.2
      have ⟨hlt, hm⟩ := mesh i hin
      refine (incr_error hs hlt hb).trans ?_
      calc
        _ = (20 * (p (i + 1) - p i)) * (p (i + 1) - p i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm.le (by norm_num)) (sub_nonneg.mpr hlt.le)
    _ = (20 * (ε / 21)) * t := by rw [← Finset.mul_sum, Finset.sum_range_sub p, hp0, hpn, sub_zero]
    _ ≤ (20 * (ε / 21)) * 1 := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    _ < ε := by linarith

private noncomputable def x (k t : ℝ) : E 1 := (1 + k * t ^ 4) • e

private lemma x_coord (k t : ℝ) (i : Fin 1) : x k t i = 1 + k * t ^ 4 := by
  simp [x, PiLp.smul_apply, e_coord, smul_eq_mul]

private lemma holder_x {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    IsHolderPath 1 (3 / 5) (x k) := by
  refine ⟨4, by norm_num, fun s hs t ht => ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have hh : 0 < t - s := sub_pos.mpr hst
  have hh1 : t - s ≤ 1 := by linarith [hs.1, ht.2]
  have hs0 : 0 ≤ s := hs.1
  have h4 : 0 ≤ t ^ 4 - s ^ 4 := sub_nonneg.mpr (by gcongr)
  have hpow : t - s ≤ (t - s) ^ (3 / 5 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num : (3 / 5 : ℝ) ≤ 1)
  rw [x, x, ← sub_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs,
    show (1 + k * t ^ 4) - (1 + k * s ^ 4) = k * (t ^ 4 - s ^ 4) by ring,
    abs_of_nonneg (mul_nonneg hk h4), abs_of_pos hh]
  calc
    _ ≤ 1 * (t ^ 4 - s ^ 4) := mul_le_mul_of_nonneg_right hk1 h4
    _ = t ^ 4 - s ^ 4 := one_mul _
    _ ≤ 4 * (t - s) := fourth_gap hs.1 hst.le ht.2
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

private lemma solution_x {k : ℝ} (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1,
      HasYoungIntegral (fun s => sigma s (x k s)) W t ((k * t ^ 4) • e)) :
    IsSolution 1 (3 / 5) e (fun _ _ => 0) sigma W (x k) := by
  refine ⟨holder_x hk hk1, (fun t => (k * t ^ 4) • e), x k, (fun _ => 0), fun t ht => ?_⟩
  refine ⟨hy t ht, by simp [x, add_smul], ?_, by simp⟩
  intro i
  have hzero (s : ℝ) : max 0 (-(x k s i)) = 0 := by
    rw [x_coord, max_eq_left]
    have hn : 0 ≤ k * s ^ 4 := mul_nonneg hk (by positivity)
    linarith
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, _, rfl⟩
    change max 0 (-(x k s i)) ≤ 0
    rw [hzero s]
  · intro a ha
    apply ha
    exact ⟨0, ⟨le_rfl, ht.1⟩, hzero 0⟩

private lemma sol_zero : IsSolution 1 (3 / 5) e (fun _ _ => 0) sigma W (x 0) := by
  apply solution_x le_rfl zero_le_one
  intro t ht ε hε
  refine ⟨1, zero_lt_one, fun n p _ _ _ => ?_⟩
  have hz (s : ℝ) : sigma s (x 0 s) = 0 := by
    have hcap : cap s 0 = 0 := by simp [cap, min_eq_left (show 0 ≤ s ^ 4 by positivity)]
    ext v i
    simp [sigma, x_coord, hcap, M_apply, e_coord]
  simpa [hz] using hε

private lemma sol_one : IsSolution 1 (3 / 5) e (fun _ _ => 0) sigma W (x 1) := by
  apply solution_x zero_le_one le_rfl
  intro t ht
  have he (s : ℝ) : sigma s (x 1 s) = F s := by
    have hcap : cap s (s ^ 4) = 2 * s ^ 4 := by
      simp [cap, max_eq_right (show 0 ≤ s ^ 4 by positivity)]
    rw [sigma, x_coord, one_mul, add_sub_cancel_left, hcap, F]
  simpa only [he, one_mul] using hasYoung_F ht

end OMA.Mo277384Counterexample

open OMA.Mo277384Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277384.main) := by
  intro h
  have he := h 1 2 Nat.one_pos (by norm_num) 1 (3 / 5) (2 / 3) 1 24
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    e (fun i => by rw [e_coord]; exact zero_lt_one) (fun _ _ => 0) sigma admissible
    W W_zero holder_W (x 0) (x 1) sol_zero sol_one
  have h1 := he (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hc := congrArg (fun v : OMA.S_mo_277384.E 1 => v 0) h1
  norm_num [x_coord] at hc
