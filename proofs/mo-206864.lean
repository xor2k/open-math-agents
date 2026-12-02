import OMAStatements.S_mo_206864

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

private abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- A smooth compactly supported function which is one on the unit ball.
adapted from `bump_facts` in mo-480241.lean. -/
private theorem exists_unit_bump (N : ℕ) :
    ∃ b : Space N → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      (∀ x, b x ≤ 1) ∧ (∀ x ∈ closedBall 0 1, b x = 1) := by
  let b : ContDiffBump (0 : Space N) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, fun _ => b.le_one,
    fun _ hx => b.one_of_mem_closedBall hx⟩

/-- The squared gradient integral is invariant under translation and quadratic under scaling. -/
private theorem energy_scaled_translate {N : ℕ} {b : Space N → ℝ}
    (hb : Differentiable ℝ b) (c : Space N) (a : ℝ) :
    (∫ x, ‖fderiv ℝ (fun y => a * b (y - c)) x‖ ^ 2) =
      a ^ 2 * ∫ x, ‖fderiv ℝ b x‖ ^ 2 := by
  have hd (x : Space N) :
      HasFDerivAt (fun y => b (y - c)) (fderiv ℝ b (x - c)) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      ((hb (x - c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c))
  calc
    _ = ∫ x, a ^ 2 * ‖fderiv ℝ b (x - c)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards with x
      rw [fderiv_const_mul (hd x).differentiableAt, (hd x).fderiv, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
    _ = a ^ 2 * ∫ x, ‖fderiv ℝ b (x - c)‖ ^ 2 := integral_const_mul _ _
    _ = _ := by rw [integral_sub_right_eq_self (fun x => ‖fderiv ℝ b x‖ ^ 2) c]

theorem OMA.solution : type_of% @OMA.S_mo_206864.main := by
  intro N hN
  let p : ℝ := 2 * (N : ℝ) / ((N : ℝ) - 2)
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos (by linarith) (by linarith)
  let F (x : Space N) (t : ℝ) : ℝ := |t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))
  have hcont {X : Type} [TopologicalSpace X] {w : X → Space N} {f : X → ℝ}
      (hw : Continuous w) (hf : Continuous f) : Continuous (fun x => F (w x) (f x)) := by
    exact ((Real.continuous_rpow_const hp.le).comp hf.abs).mul
      (continuous_const.min (continuous_const.max
        ((hw.norm.add continuous_const).mul (hf.sub continuous_const))))
  have hnonneg (x : Space N) (t : ℝ) : 0 ≤ F x t := by
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (le_min zero_le_one (le_max_left _ _))
  have hzero (x : Space N) {t : ℝ} (ht : t ≤ 1) : F x t = 0 := by
    have h : (‖x‖ + 1) * (t - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
    simp [F, max_eq_left h]
  have hint {f : Space N → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
      Integrable (fun x => F x (f x)) := by
    apply (hcont (w := id) continuous_id hf).integrable_of_hasCompactSupport
    apply hs.mono
    intro x hx h
    apply hx
    change F x (f x) = 0
    rw [h]
    exact hzero x zero_le_one
  refine ⟨F, fun x => hcont (w := fun _ => x) (f := id) continuous_const continuous_id,
    fun t => (hcont (w := id) (f := fun _ => t) continuous_id continuous_const).measurable,
    ?_, ?_⟩
  · intro x t
    rw [abs_of_nonneg (hnonneg x t)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) (min_le_left _ _)
  obtain ⟨b, hb, hbcs, hble, hb1⟩ := exists_unit_bump N
  let e : Space N := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let c (k : ℕ) : Space N := ((k : ℝ) + 1) • e
  let d (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let u (k : ℕ) (x : Space N) : ℝ := b (x - c k)
  let v (k : ℕ) (x : Space N) : ℝ := (1 + d k) * u k x
  have hdpos (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hdle (k : ℕ) : d k ≤ 1 := by
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hu (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u k) :=
    hb.comp (contDiff_id.sub contDiff_const)
  have hv (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v k) := contDiff_const.mul (hu k)
  have huc (k : ℕ) : HasCompactSupport (u k) :=
    hbcs.comp_homeomorph (Homeomorph.subRight (c k))
  have hvc (k : ℕ) : HasCompactSupport (v k) := (huc k).mul_left (f := fun _ => 1 + d k)
  have hiv (k : ℕ) : Integrable (fun x => F x (v k x)) := hint (hv k).continuous (hvc k)
  let A : ℝ := ∫ x, ‖fderiv ℝ b x‖ ^ 2
  have hE := energy_scaled_translate (hb.differentiable (by simp))
  refine ⟨u, v, fun k => ⟨hu k, huc k, hv k, hvc k⟩,
    fun k => ⟨hint (hu k).continuous (huc k), hiv k⟩, ?_, ?_, ?_⟩
  · have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
    refine ⟨4 * A, fun k => ⟨?_, ?_⟩⟩
    · have h := hE (c k) 1
      simp only [one_mul, one_pow] at h
      change (∫ x, ‖fderiv ℝ (fun y => b (y - c k)) x‖ ^ 2) ≤ 4 * A
      rw [h]
      change A ≤ 4 * A
      linarith
    · change (∫ x, ‖fderiv ℝ (fun y => (1 + d k) * b (y - c k)) x‖ ^ 2) ≤ 4 * A
      rw [hE]
      change (1 + d k) ^ 2 * A ≤ 4 * A
      apply mul_le_mul_of_nonneg_right _ hA
      have hh : 0 ≤ (1 + d k : ℝ) := by linarith [hdpos k]
      nlinarith [mul_nonneg hh (sub_nonneg.mpr (hdle k))]
  · have hlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim' : Tendsto (fun k => (-d k) ^ 2 * A) atTop (𝓝 0) := by
      simpa using (hlim.neg.pow 2).mul_const A
    apply hlim'.congr
    intro k
    have hsub : (fun y => u k y - v k y) = fun y => (-d k) * b (y - c k) := by
      funext y
      dsimp [u, v]
      ring
    rw [hsub, hE]
  · classical
    let B : Set (Space N) := ball 0 1
    let ε : ℝ := (volume : Measure (Space N)).real B
    have hvol (z : Space N) : volume (ball z 1) ≠ (⊤ : ℝ≥0∞) :=
      ((measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall z 1).measure_lt_top).ne
    have hε : 0 < ε :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' (hvol 0)
    refine ⟨ε, hε, fun k => ?_⟩
    have hFu : (∫ x, F x (u k x)) = 0 := by
      simp only [u, hzero _ (hble _), integral_zero]
    have hplateau (x : Space N) (hx : x ∈ ball (c k) 1) : 1 ≤ F x (v k x) := by
      have hx' : ‖x - c k‖ < 1 := by simpa [dist_eq_norm] using (mem_ball.mp hx)
      have hx₀ : x - c k ∈ closedBall (0 : Space N) 1 :=
        mem_closedBall_zero_iff.mpr hx'.le
      have hvalue : v k x = 1 + d k := by simp [v, u, hb1 _ hx₀]
      have hc : ‖c k‖ = (k : ℝ) + 1 := by
        change ‖((k : ℝ) + 1) • e‖ = (k : ℝ) + 1
        rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hxnorm : (k : ℝ) + 1 ≤ ‖x‖ + 1 := by
        have h := norm_sub_norm_le (c k) x
        rw [hc, norm_sub_rev] at h
        linarith
      have hprod : 1 ≤ (‖x‖ + 1) * (v k x - 1) := by
        rw [hvalue, add_sub_cancel_left]
        calc
          1 = ((k : ℝ) + 1) * d k := by
            change 1 = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1))
            rw [one_div, mul_inv_cancel₀ (by positivity)]
          _ ≤ _ := mul_le_mul_of_nonneg_right hxnorm (hdpos k).le
      have hbase : 1 ≤ v k x := by rw [hvalue]; linarith [hdpos k]
      have hpow := Real.rpow_le_rpow zero_le_one
        (hbase.trans (le_abs_self (v k x))) hp.le
      simpa [F, min_eq_left (hprod.trans (le_max_right _ _))] using hpow
    have hIndicator : Integrable ((ball (c k) 1).indicator (1 : Space N → ℝ)) :=
      (integrableOn_const (C := (1 : ℝ)) (hvol (c k))).integrable_indicator
        measurableSet_ball
    have hlower := integral_mono hIndicator (hiv k) (show
        (ball (c k) 1).indicator (1 : Space N → ℝ) ≤ fun x => F x (v k x) by
      intro x
      by_cases hx : x ∈ ball (c k) 1
      · simpa [hx] using hplateau x hx
      · simpa [hx] using hnonneg x (v k x))
    have htranslate : (fun x => B.indicator (1 : Space N → ℝ) (x - c k)) =
        (ball (c k) 1).indicator 1 := by
      funext x
      have hx : x - c k ∈ B ↔ x ∈ ball (c k) 1 := by
        simp [B, mem_ball, dist_eq_norm]
      simp [indicator_apply, hx]
    have hεint : (∫ x, (ball (c k) 1).indicator (1 : Space N → ℝ) x) = ε := by
      rw [← htranslate, integral_sub_right_eq_self (B.indicator (1 : Space N → ℝ)),
        integral_indicator_one measurableSet_ball]
    rw [hFu, zero_sub, abs_neg]
    exact (hεint ▸ hlower).trans (le_abs_self _)
