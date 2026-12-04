import OMAStatements.S_mo_422815
open OMA.S_mo_422815
open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace MaximalCounterexample

lemma ball_finite (x r : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Metric.ball x r)) := by
  apply isFiniteMeasure_restrict.mpr
  rw [Real.volume_ball]
  exact ENNReal.ofReal_ne_top

lemma mu_finite : IsFiniteMeasure (μ : Measure ℝ) := ball_finite 0 1

noncomputable def spike (c d : ℝ) : ℝ → ℝ :=
  (Metric.ball c d).indicator (fun _ => (2 * d)⁻¹)

lemma spike_nonneg {c d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ spike c d x := by
  classical
  by_cases hx : x ∈ Metric.ball c d <;> simp [spike, hx, inv_nonneg, hd.le]

lemma spike_le {c d : ℝ} (hd : 0 < d) (x : ℝ) : spike c d x ≤ (2 * d)⁻¹ := by
  classical
  by_cases hx : x ∈ Metric.ball c d <;> simp [spike, hx, inv_nonneg, hd.le]

lemma spike_integrable {c d : ℝ} : Integrable (spike c d) (μ : Measure ℝ) := by
  unfold spike
  let := mu_finite
  exact (integrable_const _).indicator Metric.isOpen_ball.measurableSet

lemma spike_integral {c d : ℝ} (hd : 0 < d)
    (hc : Metric.ball c d ⊆ (dom : Set ℝ)) :
    ∫ x, |spike c d x| ∂(μ : Measure ℝ) = 1 := by
  simp_rw [abs_of_nonneg (spike_nonneg hd _)]
  rw [spike, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const]
  change ((μ : Measure ℝ) (Metric.ball c d)).toReal * (2 * d)⁻¹ = 1
  rw [μ, Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hc,
    Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

lemma value_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ maximal 1 f x := by
  apply Real.sSup_nonneg
  rintro v ⟨r, hr, _, rfl⟩
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  exact div_nonneg (sq_nonneg _) (pow_nonneg hr.le _)

lemma spike_bdd {c d x : ℝ} (hd : 0 < d)
    (hc : Metric.ball c d ⊆ (dom : Set ℝ)) :
    BddAbove {v : ℝ | ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ (dom : Set ℝ) ∧
        v = (∫ y in Metric.ball x r, |spike c d y|) ^ (1 + (1 : ℝ)) /
          r ^ Module.finrank ℝ ℝ} := by
  refine ⟨2 * (2 * d)⁻¹, ?_⟩
  rintro v ⟨r, hr, hball, rfl⟩
  have heq : (volume : Measure ℝ).restrict (Metric.ball x r) =
      (μ : Measure ℝ).restrict (Metric.ball x r) :=
    (Measure.restrict_restrict_of_subset hball).symm
  have hint : Integrable (fun y => |spike c d y|) ((volume : Measure ℝ).restrict (Metric.ball x r)) := by
    rw [heq]
    exact (spike_integrable (c := c) (d := d)).abs.restrict
  let I := ∫ y in Metric.ball x r, |spike c d y|
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hI1 : I ≤ 1 := by
    dsimp [I]
    rw [heq, ← spike_integral hd hc]
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (spike_integrable (c := c) (d := d)).abs
  have hI2 : I ≤ 2 * r * (2 * d)⁻¹ := by
    let := ball_finite x r
    have hh := integral_mono hint
      (integrable_const ((2 * d)⁻¹) : Integrable (fun _ : ℝ => (2 * d)⁻¹)
        ((volume : Measure ℝ).restrict (Metric.ball x r)))
      (fun y => (abs_of_nonneg (spike_nonneg hd y)).trans_le (spike_le hd y))
    rw [setIntegral_const] at hh
    change I ≤ (volume (Metric.ball x r)).toReal * (2 * d)⁻¹ at hh
    rwa [Real.volume_ball, ENNReal.toReal_ofReal (by positivity)] at hh
  change I ^ (1 + (1 : ℝ)) / r ^ Module.finrank ℝ ℝ ≤ _
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, Module.finrank_self, pow_one]
  apply (div_le_iff₀ hr).2
  calc
    I ^ 2 ≤ I := by nlinarith
    _ ≤ 2 * r * (2 * d)⁻¹ := hI2
    _ = _ := by ring

lemma spike_lower {c d x r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hc : Metric.ball c d ⊆ Metric.ball x r)
    (hx : Metric.ball x r ⊆ (dom : Set ℝ)) :
    1 / r ≤ maximal 1 (spike c d) x := by
  have hset : Metric.ball c d ∩ Metric.ball x r = Metric.ball c d := inter_eq_left.mpr hc
  have hi : ∫ y in Metric.ball x r, |spike c d y| = 1 := by
    rw [← spike_integral hd (hc.trans hx)]
    simp_rw [abs_of_nonneg (spike_nonneg hd _)]
    rw [spike, integral_indicator Metric.isOpen_ball.measurableSet,
      integral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet, hset]
    rw [μ, Measure.restrict_restrict_of_subset (hc.trans hx)]
  apply le_csSup (spike_bdd (x := x) hd (hc.trans hx))
  refine ⟨r, hr, hx, ?_⟩
  rw [hi, Real.one_rpow, Module.finrank_self, pow_one]

lemma coe_sum {ι : Type} (s : Finset ι) (g : ι → Classes (E := ℝ)) :
    (fun x => (∑ j ∈ s, g j) x) =ᵐ[(μ : Measure ℝ)] (fun x => ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [AEEqFun.coeFn_zero (μ := (μ : Measure ℝ)) (β := ℝ)] with x hx
    simpa using hx
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [AEEqFun.coeFn_add (g j) (∑ k ∈ s, g k), ih] with x hx hy
    simpa only [Pi.add_apply, hy] using hx

noncomputable def harmonicSum (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

noncomputable def grid (n j : ℕ) : ℝ → ℝ :=
  spike ((j : ℝ) / (4 * n)) (1 / (8 * n))

lemma grid_support {n j : ℕ} (hn : 2 ≤ n) (hj : j ∈ Finset.range (2*n+1)) :
    Metric.ball ((j : ℝ) / (4*n)) (1 / (8*n)) ⊆ (dom : Set ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj' : (j : ℝ) ≤ 2 * n := by
    have := Finset.mem_range.mp hj
    exact_mod_cast (show j ≤ 2*n by omega)
  apply Metric.ball_subset_ball'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) / (4*n))]
  have h₁ : (j : ℝ) / (4*n) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have h₂ : (1 : ℝ) / (8*n) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  linarith

lemma grid_sum {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/4)) :
    2 * n * harmonicSum n ≤ ∑ j ∈ Finset.range (2*n+1), maximal 1 (grid n j) x := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let m := ⌈4 * (n : ℝ) * x⌉₊
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 / 4 := hx.2
  have hceil0 : 4 * (n : ℝ) * x ≤ m := Nat.le_ceil _
  have hceil1 : (m : ℝ) < 4 * (n : ℝ) * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : m ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hsub : (Finset.range n).image (fun k => m+k) ⊆ Finset.range (2*n+1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  calc
    2 * n * harmonicSum n = ∑ k ∈ Finset.range n, (2*n) * (1 / ((k : ℝ) + 1)) := by
      simp only [harmonicSum, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range n, maximal 1 (grid n (m+k)) x := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (k : ℝ) < n := by exact_mod_cast (Finset.mem_range.mp hk)
      let r : ℝ := ((k : ℝ) + 2) / (4*n)
      have hr : 0 < r := by dsimp [r]; positivity
      have hball : Metric.ball x r ⊆ (dom : Set ℝ) := by
        apply Metric.ball_subset_ball'
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
        have hr' : r ≤ 1/2 := by
          apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ)*n)).2
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        linarith
      have hdist0 : 0 ≤ ((↑(m+k) : ℝ) / (4*n)) - x := by
        rw [sub_nonneg, le_div_iff₀ (by positivity), Nat.cast_add]
        have : (0 : ℝ) ≤ k := by positivity
        nlinarith
      have hdist1 : ((↑(m+k) : ℝ) / (4*n)) - x ≤ ((k : ℝ)+1) / (4*n) := by
        apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ (by positivity : 0 < (4 : ℝ)*n)).2
        rw [add_mul, div_mul_cancel₀ _ (by positivity), Nat.cast_add]
        nlinarith
      have hsmall : Metric.ball ((↑(m+k) : ℝ) / (4*n)) (1 / (8*n)) ⊆
          Metric.ball x r := by
        apply Metric.ball_subset_ball'
        rw [Real.dist_eq, abs_of_nonneg hdist0]
        calc
          _ ≤ 1 / (8*n) + ((k : ℝ)+1)/(4*n) := add_le_add_right hdist1 _
          _ ≤ r := by
            dsimp [r]
            field_simp
            nlinarith
      refine le_trans ?_ (spike_lower (by positivity) hr hsmall hball)
      dsimp [r]
      have hk0 : (0 : ℝ) ≤ k := by positivity
      field_simp
      nlinarith
    _ = ∑ j ∈ (Finset.range n).image (fun k => m+k), maximal 1 (grid n j) x := by
      rw [Finset.sum_image]
      intro i _ j _ eq
      exact Nat.add_left_cancel eq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => value_nonneg (grid n j) x)

end MaximalCounterexample

open MaximalCounterexample

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422815.main) := by
  classical
  intro h
  have hd : 0 < Module.finrank ℝ ℝ := by rw [Module.finrank_self]; decide
  obtain ⟨X, N, hx, _, C, hC, p, hp, hmax⟩ := h ℝ hd 1 (by norm_num)
  unfold NormsSubspace at hx
  obtain ⟨hcore, _, D, hD, hweak⟩ := hx
  let : Norm X := ⟨N⟩
  let : NormedAddCommGroup X := NormedAddCommGroup.ofCore hcore
  let := mu_finite
  have hh : Tendsto harmonicSum atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have he : ∀ᶠ n in atTop, 12 * D * C + 1 ≤ harmonicSum n :=
    (tendsto_atTop.1 hh) _
  obtain ⟨n, hn, hH⟩ := (eventually_ge_atTop (2 : ℕ) |>.and he).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let s := Finset.range (2*n+1)
  let f (j : ℕ) := grid n (j % (2*n+1))
  have hsupp (j : ℕ) : Metric.ball (((j % (2*n+1) : ℕ) : ℝ) / (4*n)) (1 / (8*n)) ⊆ (dom : Set ℝ) :=
    grid_support hn (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hm (j : ℕ) : ∫ x, |f j x| ∂(μ : Measure ℝ) = 1 :=
    spike_integral (by positivity) (hsupp j)
  have hg (j : ℕ) : ∃ g : X, N g ≤ C ∧
      (fun x => (g : Classes (E := ℝ)) x) =ᵐ[(μ : Measure ℝ)] maximal 1 (f j) := by
    obtain ⟨hf, hmemb, hN⟩ := hmax (f j) spike_integrable
    refine ⟨⟨AEEqFun.mk (maximal 1 (f j)) hf, hmemb⟩, ?_, AEEqFun.coeFn_mk _ _⟩
    rwa [hm, Real.one_rpow, mul_one] at hN
  choose g hNg hAg using hg
  let G : X := ∑ j ∈ s, g j
  have hNG : N G ≤ ((2 : ℝ)*n+1)*C := by
    calc
      N G ≤ ∑ j ∈ s, N (g j) := by
        exact norm_sum_le s g
      _ ≤ ∑ _j ∈ s, C := Finset.sum_le_sum (fun j _ => hNg j)
      _ = _ := by simp [s, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  have hAG : (fun x => (G : Classes (E := ℝ)) x) =ᵐ[(μ : Measure ℝ)]
      (fun x => ∑ j ∈ s, maximal 1 (grid n j) x) := by
    dsimp only [G]
    rw [Submodule.coe_sum]
    apply (coe_sum s (fun j => (g j : Classes (E := ℝ)))).trans
    filter_upwards [(s.eventually_all).2 (fun j _ => hAg j)] with x hx
    apply Finset.sum_congr rfl
    intro j hj
    rw [hx j hj]
    dsimp [f]
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  let t : ℝ := n * harmonicSum n
  have hH0 : 0 < harmonicSum n := by nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hD) hC]
  have ht : 0 < t := mul_pos hn' hH0
  let J := Ioo (0 : ℝ) (1/4)
  have hJ : J ⊆ (dom : Set ℝ) := by
    intro x hx
    change x ∈ J at hx
    change dist x 0 < 1
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    linarith [hx.2]
  have hJm : ((μ : Measure ℝ) J).toReal = 1/4 := by
    rw [μ, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hJ, Real.volume_Ioo]
    norm_num [J]
  have hlevel : J ≤ᵐ[(μ : Measure ℝ)] {x | t < |(G : Classes (E := ℝ)) x|} := by
    filter_upwards [hAG] with x hx
    intro hxJ
    change t < |(G : Classes (E := ℝ)) x|
    have hlo := grid_sum hn hxJ
    rw [hx]
    apply lt_of_lt_of_le _ (le_abs_self _)
    change t < ∑ j ∈ Finset.range (2*n+1), maximal 1 (grid n j) x
    linarith
  have hlev : 1/4 ≤ ((μ : Measure ℝ) {x | t < |(G : Classes (E := ℝ)) x|}).toReal := by
    rw [← hJm]
    exact ENNReal.toReal_mono (measure_lt_top _ _).ne (measure_mono_ae hlevel)
  have hlow : t * (1/4) ≤ weakLevel (G : Classes (E := ℝ)) t :=
    mul_le_mul_of_nonneg_left hlev ht.le
  have hu := (hlow.trans (hweak G t ht)).trans
    (mul_le_mul_of_nonneg_left hNG hD.le)
  have hcut : (2 : ℝ) * n + 1 ≤ 3 * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcut hC.le) hD.le)
  have hcontra : harmonicSum n ≤ 12 * D * C := by
    apply (mul_le_mul_iff_right₀ hn').mp
    dsimp [t] at hu'
    linarith only [hu']
  linarith
