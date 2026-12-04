import OMAStatements.S_mo_336405

open OMA.S_mo_336405
open Filter Topology Asymptotics

lemma OMA.mo336405_radius_nonneg (n : ℕ) : 0 ≤ radius n := by
  cases n with
  | zero => rw [radius]
  | succ n =>
    rw [radius]
    positivity

lemma OMA.mo336405_summable (k : ℕ) :
    Summable (fun n => mass n * radius n ^ k) := by
  apply (summable_nat_add_iff 1).mp
  have hbase : |(1 / 2 : ℝ) ^ (2 + k)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have heq : (fun n => mass (n + 1) * radius (n + 1) ^ k) =
      fun n : ℕ => ((1 / 2 : ℝ) ^ (2 + k)) ^ n := by
    funext n
    simp only [mass, height, radius, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [heq]
  exact summable_geometric_of_abs_lt_one hbase

lemma OMA.mo336405_chart_bound (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : DifferentiableAt ℝ γ 0) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝 0, dist (γ t) (γ 0) ≤ C * |t| := by
  have ho : (fun t : ℝ => γ t - γ 0) =O[𝓝 0] (fun t => t - 0) :=
    hγ.hasFDerivAt.isBigO_sub
  obtain ⟨C, _, hC⟩ := ho.exists_pos
  refine ⟨C, ?_⟩
  filter_upwards [hC.bound] with t ht
  change ‖γ t - γ 0‖ ≤ C * ‖t - 0‖ at ht
  simpa [dist_eq_norm, Real.norm_eq_abs] using ht

theorem OMA.solution : type_of% @OMA.S_mo_336405.main := by
  constructor
  · refine ⟨OMA.mo336405_summable 2, fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
    · simpa using OMA.mo336405_summable 0
    · intro n m
      have hn := OMA.mo336405_radius_nonneg n
      have hm := OMA.mo336405_radius_nonneg m
      have hs := Real.sq_sqrt (abs_nonneg (height n - height m))
      have ht := Real.sqrt_nonneg |height n - height m|
      have hsq : |radius n - radius m| ^ 2 ≤ |height n - height m| := by
        rw [sq_abs, height, height]
        rcases le_total (radius m) (radius n) with h | h
        · rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn hm)])]
          nlinarith [mul_nonneg (sub_nonneg.mpr h) hm]
        · rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hn hm)])]
          nlinarith [mul_nonneg (sub_nonneg.mpr h) hn]
      have hle : |radius n - radius m| ≤ Real.sqrt |height n - height m| := by
        nlinarith [abs_nonneg (radius n - radius m)]
      linarith
  · intro γ hγ h
    obtain ⟨_, g, hg, hsum, hpairs⟩ := h
    obtain ⟨C, hC⟩ := OMA.mo336405_chart_bound γ hγ
    have hr : Tendsto (fun n : ℕ => radius (n + 1)) atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    have hh : Tendsto (fun n : ℕ => height (n + 1)) atTop (𝓝 0) := by
      simpa [height] using hr.pow 2
    have hsq : Tendsto (fun n : ℕ => (radius (n + 1) * g (n + 1)) ^ 2)
        atTop (𝓝 0) := by
      have ht := ((summable_nat_add_iff 1).mpr hsum).tendsto_atTop_zero
      simpa [mass, height, mul_pow] using ht
    have hrg : Tendsto (fun n : ℕ => radius (n + 1) * g (n + 1))
        atTop (𝓝 0) := by
      have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
      have heq : (fun n : ℕ => Real.sqrt ((radius (n + 1) * g (n + 1)) ^ 2)) =
          fun n => radius (n + 1) * g (n + 1) := by
        funext n
        exact Real.sqrt_sq (mul_nonneg (OMA.mo336405_radius_nonneg _) (hg _))
      simpa only [Function.comp_def, Real.sqrt_zero, heq] using ht
    have hzero : Tendsto (fun n : ℕ => C * (radius (n + 1) * g (n + 1) +
        radius (n + 1) * g 0)) atTop (𝓝 0) := by
      simpa using (hrg.add (hr.mul_const (g 0))).const_mul C
    have hsmall := hzero.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
    have hchart := hh.eventually hC
    have hbad : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hsmall, hchart] with n hn hdist
      have hrpos : 0 < radius (n + 1) := by
        rw [radius]
        positivity
      have hh0 : height 0 = 0 := by norm_num [height, radius]
      have hp := hpairs (n + 1) 0
      change |radius (n + 1) - radius 0| ≤
        dist (γ (height (n + 1))) (γ (height 0)) * (g (n + 1) + g 0) at hp
      rw [hh0, show radius 0 = 0 from rfl, sub_zero, abs_of_pos hrpos] at hp
      change dist (γ (height (n + 1))) (γ 0) ≤ C * |radius (n + 1) ^ 2| at hdist
      rw [abs_of_nonneg (sq_nonneg _)] at hdist
      have hprod := mul_le_mul_of_nonneg_right hdist (add_nonneg (hg (n + 1)) (hg 0))
      have hineq := hp.trans hprod
      have hlt : C * radius (n + 1) ^ 2 * (g (n + 1) + g 0) < radius (n + 1) := by
        calc
          _ = radius (n + 1) * (C * (radius (n + 1) * g (n + 1) +
              radius (n + 1) * g 0)) := by ring
          _ < radius (n + 1) * 1 := mul_lt_mul_of_pos_left hn hrpos
          _ = _ := mul_one _
      exact (not_lt_of_ge hineq) hlt
    obtain ⟨_, hn⟩ := hbad.exists
    exact hn
