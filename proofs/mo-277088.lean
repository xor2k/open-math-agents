import OMAStatements.S_mo_277088
open OMA.S_mo_277088
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

abbrev D (n : ℕ) := EuclideanSpace ℝ (Fin n)


lemma hs_finrank (n : ℕ) : Module.finrank ℝ (D n) = n := by simp [D]

lemma hs_ball {n : ℕ} [Nontrivial (D n)] (x : D n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ n * volume.real (ball (0 : D n) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall volume x hr, hs_finrank, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

lemma hs_diff {n : ℕ} (f : D n → ℂ) (hf : Integrable f) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - f x‖)
      (𝓝[>] 0) (𝓝 0) := by
  let v := Besicovitch.vitaliFamily (volume : Measure (D n))
  filter_upwards [v.ae_tendsto_average_norm_sub hf.locallyIntegrable] with x hx
  apply hx.comp
  rw [v.tendsto_filterAt_iff]
  constructor
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change closedBall x r ∈ (Besicovitch.vitaliFamily volume).setsAt x
    simpa [Besicovitch.vitaliFamily] using
      (show ∃ r' : ℝ, 0 < r' ∧ closedBall x r' = closedBall x r from ⟨r, hr, rfl⟩)
  · intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with r hr
    exact closedBall_subset_closedBall (le_of_lt hr)

noncomputable def hs_conv {n : ℕ} (φ : SchwartzMap (D n) ℂ) (f : D n → ℂ)
    (t : ℝ) (x : D n) : ℂ := ∫ y, f y * dilate t φ (x - y)

lemma hs_conv_eq {n : ℕ} (φ : SchwartzMap (D n) ℂ) (f : D n → ℂ)
    (t : ℝ) (x : D n) :
    hs_conv φ f t x = ∫ y, f (x - y) * dilate t φ y := by
  rw [hs_conv, ← integral_sub_left_eq_self (fun y => f y * dilate t φ (x - y)) volume x]
  simp

lemma hs_balance {n : ℕ} (φ : SchwartzMap (D n) ℂ) {t : ℝ} (ht : 0 < t)
    (hφ : ∫ y, φ y = 1) (x : D n) : ∫ y, dilate t φ (x - y) = 1 := by
  rw [integral_sub_left_eq_self _ volume x]
  simp only [dilate, integral_smul]
  rw [Measure.integral_comp_inv_smul volume (fun y => φ y) t, hs_finrank,
    abs_of_pos (pow_pos ht _), hφ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

lemma hs_bound {n : ℕ} (φ : SchwartzMap (D n) ℂ) (t : ℝ) (y : D n) :
    ‖dilate t φ y‖ ≤ |(t ^ n)⁻¹| * SchwartzMap.seminorm ℝ 0 0 φ := by
  rw [dilate, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (abs_nonneg _)

lemma hs_cont_kernel {n : ℕ} (φ : SchwartzMap (D n) ℂ) (t : ℝ) :
    Continuous (dilate t φ) :=
by
  unfold dilate
  fun_prop

lemma hs_int {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f)
    (t : ℝ) (x : D n) : Integrable (fun y => f y * dilate t φ (x - y)) := by
  have hc : Continuous (fun y => dilate t φ (x - y)) :=
    (hs_cont_kernel φ t).comp (continuous_const.sub continuous_id)
  simpa only [mul_comm] using hf.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun y => hs_bound φ t (x - y)))

lemma hs_cont {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f)
    (t : ℝ) : Continuous (hs_conv φ f t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => (|(t ^ n)⁻¹| * SchwartzMap.seminorm ℝ 0 0 φ) * ‖f y‖)
  · exact Eventually.of_forall (fun z => (hs_int φ hf t z).aestronglyMeasurable)
  · exact Eventually.of_forall (fun z => Eventually.of_forall (fun y => by
      rw [norm_mul, mul_comm ‖f y‖]
      exact mul_le_mul_of_nonneg_right (hs_bound φ t (z - y)) (norm_nonneg _)))
  · exact hf.norm.const_mul _
  · exact Eventually.of_forall (fun y =>
      (continuous_const.mul ((hs_cont_kernel φ t).comp (continuous_id.sub continuous_const))).continuousAt)

noncomputable def hs_avg {n : ℕ} (f : D n → ℂ) (x : D n) (r : ℝ) : ℝ :=
  (r ^ n)⁻¹ * ∫ y in closedBall x r, ‖f y - f x‖

lemma hs_avg_spec {n : ℕ} [Nontrivial (D n)] {f : D n → ℂ} (hf : Integrable f)
    {x : D n} (hx : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖f y - f x‖)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (hs_avg f x) (𝓝[>] 0) (𝓝 0) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ r > 0, hs_avg f x r ≤ B := by
  let V := volume.real (ball (0 : D n) 1)
  have heq : ∀ r > 0, hs_avg f x r = V * (⨍ y in closedBall x r, ‖f y - f x‖) := by
    intro r hr
    rw [hs_avg, average_eq]
    have hv : (volume.restrict (closedBall x r)).real univ = r ^ n * V := by
      simp only [Measure.real, Measure.restrict_apply_univ]
      exact hs_ball x hr.le
    rw [hv, smul_eq_mul, mul_inv_rev]
    by_cases hV : V = 0
    · have hpos : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
        measure_ball_lt_top.ne
      linarith
    field_simp
  have ht : Tendsto (hs_avg f x) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => V * (⨍ y in closedBall x r, ‖f y - f x‖))
        (𝓝[>] 0) (𝓝 0) by simpa using tendsto_const_nhds.mul hx).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr using (heq r hr).symm
  refine ⟨ht, ?_⟩
  have hn : {r | hs_avg f x r < 1} ∈ 𝓝[>] (0 : ℝ) :=
    ht (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hn
  obtain ⟨s, hs, hsub⟩ := hn
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨max 1 ((δ ^ n)⁻¹ * (∫ y, ‖f y‖) + V * ‖f x‖), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro r hr
  by_cases h : r < δ
  · apply (hsub ⟨hball (by simpa [Real.dist_eq, abs_of_pos hr] using h), hr⟩).le.trans
    exact le_max_left _ _
  · have hi : Integrable (fun y => ‖f y‖ + ‖f x‖) (volume.restrict (closedBall x r)) :=
      hf.norm.integrableOn.add (integrableOn_const measure_closedBall_lt_top.ne)
    have hj : Integrable (fun y => ‖f y - f x‖) (volume.restrict (closedBall x r)) :=
      (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
    have hib := integral_mono hj hi (fun y => norm_sub_le _ _)
    rw [integral_add hf.norm.integrableOn (integrableOn_const measure_closedBall_lt_top.ne),
      integral_const] at hib
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at hib
    change _ ≤ _ + volume.real (closedBall x r) * ‖f x‖ at hib
    rw [hs_ball x hr.le] at hib
    have hmono := integral_mono_measure (Measure.restrict_le_self (s := closedBall x r))
      (Eventually.of_forall (fun y => norm_nonneg (f y))) hf.norm
    apply le_trans _ (le_max_right _ _)
    dsimp [hs_avg]
    calc
      _ ≤ (r ^ n)⁻¹ * ((∫ y, ‖f y‖) + (r ^ n * V) * ‖f x‖) :=
        mul_le_mul_of_nonneg_left (hib.trans (add_le_add_left hmono _)) (by positivity)
      _ = (r ^ n)⁻¹ * (∫ y, ‖f y‖) + V * ‖f x‖ := by field_simp
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hδ _) (pow_le_pow_left₀ hδ.le (le_of_not_gt h) _))
        (integral_nonneg (fun _ => norm_nonneg _))) _

lemma hs_dyadic (u : ℝ) : ∃ k : ℕ, u ≤ 2 ^ k ∧ (k = 0 ∨ (2 : ℝ)^k ≤ 2 * u) := by
  have he : ∃ k : ℕ, u ≤ (2 : ℝ)^k :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop u).exists
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  generalize hk : Nat.find he = k
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    have hh := Nat.find_min he (show k < Nat.find he by omega)
    rw [pow_succ]
    linarith [lt_of_not_ge hh]

lemma hs_approx {n : ℕ} [Nontrivial (D n)] (φ : SchwartzMap (D n) ℂ)
    (hφ : ∫ y, φ y = 1) {f : D n → ℂ} (hf : Integrable f) :
    ∀ᵐ x ∂volume, Tendsto (fun t => hs_conv φ f t x) (𝓝[>] 0) (𝓝 (f x)) := by
  classical
  filter_upwards [hs_diff f hf] with x hx
  obtain ⟨htend, B, hB, hbound⟩ := hs_avg_spec hf hx
  let C := SchwartzMap.seminorm ℝ 0 0 φ + 2 ^ (n + 1) * SchwartzMap.seminorm ℝ (n + 1) 0 φ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let a (t : ℝ) (k : ℕ) := C * (1 / 2 : ℝ) ^ k * hs_avg f x (2 ^ k * t)
  have ha (t : ℝ) (ht : 0 < t) (k : ℕ) : 0 ≤ a t k := by
    dsimp [a, hs_avg]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg (fun _ => norm_nonneg _)))
  have hb (t : ℝ) (ht : 0 < t) (k : ℕ) : a t k ≤ (C * B) * (1 / 2 : ℝ)^k := by
    dsimp [a]
    rw [mul_right_comm C B]
    exact mul_le_mul_of_nonneg_left (hbound _ (by positivity)) (by positivity)
  have hsum : Summable (fun k : ℕ => (C * B) * (1 / 2 : ℝ)^k) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  have hlim : Tendsto (fun t => ∑' k, a t k) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) hsum
      (fun k => by
        have hsc : Tendsto (fun t : ℝ => 2 ^ k * t) (𝓝[>] 0) (𝓝[>] 0) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, ?_⟩
          · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
              Tendsto (fun t : ℝ => 2 ^ k * t) (𝓝[>] 0) (𝓝 (2 ^ k * 0)))
          · filter_upwards [self_mem_nhdsWithin] with t ht
            change 0 < (2 : ℝ)^k * t
            exact mul_pos (by positivity) ht
        simpa [a] using tendsto_const_nhds.mul (htend.comp hsc))
      (by filter_upwards [self_mem_nhdsWithin] with t ht
          exact fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (ha t ht k)]; exact hb t ht k))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  let w (k : ℕ) := C * (1 / 2 : ℝ)^k * (((2 : ℝ)^k * t)^n)⁻¹
  let u (k : ℕ) (y : D n) := (closedBall x ((2 : ℝ)^k * t)).indicator
    (fun y => w k * ‖f y - f x‖) y
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hu (k : ℕ) : Integrable (u k) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact (hf.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm.const_mul _
  have hui (k : ℕ) : ∫ y, u k y = a t k := by
    rw [integral_indicator measurableSet_closedBall, integral_const_mul]
    simp [a, w, hs_avg, mul_assoc]
  have hun (k : ℕ) (y : D n) : 0 ≤ u k y :=
    indicator_nonneg (fun _ _ => mul_nonneg (hw _) (norm_nonneg _)) _
  have hdom (y : D n) : ∃ k, ‖dilate t φ (x - y)‖ * ‖f y - f x‖ ≤ u k y := by
    obtain ⟨k, hk, hk'⟩ := hs_dyadic (‖t⁻¹ • (x - y)‖)
    have hty : ‖t⁻¹ • (x - y)‖ = t⁻¹ * dist y x := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), dist_eq_norm, norm_sub_rev]
    have hy : y ∈ closedBall x ((2 : ℝ)^k * t) := by
      rw [hty, inv_mul_le_iff₀ ht] at hk
      simpa [mul_comm] using hk
    refine ⟨k, ?_⟩
    rw [show u k y = w k * ‖f y - f x‖ from indicator_of_mem hy _]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hw' : w k = (t ^ n)⁻¹ * (C * ((2 : ℝ)^k)⁻¹ ^ (n + 1)) := by
      dsimp [w]
      rw [mul_pow, mul_inv_rev, div_eq_mul_inv, one_mul, ← inv_pow, pow_succ, inv_pow]
      ring
    rw [hw', dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases hk' with rfl | hk'
    · simpa using (φ.norm_le_seminorm ℝ (t⁻¹ • (x - y))).trans
        (le_add_of_nonneg_right (show 0 ≤ (2 : ℝ)^(n+1) * SchwartzMap.seminorm ℝ (n+1) 0 φ by positivity))
    · have hp := φ.le_seminorm ℝ (n + 1) 0 (t⁻¹ • (x - y))
      simp only [norm_iteratedFDeriv_zero] at hp
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)^k) hk' (n + 1)
      rw [mul_pow] at hh
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        ‖φ (t⁻¹ • (x-y))‖ * ((2 : ℝ)^k)^(n+1) ≤
            2^(n+1) * (‖t⁻¹ • (x-y)‖^(n+1) * ‖φ (t⁻¹ • (x-y))‖) := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_right hh (norm_nonneg (φ (t⁻¹ • (x-y))))
        _ ≤ C := (mul_le_mul_of_nonneg_left hp (by positivity)).trans
          (le_add_of_nonneg_left (apply_nonneg _ _))
  have hs : Summable (a t) :=
    Summable.of_nonneg_of_le (ha t ht) (hb t ht) hsum
  have hI : ∫⁻ y, ENNReal.ofReal (‖dilate t φ (x - y)‖ * ‖f y - f x‖) ≤
      ENNReal.ofReal (∑' k, a t k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (ha t ht) hs]
    simp_rw [← hui, ofReal_integral_eq_lintegral_ofReal (hu _) (Eventually.of_forall (hun _))]
    rw [← lintegral_tsum (fun k => (hu k).aemeasurable.ennreal_ofReal)]
    apply lintegral_mono
    intro y
    obtain ⟨k, hk⟩ := hdom y
    exact (ENNReal.ofReal_le_ofReal hk).trans (ENNReal.le_tsum k)
  have hki : Integrable (fun y => dilate t φ (x - y)) := by
    have hh : Integrable (fun y : D n => φ (t⁻¹ • y)) :=
      φ.integrable.comp_smul (inv_ne_zero ht.ne')
    exact (hh.smul ((t ^ n)⁻¹ : ℝ)).comp_sub_left x
  have he : hs_conv φ f t x - f x = ∫ y, (f y - f x) * dilate t φ (x - y) := by
    simp_rw [sub_mul]
    rw [integral_sub (hs_int φ hf t x) _ , integral_const_mul, hs_balance φ ht hφ x, mul_one, hs_conv]
    exact hki.const_mul _
  rw [dist_eq_norm, he]
  apply le_trans (norm_integral_le_integral_norm _)
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (ha t ht))).mp
  have hi := (hs_int φ hf t x).sub (hki.const_mul (f x))
  rw [ofReal_integral_eq_lintegral_ofReal (by simpa only [sub_mul, Pi.sub_apply] using hi.norm)
    (Eventually.of_forall (fun _ => norm_nonneg _))]
  simpa only [norm_mul, mul_comm] using hI

lemma hs_max_lsc {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f) :
    LowerSemicontinuous (radialMaximal φ f) := by
  have he : radialMaximal φ f = fun x => ⨆ t : {t : ℝ // 0 < t}, ‖hs_conv φ f t.1 x‖ₑ := by
    funext x
    simp only [radialMaximal, hs_conv_eq]
  rw [he]
  exact lowerSemicontinuous_iSup (fun t => (hs_cont φ hf t.1).enorm.lowerSemicontinuous)

lemma hs_large_bound {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f)
    {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ a, ∀ z w, ‖hs_conv φ f t z - hs_conv φ f t w‖ ≤ B * ‖z - w‖ := by
  let ψ := SchwartzMap.fderivCLM ℝ (D n) ℂ φ
  let L : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 0 ψ, apply_nonneg _ _⟩
  have hL : LipschitzWith L φ := by
    apply lipschitzWith_of_nnnorm_fderiv_le φ.differentiable
    intro x
    change ‖fderiv ℝ (⇑φ) x‖ ≤ (L : ℝ)
    rw [← SchwartzMap.fderivCLM_apply ℝ φ]
    exact ψ.norm_le_seminorm ℝ x
  let K := (a ^ n)⁻¹ * (L : ℝ) * a⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K * (∫ y, ‖f y‖), mul_nonneg hK (integral_nonneg (fun _ => norm_nonneg _)), ?_⟩
  intro t ht z w
  have ht' := ha.trans_le ht
  change ‖(∫ y, f y * dilate t φ (z - y)) - (∫ y, f y * dilate t φ (w - y))‖ ≤ _
  rw [← integral_sub (hs_int φ hf t z) (hs_int φ hf t w)]
  have he : (∫ y : D n, (K * ‖z - w‖) * ‖f y‖) = K * (∫ y, ‖f y‖) * ‖z - w‖ := by
    rw [integral_const_mul]
    ring
  rw [← he]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
  filter_upwards [] with y
  rw [← mul_sub, norm_mul]
  have hk : ‖dilate t φ (z - y) - dilate t φ (w - y)‖ ≤ K * ‖z - w‖ := by
    simp only [dilate, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos ht' _))]
    have hh := hL.norm_sub_le (t⁻¹ • (z - y)) (t⁻¹ • (w - y))
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht'),
      sub_sub_sub_cancel_right] at hh
    apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    dsimp [K]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul
        (mul_le_mul_of_nonneg_right
          (inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ ha.le ht n)) (by positivity))
        (inv_anti₀ ha ht) (by positivity) (by positivity)) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans (by rw [mul_comm])

lemma hs_squeeze {α : Type*} {l : Filter α} {f g : α → ℝ≥0∞}
    (h : ∀ x, f x ≤ g x) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hg ⊢
  exact fun ε hε => (hg ε hε).mono (fun x hx => (h x).trans hx)

lemma hs_moving {n : ℕ} (g : D n → ℝ≥0∞) (hg : LowerSemicontinuous g)
    (hi : (∫⁻ y, g y) ≠ ∞) (x₀ : D n)
    (F : D n → D n → ℝ≥0∞) (hF : ∀ x, Measurable (F x))
    (hdom : ∀ x y, F x y ≤ g (y - x) + g (y - x₀))
    (hlim : ∀ y, Tendsto (fun x => F x y) (𝓝 x₀) (𝓝 0)) :
    Tendsto (fun x => ∫⁻ y, F x y) (𝓝 x₀) (𝓝 0) := by
  let G (x y : D n) := g (y - x)
  have hG (x : D n) : Measurable (G x) :=
    hg.measurable.comp (continuous_id.sub continuous_const).measurable
  have hGi (x : D n) : (∫⁻ y, G x y) = ∫⁻ y, g y := lintegral_sub_right_eq_self g x
  let J (x y : D n) := min (G x y) (G x₀ y)
  have hJ (x : D n) : Measurable (J x) := (hG x).min (hG x₀)
  have hj : Tendsto (fun x => ∫⁻ y, J x y) (𝓝 x₀) (𝓝 (∫⁻ y, g y)) := by
    rw [← hGi x₀]
    apply tendsto_lintegral_filter_of_dominated_convergence (G x₀)
    · exact Eventually.of_forall hJ
    · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => min_le_right _ _))
    · rwa [hGi]
    · apply Eventually.of_forall
      intro y
      apply tendsto_order.mpr
      refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall (fun _ => (min_le_right _ _).trans_lt hb)⟩
      have hh : ∀ᶠ x in 𝓝 x₀, b < G x y :=
        (continuous_const.sub continuous_id : Continuous (fun x : D n => y - x)).continuousAt
          ((hg.isOpen_preimage b).mem_nhds hb)
      exact hh.mono (fun _ hx => lt_min hx hb)
  have he : Tendsto (fun x => ∫⁻ y, G x y - J x y) (𝓝 x₀) (𝓝 0) := by
    have hh (x : D n) : (∫⁻ y, G x y - J x y) = (∫⁻ y, g y) - ∫⁻ y, J x y := by
      rw [lintegral_sub (hJ x) _ (Eventually.of_forall (fun _ => min_le_left _ _)), hGi]
      exact ne_top_of_le_ne_top (by rwa [hGi x₀])
        (lintegral_mono (fun _ => min_le_right _ _))
    simp_rw [hh]
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hj (Or.inl hi)
  have hm : Tendsto (fun x => ∫⁻ y, min (F x y) (G x₀ y + G x₀ y)) (𝓝 x₀) (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure (D n)))]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun y => G x₀ y + G x₀ y)
    · exact Eventually.of_forall (fun x => (hF x).min ((hG x₀).add (hG x₀)))
    · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => min_le_right _ _))
    · rw [lintegral_add_left (hG x₀), hGi]
      exact ENNReal.add_ne_top.mpr ⟨hi, hi⟩
    · exact Eventually.of_forall (fun y =>
        hs_squeeze (fun _ => min_le_left _ _) (hlim y))
  apply hs_squeeze _ (show Tendsto
    (fun x => (∫⁻ y, min (F x y) (G x₀ y + G x₀ y)) + ∫⁻ y, G x y - J x y)
      (𝓝 x₀) (𝓝 0) by simpa using hm.add he)
  intro x
  have hh : Measurable (fun y => min (F x y) (G x₀ y + G x₀ y)) :=
    (hF x).min ((hG x₀).add (hG x₀))
  rw [← lintegral_add_left hh (fun y => G x y - J x y)]
  apply lintegral_mono
  intro y
  change F x y ≤ min (F x y) (G x₀ y + G x₀ y) + (G x y - J x y)
  by_cases hh : F x y ≤ G x₀ y + G x₀ y
  · rw [min_eq_left hh]
    exact le_self_add
  · rw [min_eq_right (le_of_not_ge hh)]
    have hh' : J x y + (G x y - J x y) = G x y :=
      add_tsub_cancel_of_le (min_le_left _ _)
    calc
      F x y ≤ G x y + G x₀ y := hdom x y
      _ = (J x y + G x₀ y) + (G x y - J x y) := by rw [add_right_comm, hh']
      _ ≤ _ := add_le_add_left (add_le_add_left (min_le_right _ _) _) _

lemma hs_subadd (a b c : ℂ) : ‖a - c‖ₑ ≤ ‖a - b‖ₑ + ‖b - c‖ₑ := by
  simpa only [sub_add_sub_cancel] using enorm_add_le (a - b) (b - c)

lemma hs_max_bound {n : ℕ} (φ : SchwartzMap (D n) ℂ) (f : D n → ℂ)
    {t : ℝ} (ht : 0 < t) (y : D n) : ‖hs_conv φ f t y‖ₑ ≤ radialMaximal φ f y := by
  rw [hs_conv_eq, radialMaximal]
  exact le_iSup (fun s : {s : ℝ // 0 < s} => ‖∫ z, f (y-z) * dilate s.1 φ z‖ₑ) ⟨t, ht⟩

lemma hs_trans_eq {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f)
    (t : ℝ) (x x₀ y : D n) :
    (∫ z, (OMA.S_mo_277088.translate x f (y - z) - OMA.S_mo_277088.translate x₀ f (y - z)) * dilate t φ z) =
      hs_conv φ f t (y - x) - hs_conv φ f t (y - x₀) := by
  have hh (w : D n) : Integrable (fun z => OMA.S_mo_277088.translate w f (y - z) * dilate t φ z) := by
    convert (hs_int φ hf t (y - w)).comp_sub_left (y - w) using 1
    funext z
    simp only [OMA.S_mo_277088.translate, sub_sub_cancel]
    congr 2
    abel
  simp_rw [sub_mul]
  rw [integral_sub (hh x) (hh x₀), hs_conv_eq, hs_conv_eq]
  simp only [OMA.S_mo_277088.translate]
  congr 2 <;> (funext z; congr 2 <;> abel)


noncomputable def hs_E {n : ℕ} (φ : SchwartzMap (D n) ℂ) (f : D n → ℂ)
    (a : ℝ) (y : D n) : ℝ≥0∞ :=
    ⨆ t : {t : ℝ // 0 < t ∧ t ≤ a}, ‖hs_conv φ f t.1 y - hs_conv φ f a y‖ₑ

lemma hs_Em {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f) (a : ℝ) : Measurable (hs_E φ f a) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro t
  exact ((hs_cont φ hf t.1).sub (hs_cont φ hf a)).enorm.lowerSemicontinuous

set_option maxHeartbeats 400000 in
lemma hs_small {n : ℕ} [Nontrivial (D n)] (φ : SchwartzMap (D n) ℂ)
    (hφ : ∫ y, φ y = 1) {f : D n → ℂ} (hf : Integrable f)
    (hfin : hardyNorm φ f < ⊤) :
    Tendsto (fun a => ∫⁻ y, hs_E φ f a y) (𝓝[>] 0) (𝓝 0) := by
  let g := radialMaximal φ f
  have hg := hs_max_lsc φ hf
  rw [← lintegral_zero (μ := (volume : Measure (D n)))]
  apply tendsto_lintegral_filter_of_dominated_convergence (fun y => g y + g y)
  · exact Eventually.of_forall (hs_Em φ hf)
  · filter_upwards [self_mem_nhdsWithin] with a ha
    apply Eventually.of_forall
    intro y
    apply iSup_le
    intro t
    exact enorm_sub_le.trans (add_le_add (hs_max_bound φ f t.2.1 y)
      (hs_max_bound φ f ha y))
  · rw [lintegral_add_left hg.measurable]
    exact ENNReal.add_ne_top.mpr ⟨hfin.ne, hfin.ne⟩
  · filter_upwards [hs_approx φ hφ hf] with y hy
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let δ := (min ε 1).toReal / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      exact div_pos (ENNReal.toReal_pos (ne_of_gt (lt_min hε zero_lt_one))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))) (by norm_num)
    have hh := hy (Metric.ball_mem_nhds (f y) hδ)
    change {t | hs_conv φ f t y ∈ ball (f y) δ} ∈ 𝓝[>] (0 : ℝ) at hh
    obtain ⟨s, hs, hh⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    have hclose (t : ℝ) (ht : 0 < t) (htr : t < r) :
        ‖hs_conv φ f t y - f y‖ₑ ≤ ENNReal.ofReal δ := by
      have hmem := hh ⟨hrs (by simpa [Real.dist_eq, abs_of_pos ht] using htr), ht⟩
      rw [mem_setOf_eq, mem_ball, dist_eq_norm] at hmem
      simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hmem.le
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)]
      with a ha har
    apply iSup_le
    intro t
    have hca : ‖f y - hs_conv φ f a y‖ₑ ≤ ENNReal.ofReal δ := by
      rw [enorm_sub_rev]
      exact hclose a ha har
    have hb := (hs_subadd (hs_conv φ f t.1 y) (f y) (hs_conv φ f a y)).trans
      (add_le_add (hclose t.1 t.2.1 (t.2.2.trans_lt har)) hca)
    apply hb.trans
    rw [← ENNReal.ofReal_add hδ.le hδ.le, show δ + δ = (min ε 1).toReal by dsimp [δ]; ring,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
    exact min_le_left _ _

noncomputable def hs_F {n : ℕ} (φ : SchwartzMap (D n) ℂ) (f : D n → ℂ)
    (x₀ : D n) (a : ℝ) (x y : D n) : ℝ≥0∞ :=
    ⨆ t : {t : ℝ // a ≤ t}, ‖hs_conv φ f t.1 (y - x) - hs_conv φ f t.1 (y - x₀)‖ₑ

set_option maxHeartbeats 400000 in
lemma hs_big {n : ℕ} (φ : SchwartzMap (D n) ℂ) {f : D n → ℂ} (hf : Integrable f) (hfin : hardyNorm φ f < ⊤) (x₀ : D n)
    (a : ℝ) (ha : 0 < a) : Tendsto (fun x => ∫⁻ y, hs_F φ f x₀ a x y) (𝓝 x₀) (𝓝 0) := by
  let g := radialMaximal φ f
  have hg := hs_max_lsc φ hf
  apply hs_moving g hg hfin.ne x₀
  · intro x
    apply LowerSemicontinuous.measurable
    apply lowerSemicontinuous_iSup
    intro t
    have hc (z : D n) : Continuous (fun y => hs_conv φ f t.1 (y - z)) :=
      (hs_cont φ hf t.1).comp (continuous_id.sub continuous_const)
    exact ((hc x).sub (hc x₀)).enorm.lowerSemicontinuous
  · intro x y
    apply iSup_le
    intro t
    exact enorm_sub_le.trans (add_le_add
      (hs_max_bound φ f (ha.trans_le t.2) _) (hs_max_bound φ f (ha.trans_le t.2) _))
  · intro y
    obtain ⟨B, _, hB⟩ := hs_large_bound φ hf ha
    have hc : Tendsto (fun x : D n => ENNReal.ofReal (B * ‖x₀ - x‖)) (𝓝 x₀) (𝓝 0) := by
      have hcc : Continuous (fun x : D n => ENNReal.ofReal (B * ‖x₀ - x‖)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have hh := hcc.continuousAt (x := x₀)
      change Tendsto _ _ (𝓝 (ENNReal.ofReal (B * ‖x₀ - x₀‖))) at hh
      simpa only [sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero] using hh
    apply hs_squeeze _ hc
    intro x
    apply iSup_le
    intro t
    have hb := hB t.1 t.2 (y - x) (y - x₀)
    have he : y - x - (y - x₀) = x₀ - x := by abel
    rw [he] at hb
    simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hb
set_option maxHeartbeats 400000 in
lemma hs_main {n : ℕ} [Nontrivial (D n)] (φ : SchwartzMap (D n) ℂ)
    (hφ : ∫ y, φ y = 1) {f : D n → ℂ} (hf : Integrable f)
    (hfin : hardyNorm φ f < ⊤) (x₀ : D n) :
    Tendsto (fun x => hardyNorm φ (fun y => OMA.S_mo_277088.translate x f y - OMA.S_mo_277088.translate x₀ f y))
      (𝓝 x₀) (𝓝 0) := by
  let g := radialMaximal φ f
  have hg := hs_max_lsc φ hf
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let η := min ε 1 / 4
  have hη : 0 < η := ENNReal.div_pos (ne_of_gt (lt_min hε zero_lt_one)) (by simp)
  have he := (ENNReal.tendsto_nhds_zero.mp (hs_small φ hφ hf hfin) η hη).and self_mem_nhdsWithin
  obtain ⟨a, haE, ha⟩ := he.exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hs_big φ hf hfin x₀ a ha) η hη] with x hx
  have hb (y : D n) : radialMaximal φ (fun z => OMA.S_mo_277088.translate x f z - OMA.S_mo_277088.translate x₀ f z) y ≤
      (hs_E φ f a (y - x) + hs_E φ f a (y - x₀)) + hs_F φ f x₀ a x y := by
    apply iSup_le
    intro t
    rw [hs_trans_eq φ hf]
    by_cases ht : a ≤ t.1
    · exact (le_iSup (fun s : {s : ℝ // a ≤ s} =>
        ‖hs_conv φ f s.1 (y - x) - hs_conv φ f s.1 (y - x₀)‖ₑ) ⟨t.1, ht⟩).trans le_add_self
    · have h1 (z : D n) : ‖hs_conv φ f t.1 z - hs_conv φ f a z‖ₑ ≤ hs_E φ f a z :=
        le_iSup (fun s : {s : ℝ // 0 < s ∧ s ≤ a} =>
          ‖hs_conv φ f s.1 z - hs_conv φ f a z‖ₑ) ⟨t.1, t.2, le_of_not_ge ht⟩
      have h2 : ‖hs_conv φ f a (y - x) - hs_conv φ f a (y - x₀)‖ₑ ≤ hs_F φ f x₀ a x y :=
        le_iSup (fun s : {s : ℝ // a ≤ s} =>
          ‖hs_conv φ f s.1 (y - x) - hs_conv φ f s.1 (y - x₀)‖ₑ) ⟨a, le_rfl⟩
      have h3 : ‖hs_conv φ f a (y - x₀) - hs_conv φ f t.1 (y - x₀)‖ₑ ≤ hs_E φ f a (y - x₀) := by
        rw [enorm_sub_rev]
        exact h1 _
      refine ((hs_subadd _ (hs_conv φ f a (y - x)) _).trans
        (add_le_add (h1 _) ((hs_subadd _ (hs_conv φ f a (y - x₀)) _).trans
          (add_le_add h2 h3)))).trans ?_
      apply le_of_eq
      ac_rfl
  apply (lintegral_mono hb).trans
  have hm (w : D n) : Measurable (fun y => hs_E φ f a (y - w)) :=
    (hs_Em φ hf a).comp (continuous_id.sub continuous_const).measurable
  have hm' : Measurable (fun y => hs_E φ f a (y - x) + hs_E φ f a (y - x₀)) :=
    (hm x).add (hm x₀)
  rw [lintegral_add_left hm' (hs_F φ f x₀ a x), lintegral_add_left (hm x),
    lintegral_sub_right_eq_self (hs_E φ f a) x, lintegral_sub_right_eq_self (hs_E φ f a) x₀]
  apply (add_le_add (add_le_add haE haE) hx).trans
  calc
    η + η + η ≤ 4 * η := by
      calc
        _ ≤ η + η + η + η := le_self_add
        _ = _ := by
          rw [show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul, two_mul]
          ac_rfl
    _ = min ε 1 := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by simp)]
    _ ≤ ε := min_le_left _ _

theorem OMA.solution : type_of% @OMA.S_mo_277088.main := by
  intro n φ hφ f hf hfin x₀
  rcases subsingleton_or_nontrivial (D n) with h | h
  · have hh (x : D n) : hardyNorm φ (fun y => OMA.S_mo_277088.translate x f y - OMA.S_mo_277088.translate x₀ f y) = 0 := by
      rw [Subsingleton.elim x x₀]
      simp [hardyNorm, radialMaximal]
    simp_rw [hh]
    exact tendsto_const_nhds
  · exact hs_main φ hφ hf hfin x₀
