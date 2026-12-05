import OMAStatements.S_mo_397058

open OMA.S_mo_397058
open MeasureTheory Set Filter Topology Metric InnerProductSpace

namespace Elliptic397058

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def h (t : ℝ) : ℝ := Real.smoothTransition (1 - t)

noncomputable def j (t : ℝ) : ℝ := - ∫ r in (1 : ℝ)..t, h r

lemma h_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma h_nonneg (t : ℝ) : 0 ≤ h t := Real.smoothTransition.nonneg _

lemma h_le (t : ℝ) : h t ≤ 1 := Real.smoothTransition.le_one _

lemma h_zero {t : ℝ} (ht : 1 ≤ t) : h t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

lemma j_deriv (t : ℝ) : HasDerivAt j (-h t) t := by
  have hc := h_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg

lemma j_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) j := by
  apply contDiff_infty.mpr
  intro k
  cases k with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (j_deriv t).continuousAt)
  | succ k =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (j_deriv t).differentiableAt, by simp, ?_⟩
    have he : deriv j = fun t => -h t := funext fun t => (j_deriv t).deriv
    rw [he]
    exact (h_smooth.of_le (by exact_mod_cast le_top)).neg

lemma j_zero {t : ℝ} (ht : 1 ≤ t) : j t = 0 := by
  unfold j
  rw [intervalIntegral.integral_of_le ht]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
    (fun r hr => h_zero hr.1.le)]
  simp

lemma j_nonneg (t : ℝ) : 0 ≤ j t := by
  by_cases ht : 1 ≤ t
  · rw [j_zero ht]
  rw [j, ← intervalIntegral.integral_symm]
  exact intervalIntegral.integral_nonneg (le_of_not_ge ht) fun r _ => h_nonneg r

noncomputable def P {n : ℕ} (s : ℝ) (z : E n) : ℝ :=
  (s ^ n)⁻¹ * h (‖z‖ ^ 2 / s ^ 2)

noncomputable def Q {n : ℕ} (s : ℝ) (z : E n) : ℝ :=
  (s ^ n)⁻¹ * j (‖z‖ ^ 2 / s ^ 2)

lemma P_posScale {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) : 0 ≤ P s z :=
  mul_nonneg (by positivity) (h_nonneg _)

lemma Q_posScale {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) : 0 ≤ Q s z :=
  mul_nonneg (by positivity) (j_nonneg _)

lemma P_zero {n : ℕ} {s : ℝ} (hs : 0 < s) {z : E n} (hz : s ≤ ‖z‖) : P s z = 0 := by
  unfold P
  rw [h_zero, mul_zero]
  exact (le_div_iff₀ (by positivity)).2 (by nlinarith)

lemma Q_zero {n : ℕ} {s : ℝ} (hs : 0 < s) {z : E n} (hz : s ≤ ‖z‖) : Q s z = 0 := by
  unfold Q
  rw [j_zero, mul_zero]
  exact (le_div_iff₀ (by positivity)).2 (by nlinarith)

lemma compact_of_radial {n : ℕ} {f : E n → ℝ} (x : E n) (s : ℝ)
    (hz : ∀ z, s ≤ ‖z - x‖ → f z = 0) : HasCompactSupport f := by
  apply (isCompact_closedBall x s).of_isClosed_subset (isClosed_tsupport f)
  apply closure_minimal _ isClosed_closedBall
  intro z hz'
  by_contra hn
  exact hz' (hz z (by simpa [mem_closedBall, dist_eq_norm] using (le_of_not_ge hn)))
  
lemma Q_smooth {n : ℕ} (s : ℝ) (x : E n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => Q s (z - x)) := by
  unfold Q
  exact contDiff_const.mul (j_smooth.comp
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _))

lemma P_cont {n : ℕ} (s : ℝ) (x : E n) : Continuous (fun z => P s (z - x)) := by
  unfold P
  exact continuous_const.mul (h_smooth.continuous.comp
    (((continuous_id.sub continuous_const).norm.pow 2).div_const _))

noncomputable def testQ {n : ℕ} (s : ℝ) (hs : 0 < s) (x : E n) :
    TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤ :=
  ⟨fun z => Q s (z - x), Q_smooth s x,
    compact_of_radial x s (fun _ hz => Q_zero hs hz), by simp⟩

end Elliptic397058

namespace Elliptic397058

lemma radial_lap {n : ℕ} (a : ℝ → ℝ) (ha : ContDiff ℝ 2 a)
    (x y : E n) :
    Laplacian.laplacian (fun z : E n => a (‖z - x‖ ^ 2)) y =
      2 * n * deriv a (‖y - x‖ ^ 2) +
      4 * (‖y - x‖ ^ 2) * deriv (deriv a) (‖y - x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let r : E n → ℝ := fun z => ‖z - x‖ ^ 2
  have hr (z : E n) : HasFDerivAt r (2 • innerSL ℝ (z - x)) z := by
    simpa [r] using ((hasFDerivAt_id z).sub_const x).norm_sq
  have hd : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv a) :=
    (ContDiff.deriv' (n := 1) (by norm_num at ha ⊢; exact ha)).differentiable one_ne_zero
  have hf (z v : E n) :
      fderiv ℝ (fun w : E n => a (r w)) z v =
        deriv a (r z) * (2 * inner ℝ (z - x) v) := by
    change fderiv ℝ (a ∘ r) z v = _
    rw [((hd (r z)).hasDerivAt.comp_hasFDerivAt z (hr z)).fderiv]
    simp [inner_sub_left]
  have hsecond (v : E n) :
      fderiv ℝ (fderiv ℝ (fun z : E n => a (r z))) y v v =
        deriv (deriv a) (r y) * (2 * inner ℝ (y - x) v) ^ 2 +
          deriv a (r y) * (2 * inner ℝ v v) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ v
    have hc : ContDiff ℝ 2 (fun z : E n => a (r z)) :=
      ha.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    have hg : DifferentiableAt ℝ (fderiv ℝ (fun z : E n => a (r z))) y :=
      ((hc.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero) y
    have he := (ev.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
    have he' : (fun z => ev (fderiv ℝ (fun w : E n => a (r w)) z)) =
        fun z => deriv a (r z) * (2 * inner ℝ (z - x) v) := funext fun z => hf z v
    change fderiv ℝ (fun z => ev (fderiv ℝ (fun w : E n => a (r w)) z)) y = _ at he
    rw [he'] at he
    have hi := (((hasFDerivAt_id y).sub_const x).inner ℝ (hasFDerivAt_const v y)).const_mul 2
    have hj := ((hd' (r y)).hasDerivAt.comp_hasFDerivAt y (hr y)).mul hi
    have hk := congrArg (fun L : E n →L[ℝ] ℝ => L v) (he.symm.trans hj.fderiv)
    simpa [ev, ContinuousLinearMap.comp_apply, pow_two, mul_assoc, mul_comm, mul_left_comm,
      inner_sub_left, inner_sub_right, real_inner_comm, add_comm] using hk
  change Laplacian.laplacian (fun z => a (r z)) y = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only
  conv_lhs =>
    arg 2
    ext i
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    change fderiv ℝ (fderiv ℝ (fun z : E n => a (r z))) y (b i) (b i)
    rw [hsecond, real_inner_self_eq_norm_sq, b.norm_eq_one]
  rw [Finset.sum_add_distrib]
  have hs : (∑ i, deriv (deriv a) (r y) * (2 * inner ℝ (y - x) (b i)) ^ 2) =
      (4 * deriv (deriv a) (r y)) * ‖y - x‖ ^ 2 := by
    rw [← b.sum_sq_inner_right (y - x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (y - x)]
    ring
  rw [hs]
  simp
  change _ = 2 * ↑n * deriv a (r y) + 4 * ‖y - x‖ ^ 2 * deriv (deriv a) (r y)
  ring

noncomputable def D {n : ℕ} (s : ℝ) (z : E n) : ℝ :=
  s / 2 * (2 * n * (-(s ^ n)⁻¹ * h (‖z‖ ^ 2 / s ^ 2) / s ^ 2) +
      4 * (‖z‖ ^ 2) * (-(s ^ n)⁻¹ * deriv h (‖z‖ ^ 2 / s ^ 2) / s ^ 2 / s ^ 2))

lemma D_lap {n : ℕ} (s : ℝ) (x y : E n) :
    D s (y - x) = s / 2 * Laplacian.laplacian (fun z : E n => Q s (z - x)) y := by
  let a : ℝ → ℝ := fun r => (s ^ n)⁻¹ * j (r / s ^ 2)
  have ha : ContDiff ℝ 2 a :=
    contDiff_const.mul ((j_smooth.of_le (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).comp
      (contDiff_id.div_const _))
  have hd (t : ℝ) : HasDerivAt a (-(s ^ n)⁻¹ * h (t / s ^ 2) / s ^ 2) t := by
    have hh := (((j_deriv (t / s ^ 2)).comp t ((hasDerivAt_id t).div_const (s ^ 2))).const_mul
      ((s ^ n)⁻¹))
    exact hh.congr_deriv (by simp [div_eq_mul_inv]; ring)
  have hd₂ : deriv (deriv a) (‖y - x‖ ^ 2) =
      -(s ^ n)⁻¹ * deriv h (‖y - x‖ ^ 2 / s ^ 2) / s ^ 2 / s ^ 2 := by
    have he : deriv a = fun t => -(s ^ n)⁻¹ * h (t / s ^ 2) / s ^ 2 :=
      funext fun t => (hd t).deriv
    rw [he]
    let t := ‖y - x‖ ^ 2
    have hh := (h_smooth.differentiable (by simp) (t / s ^ 2)).hasDerivAt
    have hd' := ((((hh.comp t ((hasDerivAt_id t).div_const (s ^ 2))).const_mul
      (-(s ^ n)⁻¹)).div_const (s ^ 2))).deriv
    simpa [t, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hd'
  change D s (y - x) =
    s / 2 * Laplacian.laplacian (fun z => a (‖z - x‖ ^ 2)) y
  rw [radial_lap a ha, (hd _).deriv, hd₂]
  rfl

lemma P_deriv {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) :
    HasDerivAt (fun t => P t z) (D s z) s := by
  have hd : HasDerivAt (fun t : ℝ => ‖z‖ ^ 2 / t ^ 2)
      ((0 * s ^ 2 - ‖z‖ ^ 2 * (2 * s ^ (2 - 1))) / (s ^ 2) ^ 2) s :=
    (hasDerivAt_const s (‖z‖ ^ 2)).div (hasDerivAt_pow 2 s) (pow_ne_zero _ hs.ne')
  have hp := ((hasDerivAt_pow n s).inv (pow_ne_zero _ hs.ne')).mul
    ((h_smooth.differentiable (by simp) (‖z‖ ^ 2 / s ^ 2)).hasDerivAt.comp s hd)
  apply hp.congr_deriv
  unfold D
  simp only [Function.comp_apply, Pi.inv_apply, Pi.pow_apply]
  cases n with
  | zero => simp; field_simp; ring
  | succ n =>
    simp only [Nat.cast_succ, Nat.add_one_sub_one, pow_succ]
    field_simp
    ring

end Elliptic397058

namespace Elliptic397058

lemma D_zero {n : ℕ} {s : ℝ} (hs : 0 < s) {z : E n} (hz : s < ‖z‖) : D s z = 0 := by
  apply (P_deriv hs z).unique
  apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs hz] with t ht
  exact P_zero ht.1 ht.2.le

lemma scale_cont {n : ℕ} : ContinuousOn (fun p : ℝ × E n => D p.1 p.2)
    (Ioi 0 ×ˢ univ) := by
  have hc : Continuous h := h_smooth.continuous
  have hh : Continuous (deriv h) := h_smooth.continuous_deriv (by simp)
  intro p hp
  have hp0 : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold D
  fun_prop (discharger := positivity)

lemma Q_scale_cont {n : ℕ} : ContinuousOn (fun p : ℝ × E n => Q p.1 p.2)
    (Ioi 0 ×ˢ univ) := by
  have hj := j_smooth.continuous
  intro p hp
  have hp0 : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold Q
  fun_prop (discharger := positivity)

lemma slice_integrable {n : ℕ} {w k : E n → ℝ} (hw : LocallyIntegrable w volume)
    (hk : Continuous k) (x : E n) (R : ℝ)
    (hz : ∀ y, y ∉ closedBall x R → k y = 0) :
    Integrable (fun y => w y * k y) := by
  have hs : ∀ y, y ∉ closedBall x R → w y * k y = 0 := fun y hy => by rw [hz y hy, mul_zero]
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero _ hs
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hk.continuousOn
  exact (hw.integrableOn_isCompact (isCompact_closedBall x R)).mul_bdd
    hk.aestronglyMeasurable ((ae_restrict_iff' measurableSet_closedBall).2
      (Eventually.of_forall hM))

lemma prod_integrable {n : ℕ} {w : E n → ℝ} (hw : LocallyIntegrable w volume)
    (hm : Measurable w) {a b R : ℝ} {x : E n} {k : ℝ × E n → ℝ} (hk : Measurable k)
    (hc : ContinuousOn k (Icc a b ×ˢ closedBall x R))
    (hz : ∀ s ∈ Ioc a b, ∀ y ∉ closedBall x R, k (s, y) = 0) :
    Integrable (fun p : ℝ × E n => w p.2 * k p)
      ((volume.restrict (Ioc a b)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let S := closedBall x R
  let W := (S.indicator w)
  have hW : Integrable W := (integrable_indicator_iff measurableSet_closedBall).2
    (hw.integrableOn_isCompact (isCompact_closedBall x R))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x R)).exists_bound_of_continuousOn hc
  change Integrable _ (μ.prod volume)
  apply ((hW.norm.comp_snd μ).const_mul (max 0 M)).mono'
  · exact ((hm.comp measurable_snd).mul hk).aestronglyMeasurable
  · have hh : μ.prod (volume : Measure (E n)) =
        ((volume : Measure ℝ).prod volume).restrict (Ioc a b ×ˢ univ) := by
      conv_lhs => arg 2; rw [← Measure.restrict_univ (μ := (volume : Measure (E n)))]
      exact Measure.prod_restrict _ _
    rw [hh]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
    rcases p with ⟨s,y⟩
    have hs : s ∈ Ioc a b := hp.1
    change ‖w y * k (s,y)‖ ≤ max 0 M * ‖W y‖
    by_cases hy : y ∈ S
    · simp only [W, indicator_of_mem hy, norm_mul]
      rw [mul_comm (max 0 M)]
      exact mul_le_mul_of_nonneg_left ((hM (s,y) ⟨Ioc_subset_Icc_self hs, hy⟩).trans
        (le_max_right _ _)) (norm_nonneg _)
    · rw [hz s hs y hy, mul_zero, norm_zero, show W y = 0 from indicator_of_notMem hy _, norm_zero, mul_zero]

lemma Q_le {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) : Q s z ≤ (s ^ n)⁻¹ := by
  have hj : j (‖z‖ ^ 2 / s ^ 2) ≤ 1 := by
    by_cases ht : 1 ≤ ‖z‖ ^ 2 / s ^ 2
    · simp [j_zero ht]
    rw [j, ← intervalIntegral.integral_symm]
    have hle : ‖z‖ ^ 2 / s ^ 2 ≤ 1 := le_of_not_ge ht
    calc
      _ ≤ ∫ r in (‖z‖ ^ 2 / s ^ 2)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hle (h_smooth.continuous.intervalIntegrable _ _)
          (intervalIntegrable_const) (fun r _ => h_le r)
      _ ≤ 1 := by simp; positivity
  exact mul_le_of_le_one_right (by positivity) hj

lemma P_le {n : ℕ} {s : ℝ} (hs : 0 < s) (z : E n) : P s z ≤ (s ^ n)⁻¹ :=
  mul_le_of_le_one_right (by positivity) (h_le _)

lemma p_mass {n : ℕ} {s : ℝ} (hs : 0 < s) (x : E n) :
    (∫ y, P s (y - x)) = ∫ y : E n, P 1 y := by
  rw [integral_sub_right_eq_self (P s) x]
  have he : P s = fun y : E n => (s ^ n)⁻¹ * P 1 (s⁻¹ • y) := by
    ext y
    simp [P, norm_smul, abs_of_nonneg hs.le, div_eq_mul_inv, mul_pow, mul_comm]
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul]
  simp [E, abs_of_nonneg hs.le, abs_of_nonneg (pow_nonneg hs.le n),
    inv_mul_cancel_left₀ (pow_ne_zero n hs.ne')]

lemma mass_pos (n : ℕ) : 0 < ∫ y : E n, P 1 y := by
  have hp : Integrable (P 1 : E n → ℝ) := by
    have H := slice_integrable (w := fun _ : E n => (1 : ℝ))
      (locallyIntegrable_const _) (P_cont 1 (0 : E n)) 0 1
      (fun y hy => P_zero (by norm_num : (0 : ℝ) < 1) (z := y - 0)
        (le_of_lt (lt_of_not_ge (fun hh => hy (by simpa [mem_closedBall, dist_eq_norm] using hh)))))
    simpa using H
  rw [integral_pos_iff_support_of_nonneg (P_posScale (by norm_num : (0 : ℝ) < 1)) hp]
  apply (show Continuous (P 1 : E n → ℝ) by simpa using P_cont 1 (0 : E n)).isOpen_support.measure_pos (μ := volume)
  refine ⟨0, ?_⟩
  simp [P, h, Real.smoothTransition.one_of_one_le]

end Elliptic397058

namespace Elliptic397058

lemma q_mass {n : ℕ} {s : ℝ} (hs : 0 < s) (x : E n) :
    (∫ y, Q s (y - x)) = ∫ y : E n, Q 1 y := by
  rw [integral_sub_right_eq_self (Q s) x]
  have he : Q s = fun y : E n => (s ^ n)⁻¹ * Q 1 (s⁻¹ • y) := by
    ext y
    simp [Q, norm_smul, abs_of_nonneg hs.le, div_eq_mul_inv, mul_pow, mul_comm]
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul]
  simp [E, abs_of_nonneg (pow_nonneg hs.le n), inv_mul_cancel_left₀ (pow_ne_zero n hs.ne')]

lemma outside_bound {n : ℕ} {x y : E n} {R : ℝ} (hy : y ∉ closedBall x R) :
    R < ‖y - x‖ := by simpa [mem_closedBall, dist_eq_norm] using hy

lemma p_int {n : ℕ} {u : E n → ℝ} (hu : LocallyIntegrable u volume)
    {s : ℝ} (hs : 0 < s) (x : E n) :
    Integrable (fun y => u y * P s (y - x)) :=
  slice_integrable hu (P_cont s x) x s fun y hy => P_zero hs (outside_bound hy).le

lemma q_int {n : ℕ} {u : E n → ℝ} (hu : LocallyIntegrable u volume)
    {s : ℝ} (hs : 0 < s) (x : E n) :
    Integrable (fun y => u y * Q s (y - x)) :=
  slice_integrable hu (Q_smooth s x).continuous x s fun y hy => Q_zero hs (outside_bound hy).le

lemma P_limit {n : ℕ} {u : E n → ℝ} (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun s : ℝ => ∫ y, u y * P s (y - x))
      (𝓝[>] 0) (𝓝 (u x * ∫ y : E n, P 1 y)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (E n))).ae_tendsto_average_norm_sub hu]
    with x hx
  have H := hx.comp (Besicovitch.tendsto_filterAt volume x)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbound : ∀ s : ℝ, 0 < s →
      ‖(∫ y, u y * P s (y - x)) - u x * (∫ y : E n, P 1 y)‖ ≤
        volume.real (ball (0 : E n) 1) * (⨍ y in closedBall x s, ‖u y - u x‖) := by
    intro s hs
    let B := closedBall x s
    have hc : LocallyIntegrable (fun y => u y - u x) volume := hu.sub (locallyIntegrable_const _)
    have hP := p_int (locallyIntegrable_const (u x)) hs x
    have he : (∫ y, u y * P s (y - x)) - u x * (∫ y : E n, P 1 y) =
        ∫ y, (u y - u x) * P s (y - x) := by
      rw [← p_mass hs x, ← integral_const_mul, ← integral_sub (p_int hu hs x) hP]
      simp_rw [sub_mul]
    rw [he]
    calc
      _ ≤ ∫ y, ‖(u y - u x) * P s (y - x)‖ := norm_integral_le_integral_norm _
      _ = ∫ y in B, ‖(u y - u x) * P s (y - x)‖ := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          rw [P_zero hs (outside_bound hy).le, mul_zero, norm_zero]
      _ ≤ ∫ y in B, (s ^ n)⁻¹ * ‖u y - u x‖ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        · exact (hc.integrableOn_isCompact (isCompact_closedBall x s)).norm.const_mul _
        · exact Eventually.of_forall fun y => by
            change ‖(u y - u x) * P s (y - x)‖ ≤ (s ^ n)⁻¹ * ‖u y - u x‖
            rw [norm_mul, Real.norm_of_nonneg (P_posScale hs _), mul_comm]
            gcongr
            exact P_le hs _
      _ = _ := by
        rw [integral_const_mul, setAverage_eq]
        have hv : volume.real B = s ^ n * volume.real (ball (0 : E n) 1) := by
          simp [B, Measure.real, Measure.addHaar_closedBall volume x hs.le, E,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le n)]
        rw [hv, smul_eq_mul]
        have hb : volume.real (ball (0 : E n) 1) ≠ 0 :=
          (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
            measure_ball_lt_top.ne).ne'
        field_simp
        rfl
  have hh : Tendsto (fun s : ℝ => volume.real (ball (0 : E n) 1) *
      (⨍ y in closedBall x s, ‖u y - u x‖)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using H.const_mul (volume.real (ball (0 : E n) 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono hbound)

lemma D_meas {n : ℕ} : Measurable (fun p : ℝ × E n => D p.1 p.2) := by
  have hh : Measurable (deriv h) := (h_smooth.continuous_deriv (by simp)).measurable
  have hc : Measurable h := h_smooth.continuous.measurable
  unfold D
  fun_prop

lemma Q_meas {n : ℕ} : Measurable (fun p : ℝ × E n => Q p.1 p.2) := by
  have hj : Measurable j := j_smooth.continuous.measurable
  unfold Q
  fun_prop

lemma p_identity {n : ℕ} {u f : E n → ℝ} (um : Measurable u)
    (hu : LocallyIntegrable u volume)
    (weak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤,
      (∫ y, u y * (-Laplacian.laplacian (⇑φ) y)) = ∫ y, f y * φ y)
    (x : E n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y, u y * P a (y - x)) =
      (∫ y, u y * P b (y - x)) + ∫ s in Ioc a b, (s / 2) * ∫ y, f y * Q s (y - x) := by
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs => ha.trans_le hs.1
  let T : ℝ × E n → ℝ × E n := fun p => (p.1, p.2 - x)
  have hTc : Continuous T := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hc : ContinuousOn (fun p : ℝ × E n => D p.1 (p.2 - x))
      (Icc a b ×ˢ closedBall x b) :=
    scale_cont.comp hTc.continuousOn fun p hp => ⟨hpos _ hp.1, trivial⟩
  have hi := prod_integrable hu um (D_meas.comp hTc.measurable) hc
    (fun s hs y hy => D_zero (ha.trans hs.1) (hs.2.trans_lt (outside_bound hy)))
  have he : ∫ s in Ioc a b, ∫ y, u y * D s (y - x) =
      (∫ y, u y * P b (y - x)) - ∫ y, u y * P a (y - x) := by
    rw [integral_integral_swap hi, ← integral_sub (p_int hu (ha.trans_le hab) x) (p_int hu ha x)]
    apply integral_congr_ae
    filter_upwards with y
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => P_deriv (hpos s ((uIcc_of_le hab) ▸ hs)) (y - x))]
    · ring
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact scale_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hpos s hs, trivial⟩)
  have hw : ∀ s ∈ Ioc a b, (∫ y, u y * D s (y - x)) =
      -((s / 2) * ∫ y, f y * Q s (y - x)) := by
    intro s hs
    have H := weak (testQ s (ha.trans hs.1) x)
    simp only [testQ, TestFunction.coe_mk] at H
    simp_rw [D_lap]
    rw [← H, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hw, integral_neg] at he
  linarith

end Elliptic397058

namespace Elliptic397058

noncomputable def excess {n : ℕ} (u : E n → ℝ) (B : ℝ) (x : E n) :=
  max 0 (|u x| - B)

lemma excess_integrable {n : ℕ} {u : E n → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hu : MemLp u (ENNReal.ofReal p) volume) {B : ℝ} (hB : 1 ≤ B) :
    Integrable (excess u B) := by
  have H := hu.integrable_norm_rpow (by simp [show 0 < p by linarith]) (by simp)
  have he := ENNReal.toReal_ofReal (show 0 ≤ p by linarith)
  rw [he] at H
  refine H.mono' ((aemeasurable_const.max (hu.aestronglyMeasurable.aemeasurable.abs.sub
    aemeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  unfold excess
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  apply max_le (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.norm_eq_abs]
  by_cases hx : 1 ≤ |u x|
  · have hh := Real.rpow_le_rpow_of_exponent_le hx hp
    rw [Real.rpow_one] at hh
    linarith
  · have hh := Real.rpow_nonneg (abs_nonneg (u x)) p
    linarith [lt_of_not_ge hx]

lemma kernel_bound {n : ℕ} {u f : E n → ℝ} (um : Measurable u) (fm : Measurable f)
    (hu : LocallyIntegrable u volume) (hf : LocallyIntegrable f volume)
    (weak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤,
      (∫ y, u y * (-Laplacian.laplacian (⇑φ) y)) = ∫ y, f y * φ y)
    {C : ℝ} (hC : 0 ≤ C) (hfu : ∀ᵐ y ∂volume, |f y| ≤ C * |u y|)
    {B : ℝ} (hB : 0 ≤ B) (hv : Integrable (excess u B))
    (x : E n) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ENNReal.ofReal (|(∫ y, u y * P a (y - x))|) ≤
      ENNReal.ofReal (|(∫ y, u y * P R (y - x))| +
        B * (C * (∫ y : E n, Q 1 y) * R^2 / 4)) +
      ∫⁻ s in Ioc 0 R, ∫⁻ y, ENNReal.ofReal (C * (s / 2) * Q s (y - x) * excess u B y) := by
  let v := excess u B
  let q := ∫ y : E n, Q 1 y
  have hq : 0 ≤ q := integral_nonneg (Q_posScale (by norm_num))
  let μ : Measure ℝ := volume.restrict (Ioc a R)
  have hR : 0 < R := ha.trans_le haR
  let T : ℝ × E n → ℝ × E n := fun p => (p.1, p.2 - x)
  have hTc : Continuous T := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hkc : ContinuousOn (fun p : ℝ × E n => (p.1 / 2) * Q p.1 (p.2 - x))
      (Icc a R ×ˢ closedBall x R) :=
    (continuous_fst.div_const 2).continuousOn.mul
      (Q_scale_cont.comp hTc.continuousOn fun p hp => ⟨ha.trans_le hp.1.1, trivial⟩)
  have hkm : Measurable (fun p : ℝ × E n => (p.1 / 2) * Q p.1 (p.2 - x)) :=
    (measurable_fst.div_const 2).mul (Q_meas.comp hTc.measurable)
  have hzero : ∀ s ∈ Ioc a R, ∀ y ∉ closedBall x R, (s / 2) * Q s (y - x) = 0 :=
    fun s hs y hy => by rw [Q_zero (ha.trans hs.1) (hs.2.trans (outside_bound hy).le), mul_zero]
  have hfn : LocallyIntegrable (fun y => ‖f y‖) volume := fun y => (hf y).norm
  have hfi := (prod_integrable hfn fm.norm hkm hkc hzero).integral_prod_left
  have hvi := ((prod_integrable hv.locallyIntegrable
    (measurable_const.max (um.abs.sub measurable_const)) hkm hkc hzero).const_mul C).integral_prod_left
  let F : ℝ → ℝ := fun s => ∫ y, |f y| * ((s / 2) * Q s (y - x))
  let V : ℝ → ℝ := fun s => ∫ y, C * (s / 2) * Q s (y - x) * v y
  have hF : Integrable F μ := hfi
  have hV : Integrable V μ := by
    apply hvi.congr
    filter_upwards with s
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by dsimp [V, v]; ring
  have hBint : Integrable (fun s : ℝ => C * B * q * (s / 2)) μ :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hstep : ∀ s ∈ Ioc a R, F s ≤ C * B * q * (s / 2) + V s := by
    intro s hs
    have hs0 := ha.trans hs.1
    have hJ := (q_int (locallyIntegrable_const (C * B)) hs0 x).const_mul (s / 2)
    have hJv := (q_int hv.locallyIntegrable hs0 x).const_mul (C * (s / 2))
    have hE : C * B * q * (s / 2) = ∫ y, (s / 2) * (C * B * Q s (y - x)) := by
      rw [integral_const_mul, integral_const_mul, q_mass hs0 x]
      dsimp [q]; ring
    have hEv : V s = ∫ y, (C * (s / 2)) * (v y * Q s (y - x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    rw [hE, hEv, ← integral_add hJ hJv]
    have hFi : Integrable (fun y => |f y| * ((s / 2) * Q s (y - x))) := by
      have hi0 : Integrable (fun y => (s / 2) * (|f y| * Q s (y - x))) :=
        (q_int hfn hs0 x).const_mul (s / 2)
      exact hi0.congr (Eventually.of_forall fun y => by dsimp; ring)
    apply integral_mono_ae hFi (hJ.add hJv)
    filter_upwards [hfu] with y hy
    have hvy : |u y| ≤ B + v y := by dsimp [v, excess]; linarith [le_max_right 0 (|u y| - B)]
    have hk := mul_nonneg (show 0 ≤ s / 2 by positivity) (Q_posScale hs0 (y - x))
    calc
      _ ≤ (C * (B + v y)) * ((s / 2) * Q s (y - x)) :=
        mul_le_mul_of_nonneg_right (hy.trans (mul_le_mul_of_nonneg_left hvy hC)) hk
      _ = _ := by simp only [Pi.add_apply]; dsimp [v]; ring
  have hFbound : (∫ s, F s ∂μ) ≤ B * (C * q * R^2 / 4) + ∫ s, V s ∂μ := by
    calc
      _ ≤ ∫ s, (C * B * q * (s / 2)) + V s ∂μ :=
        integral_mono_ae hF (hBint.add hV) ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall hstep))
      _ = (C * B * q * (R^2 - a^2) / 4) + ∫ s, V s ∂μ := by
        rw [integral_add hBint hV]
        congr 1
        change (∫ s in Ioc a R, C * B * q * (s / 2)) = _
        rw [← intervalIntegral.integral_of_le haR]
        rw [show (fun s : ℝ => C * B * q * (s / 2)) = fun s => (C * B * q / 2) * s by
          funext s; ring, intervalIntegral.integral_const_mul, integral_id]
        ring
      _ ≤ _ := by
        have hn : 0 ≤ C * B * q * a^2 := by positivity
        nlinarith
  have habs : |∫ s, (s / 2) * (∫ y, f y * Q s (y - x)) ∂μ| ≤ ∫ s, F s ∂μ := by
    calc
      _ ≤ ∫ s, ‖(s / 2) * ∫ y, f y * Q s (y - x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ _ := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hF
        · apply (ae_restrict_iff' measurableSet_Ioc).mpr
          refine Eventually.of_forall fun s hs => ?_
          have hs0 := ha.trans hs.1
          change ‖(s / 2) * (∫ y, f y * Q s (y - x))‖ ≤ F s
          rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ s / 2 by positivity)]
          unfold F
          apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans_eq
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall fun y => by
            dsimp
            rw [abs_mul, abs_of_nonneg (Q_posScale hs0 _)]
            ring
  rw [p_identity um hu weak x ha haR]
  have hsum : |(∫ y, u y * P R (y - x)) + ∫ s, (s / 2) * (∫ y, f y * Q s (y - x)) ∂μ| ≤
      |∫ y, u y * P R (y - x)| + (B * (C * q * R^2 / 4) + ∫ s, V s ∂μ) :=
    (abs_add_le _ _).trans (add_le_add_right (habs.trans hFbound) _)
  apply (ENNReal.ofReal_le_ofReal hsum).trans
  have hnn : ∀ s ∈ Ioc a R, ∀ y, 0 ≤ C * (s / 2) * Q s (y - x) * v y := by
    intro s hs y
    have hs0 : 0 < s := ha.trans hs.1
    have hQ := Q_posScale hs0 (y - x)
    have hv0 : 0 ≤ v y := le_max_left _ _
    positivity
  have hVnn : 0 ≤ᵐ[μ] V := (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun s hs => integral_nonneg (hnn s hs))
  rw [← add_assoc, ENNReal.ofReal_add (by positivity) (integral_nonneg_of_ae hVnn)]
  gcongr
  rw [ofReal_integral_eq_lintegral_ofReal hV hVnn]
  have hsub : Ioc a R ⊆ Ioc (0 : ℝ) R := fun s hs => ⟨ha.trans hs.1, hs.2⟩
  apply (setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)).trans_le
    (lintegral_mono_set hsub)
  apply ofReal_integral_eq_lintegral_ofReal
  · have Hi := (q_int hv.locallyIntegrable (ha.trans hs.1) x).const_mul (C * (s / 2))
    exact Hi.congr (Eventually.of_forall fun _ => by dsimp [v]; ring)
  · exact Eventually.of_forall (hnn s hs)

end Elliptic397058

namespace Elliptic397058

lemma kernel_mass {n : ℕ} (v : E n → ℝ) (vm : Measurable v) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) :
    (∫⁻ x : E n, ∫⁻ s in Ioc 0 R, ∫⁻ y : E n,
      ENNReal.ofReal (C * (s / 2) * Q s (y - x) * v y)) =
    ENNReal.ofReal (C * (∫ y : E n, Q 1 y) * R^2 / 4) * ∫⁻ y, ENNReal.ofReal (v y) := by
  let k := fun (x : E n) (s : ℝ) (y : E n) =>
    ENNReal.ofReal (C * (s / 2) * Q s (y - x) * v y)
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  have hk : Measurable (fun z : (E n × ℝ) × E n => k z.1.1 z.1.2 z.2) := by
    unfold k
    apply Measurable.ennreal_ofReal
    exact ((measurable_const.mul (measurable_fst.snd.div_const 2)).mul
      (Q_meas.comp (measurable_fst.snd.prodMk
        (measurable_snd.sub measurable_fst.fst)))).mul (vm.comp measurable_snd)
  have hswap : ∀ s ∈ Ioc 0 R, (∫⁻ x, ∫⁻ y, k x s y) =
      ENNReal.ofReal (C * (s / 2) * (∫ y : E n, Q 1 y)) * ∫⁻ y, ENNReal.ofReal (v y) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hCs : 0 ≤ C * (s / 2) := by positivity
    have hks : Measurable (Function.uncurry (fun x y : E n => k x s y)) :=
      hk.comp ((measurable_fst.prodMk (measurable_const (a := s))).prodMk measurable_snd)
    rw [lintegral_lintegral_swap hks.aemeasurable]
    have he : ∀ y : E n, (∫⁻ x, k x s y) =
        ENNReal.ofReal (C * (s / 2) * (∫ y : E n, Q 1 y)) * ENNReal.ofReal (v y) := by
      intro y
      simp only [k, ENNReal.ofReal_mul hCs, ENNReal.ofReal_mul
        (mul_nonneg hCs (Q_posScale hs0 _))]
      simp_rw [mul_assoc]
      have hqm : Measurable (fun x : E n => ENNReal.ofReal (Q s (y - x))) :=
        (Q_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).ennreal_ofReal
      rw [lintegral_const_mul _ (hqm.mul_const _), lintegral_mul_const _ hqm]
      rw [lintegral_sub_left_eq_self (μ := volume) (fun z => ENNReal.ofReal (Q s z)) y]
      have hI : Integrable (Q s : E n → ℝ) := by
        simpa using q_int (locallyIntegrable_const (1 : ℝ)) hs0 (0 : E n)
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (Q_posScale hs0))]
      have hM := q_mass hs0 (0 : E n)
      simp only [sub_zero] at hM
      rw [hM]
    simp_rw [he]
    rw [lintegral_const_mul _ vm.ennreal_ofReal]
  change (∫⁻ x, ∫⁻ s, ∫⁻ y, k x s y ∂volume ∂μ ∂volume) = _
  rw [lintegral_lintegral_swap hk.lintegral_prod_right.aemeasurable]
  rw [setLIntegral_congr_fun measurableSet_Ioc hswap]
  have htm : Measurable (fun s : ℝ => ENNReal.ofReal
      (C * (s / 2) * (∫ y : E n, Q 1 y))) :=
    ((measurable_const.mul (measurable_id.div_const 2)).mul measurable_const).ennreal_ofReal
  rw [lintegral_mul_const _ htm]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => by
      have : 0 ≤ (∫ y : E n, Q 1 y) := integral_nonneg (Q_posScale (by norm_num))
      have : 0 < s := hs.1
      positivity))]
  congr 1
  rw [← intervalIntegral.integral_of_le hR.le]
  rw [show (fun s : ℝ => C * (s / 2) * (∫ y : E n, Q 1 y)) =
      fun s => (C * (∫ y : E n, Q 1 y) / 2) * s by funext s; ring]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

lemma bounded {n : ℕ} {u f : E n → ℝ} (um : Measurable u) (fm : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p) volume)
    (hf : LocallyIntegrable f volume)
    (weak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤,
      (∫ y, u y * (-Laplacian.laplacian (⇑φ) y)) = ∫ y, f y * φ y)
    {C : ℝ} (hC : 0 ≤ C) (hfu : ∀ᵐ y ∂volume, |f y| ≤ C * |u y|) :
    MemLp u ⊤ volume := by
  let m := ∫ y : E n, P 1 y
  let q := ∫ y : E n, Q 1 y
  have hm : 0 < m := mass_pos n
  have hq : 0 ≤ q := integral_nonneg (Q_posScale (by norm_num))
  let R := min 1 (m / (1 + C * q))
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hR1 : R ≤ 1 := min_le_left _ _
  let α := C * q * R^2 / 4
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hαm : α ≤ m / 2 := by
    have hr : R * (1 + C * q) ≤ m :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h₁ : C * q * R^2 ≤ C * q * R := by
      gcongr
      nlinarith
    dsimp [α]
    nlinarith
  have ul := hu.locallyIntegrable (by
    simpa using ENNReal.ofReal_le_ofReal hp)
  have hv₁ := excess_integrable hp hu (B := 1) le_rfl
  let A := m + (R ^ n)⁻¹ * ∫ y, excess u 1 y
  have hA : 0 ≤ A := by
    have : 0 ≤ ∫ y, excess u 1 y := integral_nonneg fun _ => le_max_left _ _
    dsimp [A]; positivity
  have hfixed (x : E n) : |∫ y, u y * P R (y - x)| ≤ A := by
    have hI := p_int hv₁.locallyIntegrable hR x
    have hJ := p_int (locallyIntegrable_const (1 : ℝ)) hR x
    calc
      _ ≤ ∫ y, ‖u y * P R (y - x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (1 * P R (y - x)) + excess u 1 y * P R (y - x) := by
        apply integral_mono_ae (p_int ul hR x).norm (hJ.add hI)
        filter_upwards with y
        change ‖u y * P R (y - x)‖ ≤ 1 * P R (y - x) + excess u 1 y * P R (y - x)
        rw [norm_mul, Real.norm_of_nonneg (P_posScale hR _), Real.norm_eq_abs, ← add_mul]
        apply mul_le_mul_of_nonneg_right _ (P_posScale hR _)
        dsimp [excess]; linarith [le_max_right 0 (|u y| - 1)]
      _ ≤ A := by
        rw [integral_add hJ hI]
        simp only [one_mul, p_mass hR]
        dsimp [A, m]
        rw [← integral_const_mul]
        apply add_le_add_right
        apply integral_mono hI (hv₁.const_mul _)
        intro y
        exact (mul_le_mul_of_nonneg_left (P_le hR _) (le_max_left _ _)).trans_eq (mul_comm _ _)
  let B := max 1 (2 * A / m)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := by linarith
  have hAB : A + B * α ≤ m * B := by
    have hh := (div_le_iff₀ hm).mp (le_max_right 1 (2 * A / m))
    have hh' := mul_le_mul_of_nonneg_left hαm hB0
    nlinarith
  let v := excess u B
  have vm : Measurable v := measurable_const.max (um.abs.sub measurable_const)
  have hv := excess_integrable hp hu hB
  let K := fun x : E n => ∫⁻ s in Ioc 0 R, ∫⁻ y,
      ENNReal.ofReal (C * (s / 2) * Q s (y - x) * v y)
  have hvle : ∀ᵐ x ∂volume, ENNReal.ofReal m * ENNReal.ofReal (v x) ≤ K x := by
    filter_upwards [P_limit ul] with x hx
    have ht : Tendsto (fun s : ℝ => ENNReal.ofReal |∫ y, u y * P s (y - x)|)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (m * |u x|))) := by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm.le, mul_comm, m, Function.comp_def] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.abs)
    have hle : ENNReal.ofReal (m * |u x|) ≤ ENNReal.ofReal (m * B) + K x := by
      apply le_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsGT hR] with s hs
      have hA' : |∫ y, u y * P R (y - x)| + B * α ≤ m * B :=
        (add_le_add_left (hfixed x) _).trans hAB
      exact (kernel_bound um fm ul hf weak hC hfu hB0 hv x hs.1 hs.2.le).trans
        (add_le_add_left (ENNReal.ofReal_le_ofReal hA') _)
    by_cases h : |u x| ≤ B
    · simp [v, excess, max_eq_left (sub_nonpos.mpr h)]
    change ENNReal.ofReal m * ENNReal.ofReal (excess u B x) ≤ K x
    rw [excess, max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    rw [← ENNReal.ofReal_mul hm.le]
    apply (ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top))
    convert hle using 1
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hm.le (sub_nonneg.mpr (le_of_not_ge h)))]
    congr 1
    ring
  let V := ∫⁻ y, ENNReal.ofReal (v y)
  have hV : V < ⊤ := by
    rw [show V = ENNReal.ofReal (∫ y, v y) from
      (ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall fun _ => le_max_left _ _)).symm]
    exact ENNReal.ofReal_lt_top
  have hh : ENNReal.ofReal m * V ≤ ENNReal.ofReal α * V := by
    have H := lintegral_mono_ae hvle
    rw [lintegral_const_mul _ vm.ennreal_ofReal, kernel_mass v vm hC hR] at H
    exact H
  have hz : V = 0 := by
    by_contra hn
    have hlt : ENNReal.ofReal α < ENNReal.ofReal m :=
      (ENNReal.ofReal_lt_ofReal_iff hm).mpr (by linarith)
    exact (not_lt_of_ge hh) (by simpa only [mul_comm] using ENNReal.mul_lt_mul_right hn hV.ne hlt)
  have he := (lintegral_eq_zero_iff vm.ennreal_ofReal).mp hz
  apply memLp_top_of_bound um.aestronglyMeasurable B
  filter_upwards [he] with x hx
  have hz' : v x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  rw [Real.norm_eq_abs]
  exact sub_nonpos.mp ((le_max_right 0 (|u x| - B)).trans hz')

end Elliptic397058

open Elliptic397058

theorem OMA.solution : type_of% @OMA.S_mo_397058.main := by
  intro n hn lam hlam ρ u hρ hρtop hu weak
  let p := 2 * (n : ℝ) / ((n : ℝ) - 2)
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ p := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hu' : MemLp u (ENNReal.ofReal p) volume := hu.1
  let w := hu'.aestronglyMeasurable.mk u
  let r := hρtop.aestronglyMeasurable.mk ρ
  have hw : u =ᵐ[volume] w := hu'.aestronglyMeasurable.ae_eq_mk
  have hr : ρ =ᵐ[volume] r := hρtop.aestronglyMeasurable.ae_eq_mk
  have wm : Measurable w := hu'.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have rm : Measurable r := hρtop.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hwLp := MemLp.ae_eq hw hu'
  let C := lam * (eLpNorm ρ ⊤ volume).toReal
  let f := fun y => lam * (r y * w y)
  have fm : Measurable f := measurable_const.mul (rm.mul wm)
  have hC : 0 ≤ C := mul_nonneg hlam.le ENNReal.toReal_nonneg
  have hfw : ∀ᵐ y ∂volume, |f y| ≤ C * |w y| := by
    filter_upwards [hr, ae_le_eLpNormEssSup (f := ρ) (μ := volume)] with y hy hy'
    have hh := ENNReal.toReal_mono hρtop.2.ne (show ‖ρ y‖ₑ ≤ eLpNorm ρ ⊤ volume from hy')
    simp only [toReal_enorm, Real.norm_eq_abs] at hh
    dsimp [f, C]
    rw [abs_mul, abs_mul, abs_of_nonneg hlam.le, ← hy]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hlam.le) (abs_nonneg _) 
  have hl := hwLp.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hf : LocallyIntegrable f volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    apply ((hl.integrableOn_isCompact hK).norm.const_mul C).mono' fm.aestronglyMeasurable
    exact (ae_restrict_of_ae hfw).mono fun y hy => by simpa [Real.norm_eq_abs] using hy
  have weak' : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤,
      (∫ y, w y * (-Laplacian.laplacian (⇑φ) y)) = ∫ y, f y * φ y := by
    intro φ
    calc
      _ = ∫ y, u y * (-Laplacian.laplacian (⇑φ) y) :=
        integral_congr_ae (hw.mono fun y hy => by dsimp; rw [hy])
      _ = _ := weak φ
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hr, hw] with y hy hz
        simp [f, hy, hz, mul_assoc]
  exact MemLp.ae_eq hw.symm (bounded wm fm hp hwLp hf weak' hC hfw)
