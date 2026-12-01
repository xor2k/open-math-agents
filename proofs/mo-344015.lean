import OMAStatements.S_mo_344015

open Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators Topology

namespace OMA
open S_mo_344015

private noncomputable def gaussian (d : ℕ) : Measure (Point d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

private noncomputable def normalize {d : ℕ} (z : Point d) : Point d :=
  fun i => z i / Real.sqrt (∑ j, (z j) ^ 2)

private theorem measurable_normalize {d : ℕ} : Measurable (@normalize d) := by
  unfold normalize
  fun_prop

private instance {d : ℕ} : IsProbabilityMeasure (gaussian d) := by
  unfold gaussian
  infer_instance

private instance {d : ℕ} : IsProbabilityMeasure (sphereLaw d) := by
  change IsProbabilityMeasure ((gaussian d).map normalize)
  exact Measure.isProbabilityMeasure_map measurable_normalize.aemeasurable

private theorem sq_le_sum_sq {d : ℕ} (z : Point d) (i : Fin d) :
    z i ^ 2 ≤ ∑ j, z j ^ 2 :=
  Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
    (Finset.mem_univ i)

private theorem norm_normalize_le {d : ℕ} (z : Point d) : ‖normalize z‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  have hsum : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (z j)
  by_cases h : Real.sqrt (∑ j, z j ^ 2) = 0
  · simp [normalize, h]
  · have hs : 0 < Real.sqrt (∑ j, z j ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [normalize, Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_one hs]
    have he := sq_le_sum_sq z i
    apply abs_le_of_sq_le_sq _ hs.le
    simpa only [Real.sq_sqrt hsum] using he

private theorem ae_norm_le {d : ℕ} : ∀ᵐ u ∂sphereLaw d, ‖u‖ ≤ 1 := by
  change ∀ᵐ u ∂(gaussian d).map normalize, ‖u‖ ≤ 1
  rw [ae_map_iff measurable_normalize.aemeasurable (measurableSet_le measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall norm_normalize_le

private theorem ae_sum_sq {d : ℕ} (i : Fin d) :
    ∀ᵐ u ∂sphereLaw d, ∑ j, u j ^ 2 = 1 := by
  change ∀ᵐ u ∂(gaussian d).map normalize, ∑ j, u j ^ 2 = 1
  rw [ae_map_iff measurable_normalize.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have heval : (gaussian d).map (fun z => z i) = gaussianReal 0 1 := by
    change (gaussian d).map (Function.eval i) = _
    rw [gaussian, Measure.pi_map_eval]
    simp
  have hz : ∀ᵐ z ∂gaussian d, z i ≠ 0 := by
    have h : ∀ᵐ t ∂gaussianReal 0 1, t ≠ (0 : ℝ) := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
      rw [ae_iff]
      simp
    rw [← heval] at h
    exact (ae_map_iff (show Measurable (fun z : Point d => z i) by fun_prop).aemeasurable
      (show MeasurableSet {t : ℝ | t ≠ 0} from (measurableSet_singleton 0).compl)).1 h
  filter_upwards [hz] with z hz
  have hs : 0 < ∑ j, z j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hz) (sq_le_sum_sq z i)
  simp only [normalize, div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt hs.le, div_self hs.ne']

private theorem integral_normalize {d : ℕ} {f : Point d → ℝ} (hf : Measurable f) :
    (∫ u, f u ∂sphereLaw d) = ∫ z, f (normalize z) ∂gaussian d :=
  integral_map measurable_normalize.aemeasurable hf.aestronglyMeasurable

private theorem integral_transform {d : ℕ} {T : Point d → Point d}
    (hT : MeasurePreserving T (gaussian d) (gaussian d))
    {f : Point d → ℝ} (hf : Measurable f) :
    (∫ u, f u ∂sphereLaw d) = ∫ z, f (normalize (T z)) ∂gaussian d := by
  rw [integral_normalize hf]
  have h := integral_map (μ := gaussian d) hT.measurable.aemeasurable
    (hf.comp measurable_normalize).aestronglyMeasurable
  rwa [hT.map_eq] at h

private theorem flip_preserving {d : ℕ} (i : Fin d) :
    MeasurePreserving (fun (z : Point d) j => if j = i then -z j else z j)
      (gaussian d) (gaussian d) := by
  change MeasurePreserving
    (fun (z : Point d) j => (fun (k : Fin d) (t : ℝ) => if k = i then -t else t) j (z j)) _ _
  refine measurePreserving_pi (α := fun _ => ℝ) (β := fun _ => ℝ)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    (f := fun j t => if j = i then -t else t) ?_
  intro j
  by_cases h : j = i
  · simp only [h, if_true]
    exact ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  · simp only [h, if_false]
    exact MeasurePreserving.id _

/-- Flipping one coordinate changes the sign of a mixed second moment. -/
private theorem mixed_moment_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (∫ u, u i * u j ∂sphereLaw d) = 0 := by
  have h := integral_transform (flip_preserving i)
    (f := fun u => u i * u j) (by fun_prop)
  have he (z : Point d) :
      normalize (fun k => if k = i then -z k else z k) i *
        normalize (fun k => if k = i then -z k else z k) j =
      -(normalize z i * normalize z j) := by
    have hs (k : Fin d) : (if k = i then -z k else z k) ^ 2 = z k ^ 2 := by
      split_ifs <;> ring
    simp [normalize, hs, hij.symm, neg_div]
  simp_rw [he] at h
  rw [integral_neg, ← integral_normalize
    (show Measurable (fun u : Point d => u i * u j) by fun_prop)] at h
  linarith

private theorem perm_preserving {d : ℕ} (e : Fin d ≃ Fin d) :
    MeasurePreserving (fun (z : Point d) i => z (e i)) (gaussian d) (gaussian d) := by
  have h := measurePreserving_piCongrLeft
    (α := fun _ : Fin d => ℝ) (fun _ => gaussianReal 0 1) e.symm
  unfold gaussian
  convert h using 1
  funext z i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private theorem diag_moment_eq {d : ℕ} (i j : Fin d) :
    (∫ u, u i ^ 2 ∂sphereLaw d) = ∫ u, u j ^ 2 ∂sphereLaw d := by
  classical
  let e := Equiv.swap i j
  have h := integral_transform (perm_preserving e)
    (f := fun u => u i ^ 2) (by fun_prop)
  have he (z : Point d) : normalize (fun k => z (e k)) i = normalize z j := by
    simp [normalize, show e i = j from Equiv.swap_apply_left i j,
      Equiv.sum_comp e (fun k => z k ^ 2)]
  simp_rw [he] at h
  rw [← integral_normalize (show Measurable (fun u : Point d => u j ^ 2) by fun_prop)] at h
  exact h

private theorem integrable_moment {d : ℕ} (i j : Fin d) :
    Integrable (fun u => u i * u j) (sphereLaw d) := by
  apply (integrable_const (1 : ℝ)).mono'
    (show Measurable (fun u : Point d => u i * u j) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_norm_le (d := d)] with u hu
  rw [norm_mul]
  exact mul_le_one₀ ((norm_le_pi_norm u i).trans hu) (norm_nonneg _)
    ((norm_le_pi_norm u j).trans hu)

/-- The diagonal moments are equal and sum to one. -/
private theorem diag_moment {d : ℕ} (i : Fin d) :
    (∫ u, u i ^ 2 ∂sphereLaw d) = 1 / (d : ℝ) := by
  have h := calc
    (∑ j : Fin d, ∫ u, u j ^ 2 ∂sphereLaw d) =
        ∫ u, ∑ j, u j ^ 2 ∂sphereLaw d := by
      rw [integral_finsetSum]
      intro j _
      simpa only [pow_two] using integrable_moment j j
    _ = ∫ _ : Point d, (1 : ℝ) ∂sphereLaw d := integral_congr_ae (ae_sum_sq i)
    _ = 1 := by simp
  simp_rw [fun j : Fin d => diag_moment_eq j i] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply (eq_div_iff (show (d : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt i.pos))).2
  rwa [mul_comm]

private theorem average_quadratic (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u, quadratic A u ∂sphereLaw d) = A.trace / (d : ℝ) := by
  classical
  have hi (i j : Fin d) :
      Integrable (fun u => A i j * (u i * u j)) (sphereLaw d) :=
    (integrable_moment i j).const_mul _
  calc
    (∫ u, quadratic A u ∂sphereLaw d) =
        ∫ u, ∑ i, ∑ j, A i j * (u i * u j) ∂sphereLaw d := by
      simp only [quadratic, mul_left_comm, mul_assoc]
    _ = ∑ i, ∑ j, A i j * (∫ u, u i * u j ∂sphereLaw d) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      simp_rw [integral_const_mul]
    _ = A.trace / (d : ℝ) := by
      rw [Matrix.trace, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [← pow_two, diag_moment, div_eq_mul_inv]
      · intro j _ hj
        rw [mixed_moment_zero (Ne.symm hj), mul_zero]
      · simp


open InformationTheory

private theorem klFun_le_sq {q : ℝ} (hq : 0 < q) :
    klFun q ≤ (q - 1) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hq.le
  unfold klFun
  nlinarith

private noncomputable def klCoeff (q : ℝ) : ℝ :=
  Function.update (fun x : ℝ => klFun x / (x - 1) ^ 2) 1 (1 / 2) q

/-- The centered relative entropy has quadratic coefficient one half at one. -/
private theorem continuousAt_klCoeff : ContinuousAt klCoeff 1 := by
  unfold klCoeff
  rw [continuousAt_update_same]
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := Real.log) (g' := fun x => 2 * (x - 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · have h : ∀ᶠ x in 𝓝 (1 : ℝ), x ∈ Set.Ioi (0 : ℝ) :=
      isOpen_Ioi.mem_nhds (by norm_num)
    exact (h.filter_mono nhdsWithin_le_nhds).mono
      fun x hx => hasDerivAt_klFun (ne_of_gt hx)
  · exact .of_forall fun x => by
      have h := ((hasDerivAt_id x).sub_const 1).pow 2
      change HasDerivAt ((fun y : ℝ => y - 1) ^ 2) (2 * (x - 1)) x
      simpa using h
  · filter_upwards [self_mem_nhdsWithin (s := ({1} : Set ℝ)ᶜ)] with x hx
    have hn : x ≠ 1 := hx
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  · rw [← klFun_one]
    exact continuous_klFun.continuousAt.continuousWithinAt
  · have h : ContinuousAt (fun x : ℝ => (x - 1) ^ 2) 1 := by fun_prop
    have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    simpa using ht
  · have h := (Real.hasDerivAt_log (x := 1) (by norm_num)).tendsto_slope
    simp only [inv_one] at h
    convert h.div_const 2 using 1
    ext x
    simp [slope_def_field, div_div, mul_comm]

private theorem klCoeff_mul_sq (q : ℝ) : klCoeff q * (q - 1) ^ 2 = klFun q := by
  by_cases h : q = 1
  · simp [h, klFun_one]
  · simp only [klCoeff, Function.update_of_ne h]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))

private theorem klFun_line_limit {q : ℝ → ℝ} {a : ℝ}
    (hq : q 0 = 1) (hd : HasDerivAt q a 0) :
    Tendsto (fun r => klFun (q r) / r ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (a ^ 2 / 2)) := by
  have h₁ : Tendsto (fun r => klCoeff (q r)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have hc : Tendsto q (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      rw [← hq]
      exact hd.continuousAt.continuousWithinAt
    have h : klCoeff 1 = 1 / 2 := by simp [klCoeff]
    rw [← h]
    exact continuousAt_klCoeff.tendsto.comp hc
  have h₂ : Tendsto (fun r => (q r - 1) / r) (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
    convert hd.tendsto_slope using 1
    ext r
    simp [slope_def_field, hq]
  have h := h₁.mul (h₂.pow 2)
  rw [show (1 / 2 : ℝ) * a ^ 2 = a ^ 2 / 2 by ring] at h
  refine h.congr fun r => ?_
  rw [div_pow, ← mul_div_assoc, klCoeff_mul_sq]

private theorem hasDerivAt_line {d : ℕ} (θ u : Point d) :
    HasDerivAt (fun r : ℝ => θ + r • u) u 0 := by
  change HasDerivAt ((fun _ : ℝ => θ) + fun r : ℝ => r • u) u 0
  simpa using (hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id (0 : ℝ)).smul_const u)

private theorem directional_deriv {d : ℕ} {f : Point d → ℝ} {θ : Point d}
    {L : Point d →L[ℝ] ℝ} (h : HasFDerivAt f L θ) (u : Point d) :
    HasDerivAt (fun r : ℝ => f (θ + r • u)) (L u) 0 :=
  h.comp_hasDerivAt_of_eq 0 (hasDerivAt_line θ u) (by simp)

private theorem local_increment_bound {d : ℕ} {f : Point d → ℝ} {θ : Point d}
    (hf : DifferentiableAt ℝ f θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r in 𝓝 (0 : ℝ),
      ∀ u : Point d, ‖u‖ ≤ 1 → ‖f (θ + r • u) - f θ‖ ≤ C * ‖r‖ := by
  obtain ⟨C, hC, h⟩ := hf.isBigO_sub.exists_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp h.bound
  refine ⟨C, hC, Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, ?_⟩⟩
  intro r hr u hu
  have hdist : ‖(θ + r • u) - θ‖ ≤ ‖r‖ := by
    rw [add_sub_cancel_left, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hu
  have hmem : θ + r • u ∈ Metric.ball θ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hr' : ‖r‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hr
    exact hdist.trans_lt hr'
  exact (hball _ hmem).trans (mul_le_mul_of_nonneg_left hdist hC.le)

private theorem ratio_bound {q r C : ℝ} (hq : 0 < q) (hC : 0 < C)
    (h : ‖q - 1‖ ≤ C * ‖r‖) : klFun q / r ^ 2 ≤ C ^ 2 := by
  by_cases hr : r = 0
  · simpa [hr] using sq_nonneg C
  have hs : (q - 1) ^ 2 ≤ C ^ 2 * r ^ 2 := by
    calc
      (q - 1) ^ 2 = ‖q - 1‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (C * ‖r‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h
      _ = C ^ 2 * r ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]
  exact (div_le_iff₀ (sq_pos_of_ne_zero hr)).2 ((klFun_le_sq hq).trans hs)

private theorem apply_eq_sum {d : ℕ} (L : Point d →L[ℝ] ℝ) (u : Point d) :
    L u = ∑ i, u i * L (Pi.single i 1) := by
  calc
    L u = L (∑ i, Pi.single i (u i)) := by rw [LinearMap.sum_single_apply]
    _ = ∑ i, u i * L (Pi.single i 1) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h : Pi.single i (u i) = u i • (Pi.single i 1 : Point d) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul]

private theorem trace_fisher {d m : ℕ} (p : Point d → Fin m → ℝ) (θ : Point d) :
    (fisher p θ).trace = ∑ x, p θ x * ∑ i, (logScore p θ x i) ^ 2 := by
  unfold Matrix.trace Matrix.diag fisher
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  simp only [pow_two, mul_assoc]

private theorem quadratic_fisher {d m : ℕ} (p : Point d → Fin m → ℝ) (θ u : Point d) :
    quadratic (fisher p θ) u =
      ∑ x, p θ x * (∑ i, u i * logScore p θ x i) ^ 2 := by
  calc
    quadratic (fisher p θ) u =
        ∑ i, ∑ j, ∑ x, u i * (p θ x * logScore p θ x i * logScore p θ x j) * u j := by
      simp only [quadratic, fisher, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x, ∑ i, ∑ j, u i * (p θ x * logScore p θ x i * logScore p θ x j) * u j := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
        (t := (Finset.univ : Finset (Fin m)))]
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

private theorem average_divergence {d m : ℕ} (p : Point d → Fin m → ℝ) (θ : Point d)
    (hp : ∀ θ x, 0 < p θ x) (hprob : ∀ θ, ∑ x, p θ x = 1)
    (hs : ∀ x, ContDiff ℝ 2 (fun θ => p θ x)) :
    Tendsto (fun r : ℝ => (∫ u, divergence p (θ + r • u) θ ∂sphereLaw d) / r ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((fisher p θ).trace / (2 * (d : ℝ)))) := by
  classical
  let a := p θ
  let q (x : Fin m) (v : Point d) := p v x / a x
  have ha (x : Fin m) : 0 < a x := hp θ x
  have hq (x : Fin m) (v : Point d) : 0 < q x v := div_pos (hp v x) (ha x)
  have hq₀ (x : Fin m) : q x θ = 1 := div_self (ha x).ne'
  have hc (x : Fin m) : Continuous (q x) := (hs x).continuous.div_const _
  have hd (x : Fin m) : DifferentiableAt ℝ (q x) θ := by
    have h : Differentiable ℝ (fun v : Point d => p v x) := (hs x).differentiable (by norm_num)
    change DifferentiableAt ℝ (fun v : Point d => p v x / a x) θ
    simpa only [div_eq_mul_inv] using (h θ).mul_const (a x)⁻¹
  let L (x : Fin m) := fderiv ℝ (q x) θ
  have hline (x : Fin m) (u : Point d) :
      HasDerivAt (fun r : ℝ => q x (θ + r • u)) (L x u) 0 :=
    directional_deriv (hd x).hasFDerivAt u
  have hscore (x : Fin m) (i : Fin d) : logScore p θ x i = L x (Pi.single i 1) := by
    have hn : q x (θ + (0 : ℝ) • Pi.single i 1) = 1 := by simp [hq₀]
    have hlog := (hline x (Pi.single i 1)).log (by rw [hn]; exact one_ne_zero)
    have hfun : (fun r : ℝ => Real.log (p (θ + r • Pi.single i 1) x)) =
        fun r : ℝ => Real.log (q x (θ + r • Pi.single i 1)) + Real.log (a x) := by
      ext r
      dsimp only [q]
      rw [Real.log_div (hp _ x).ne' (ha x).ne']
      ring
    rw [logScore, hfun]
    simpa only [hn, div_one] using (hlog.add_const (Real.log (a x))).deriv
  let F (r : ℝ) (u : Point d) := ∑ x, a x * (klFun (q x (θ + r • u)) / r ^ 2)
  have hF (r : ℝ) (u : Point d) :
      divergence p (θ + r • u) θ / r ^ 2 = F r u := by
    have hterm (x : Fin m) : a x * klFun (q x (θ + r • u)) =
        p (θ + r • u) x * Real.log (q x (θ + r • u)) + a x - p (θ + r • u) x := by
      have hmul : a x * q x (θ + r • u) = p (θ + r • u) x := by
        dsimp [q]
        field_simp [(ha x).ne']
      rw [klFun_apply, mul_sub, mul_add, ← mul_assoc, hmul, mul_one]
    simp only [F, ← mul_div_assoc, ← Finset.sum_div, hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hprob, show ∑ x, a x = 1 from hprob θ, add_sub_cancel_right]
    rfl
  have hlim (u : Point d) : Tendsto (fun r => F r u) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 / 2) * quadratic (fisher p θ) u)) := by
    have hsum : (∑ x, a x * ((L x u) ^ 2 / 2)) =
        (1 / 2) * quadratic (fisher p θ) u := by
      rw [quadratic_fisher, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [apply_eq_sum (L x) u]
      simp_rw [hscore]
      dsimp only [a]
      ring
    rw [← hsum]
    refine tendsto_finsetSum _ fun x _ => ?_
    have hzero : q x (θ + (0 : ℝ) • u) = 1 := by simp [hq₀]
    exact (klFun_line_limit hzero (hline x u)).const_mul _
  choose C hC hlocal using fun x => local_increment_bound (hd x)
  have hbound : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x u, ‖u‖ ≤ 1 →
      ‖q x (θ + r • u) - 1‖ ≤ C x * ‖r‖ := by
    apply eventually_all.mpr
    intro x
    simpa only [hq₀] using hlocal x
  have hint : Tendsto (fun r => ∫ u, F r u ∂sphereLaw d) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ u, (1 / 2) * quadratic (fisher p θ) u ∂sphereLaw d)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := sphereLaw d) (fun _ => ∑ x, a x * (C x) ^ 2) ?_ ?_ (integrable_const _) (.of_forall hlim)
    · exact .of_forall fun r => (show Measurable (F r) by
        dsimp only [F]
        have hmeas (x : Fin m) : Measurable (q x) := (hc x).measurable
        fun_prop).aestronglyMeasurable
    · filter_upwards [hbound.filter_mono nhdsWithin_le_nhds] with r hr
      filter_upwards [ae_norm_le (d := d)] with u hu
      have hnonneg (x : Fin m) : 0 ≤ a x * (klFun (q x (θ + r • u)) / r ^ 2) :=
        mul_nonneg (ha x).le (div_nonneg (klFun_nonneg (hq x _).le) (sq_nonneg _))
      dsimp only [F]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => hnonneg x)]
      exact Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ratio_bound (hq x _) (hC x) (hr x u hu)) (ha x).le
  rw [integral_const_mul, average_quadratic] at hint
  have heq : (fun r : ℝ => (∫ u, divergence p (θ + r • u) θ ∂sphereLaw d) / r ^ 2) =
      fun r => ∫ u, F r u ∂sphereLaw d := by
    ext r
    rw [← integral_div]
    simp_rw [hF]
  rw [heq]
  rw [← show (1 / 2 : ℝ) * ((fisher p θ).trace / (d : ℝ)) =
      (fisher p θ).trace / (2 * (d : ℝ)) by
    rw [div_mul_eq_div_div]
    ring]
  exact hint

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_344015.main := by
  constructor
  · intro d A _
    exact OMA.average_quadratic d A
  · intro d m p θ _ hp hprob hs
    exact ⟨OMA.trace_fisher p θ, OMA.average_divergence p θ hp hprob hs⟩
