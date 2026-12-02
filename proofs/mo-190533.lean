import OMAStatements.S_mo_190533

open OMA.S_mo_190533
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

noncomputable section

private lemma variance_coe {t : ℝ} (ht : 0 ≤ t) :
    (ouVariance t : ℝ) = (1 - Real.exp (-t) ^ 2) / 2 := by
  have hr : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold ouVariance
  exact Real.coe_toNNReal _ (by
    have hr' : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hr'])

private lemma variance_ne_zero {t : ℝ} (ht : 0 < t) : ouVariance t ≠ 0 := by
  have hr : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  intro h
  have h' := variance_coe ht.le
  rw [h, NNReal.coe_zero] at h'
  nlinarith [Real.exp_pos (-t), mul_pos (sub_pos.mpr hr) (Real.exp_pos (-t))]

private lemma ouLaw_zero (x : ℝ) : ouLaw x 0 = Measure.dirac x := by
  simp [ouLaw, ouVariance, contraction]

private lemma ouLaw_step (s t x : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouStep t (ouLaw x s) = ouLaw x (s + t) := by
  unfold ouStep ouLaw contraction
  rw [gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  · rw [neg_add, Real.exp_add]
    ring
  · apply NNReal.coe_injective
    push_cast
    rw [variance_coe hs, variance_coe ht, variance_coe (add_nonneg hs ht),
      neg_add, Real.exp_add]
    ring

private lemma ouInvariant_step (t : ℝ) (ht : 0 ≤ t) :
    ouStep t ouInvariant = ouInvariant := by
  unfold ouStep ouInvariant contraction
  rw [gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, mul_zero, add_zero]
  congr 1
  apply NNReal.coe_injective
  push_cast
  rw [variance_coe ht]
  ring

private lemma event_diff_le_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s : Set ℝ) : |μ.real s - ν.real s| ≤ 1 := by
  have hμ : μ.real s ≤ 1 := measureReal_le_one
  have hν : ν.real s ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := s)],
    by linarith [measureReal_nonneg (μ := ν) (s := s)]⟩

private lemma eventTV_le_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : eventTV μ ν ≤ 1 :=
  ciSup_le fun s => event_diff_le_one μ ν s.1

private lemma event_le_tv (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set ℝ} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ eventTV μ ν := by
  have hb : BddAbove (range fun a : {A : Set ℝ // MeasurableSet A} =>
      |μ.real a.1 - ν.real a.1|) :=
    ⟨1, Set.forall_mem_range.mpr fun a => event_diff_le_one μ ν a.1⟩
  exact le_ciSup hb ⟨s, hs⟩

private lemma eventTV_nonneg (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 ≤ eventTV μ ν :=
  (abs_nonneg _).trans (event_le_tv μ ν MeasurableSet.empty)

private lemma gaussian_event_real (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal m v).real s = ∫ x in s, gaussianPDFReal m v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m hv, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg m v)

private lemma density_sqrt_memLp (m : ℝ) (v : ℝ≥0) :
    MemLp (fun x => Real.sqrt (gaussianPDFReal m v x)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  simpa only [Real.sq_sqrt (gaussianPDFReal_nonneg m v _)] using integrable_gaussianPDFReal m v

private lemma gaussian_hellinger (m n : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    eventTV (gaussianReal m v) (gaussianReal n w) ≤
      Real.sqrt (1 - affinity (gaussianPDFReal m v) (gaussianPDFReal n w) ^ 2) := by
  let p := gaussianPDFReal m v
  let q := gaussianPDFReal n w
  let u := fun x => Real.sqrt (p x)
  let z := fun x => Real.sqrt (q x)
  let A := affinity p q
  let f := fun x => |u x - z x|
  let g := fun x => u x + z x
  have hp := integrable_gaussianPDFReal m v
  have hq := integrable_gaussianPDFReal n w
  change Integrable p at hp
  change Integrable q at hq
  have hpq : Integrable (fun x => p x + q x) := hp.add hq
  have hp₁ : ∫ x, p x = 1 := integral_gaussianPDFReal_eq_one m hv
  have hq₁ : ∫ x, q x = 1 := integral_gaussianPDFReal_eq_one n hw
  have hu : MemLp u 2 volume := density_sqrt_memLp m v
  have hz : MemLp z 2 volume := density_sqrt_memLp n w
  have ha : Integrable (fun x => u x * z x) := hu.integrable_mul hz
  have hf : MemLp f 2 volume := (hu.sub hz).abs
  have hg : MemLp g 2 volume := hu.add hz
  have hu₂ (x : ℝ) : u x ^ 2 = p x := Real.sq_sqrt (gaussianPDFReal_nonneg m v x)
  have hz₂ (x : ℝ) : z x ^ 2 = q x := Real.sq_sqrt (gaussianPDFReal_nonneg n w x)
  have hg₀ (x : ℝ) : 0 ≤ g x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hf₂ : ∫ x, f x ^ 2 = 2 - 2 * A := by
    calc
      _ = ∫ x, (p x + q x) - 2 * (u x * z x) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          simp only [f, sq_abs]
          nlinarith only [hu₂ x, hz₂ x]
      _ = _ := by
        rw [integral_sub hpq (ha.const_mul _), integral_add hp hq,
          integral_const_mul, hp₁, hq₁, one_add_one_eq_two]
        rfl
  have hg₂ : ∫ x, g x ^ 2 = 2 + 2 * A := by
    calc
      _ = ∫ x, (p x + q x) + 2 * (u x * z x) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          dsimp only [g]
          nlinarith only [hu₂ x, hz₂ x]
      _ = _ := by
        rw [integral_add hpq (ha.const_mul _), integral_add hp hq,
          integral_const_mul, hp₁, hq₁, one_add_one_eq_two]
        rfl
  have hfg (x : ℝ) : f x * g x = |p x - q x| := by
    rw [show f x = |u x - z x| from rfl, ← abs_of_nonneg (hg₀ x), ← abs_mul]
    congr 1
    dsimp only [g]
    nlinarith only [hu₂ x, hz₂ x]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℝ))
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff]) (f := f) (g := g)
    (ae_of_all _ fun x => abs_nonneg (u x - z x)) (ae_of_all _ hg₀)
    (by simpa using hf) (by simpa using hg)
  have hcs' : (∫ x, |p x - q x|) ≤ 2 * Real.sqrt (1 - A ^ 2) := by
    have hf₀ : 0 ≤ 2 - 2 * A := hf₂ ▸ integral_nonneg (fun _ => sq_nonneg _)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      calc
        Real.sqrt 4 = Real.sqrt ((2 : ℝ) ^ 2) := congrArg Real.sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
    simp only [Real.rpow_two, hfg, hf₂, hg₂] at hcs
    rw [← Real.sqrt_mul hf₀,
      show (2 - 2 * A) * (2 + 2 * A) = 4 * (1 - A ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at hcs
    exact hcs
  apply ciSup_le
  intro s
  change |(gaussianReal m v).real s.1 - (gaussianReal n w).real s.1| ≤ _
  rw [gaussian_event_real m hv, gaussian_event_real n hw, ← integral_sub hp.restrict hq.restrict]
  -- The signed density difference has integral zero, so complementary
  -- events give discrepancies of equal magnitude.
  let d := fun x => p x - q x
  have hd : Integrable d := hp.sub hq
  have hd₀ : ∫ x, d x = 0 := by rw [integral_sub hp hq, hp₁, hq₁, sub_self]
  have hc : (∫ x in s.1, d x) + (∫ x in s.1ᶜ, d x) = 0 :=
    (integral_add_compl s.2 hd).trans hd₀
  have h₁ : |∫ x in s.1, d x| ≤ ∫ x in s.1, |d x| :=
    abs_integral_le_integral_abs
  have h₂ : |∫ x in s.1ᶜ, d x| ≤ ∫ x in s.1ᶜ, |d x| :=
    abs_integral_le_integral_abs
  rw [show (∫ x in s.1ᶜ, d x) = -(∫ x in s.1, d x) by linarith, abs_neg] at h₂
  have h₃ : (∫ x in s.1, |d x|) + (∫ x in s.1ᶜ, |d x|) = ∫ x, |p x - q x| :=
    integral_add_compl s.2 hd.abs
  change |∫ x in s.1, d x| ≤ Real.sqrt (1 - A ^ 2)
  linarith

private lemma gaussian_affinity_sq (m n : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) :
    affinity (gaussianPDFReal m v) (gaussianPDFReal n w) ^ 2 =
      gaussianAffinitySquared m n v w := by
  let V : ℝ := v
  let W : ℝ := w
  let S := V + W
  have hV : 0 < V := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hW : 0 < W := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  have hS : 0 < S := add_pos hV hW
  -- Completing the square gives the mean and variance of the Gaussian
  -- proportional to the geometric mean of the two densities.
  let b := (W * m + V * n) / S
  let z : ℝ≥0 := ⟨2 * V * W / S, by positivity⟩
  let C := 2 * Real.sqrt (V * W) / S
  let D := -(m - n) ^ 2 / (4 * S)
  let K := Real.sqrt C * Real.exp D
  have hz : 0 < (z : ℝ) := by change 0 < 2 * V * W / S; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hπ := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (V * W) := Real.sqrt_pos.2 (mul_pos hV hW)
  have hz' : z ≠ 0 := NNReal.coe_pos.mp hz |>.ne'
  have hexp (x : ℝ) : -(x - m) ^ 2 / (2 * V) + -(x - n) ^ 2 / (2 * W) =
      2 * D + 2 * (-(x - b) ^ 2 / (2 * (z : ℝ))) := by
    change _ = 2 * (-(m - n) ^ 2 / (4 * S)) +
      2 * (-(x - (W * m + V * n) / S) ^ 2 / (2 * (2 * V * W / S)))
    field_simp [hS.ne', hV.ne', hW.ne']
    dsimp only [S]
    ring
  have hnorm : Real.sqrt (2 * Real.pi * V) * Real.sqrt (2 * Real.pi * W) =
      2 * Real.pi * Real.sqrt (V * W) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * V),
      show 2 * Real.pi * V * (2 * Real.pi * W) =
        (2 * Real.pi) ^ 2 * (V * W) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)]
  have hcoeff : (2 * Real.pi * Real.sqrt (V * W))⁻¹ = C * (2 * Real.pi * (z : ℝ))⁻¹ := by
    change _ = (2 * Real.sqrt (V * W) / S) * (2 * Real.pi * (2 * V * W / S))⁻¹
    field_simp [hπ.ne', hS.ne', hV.ne', hW.ne', hsqrt.ne']
    nlinarith only [Real.sq_sqrt (mul_nonneg hV.le hW.le)]
  have hexp₂ (a : ℝ) : Real.exp a ^ 2 = Real.exp (2 * a) := by
    simpa using (Real.exp_nat_mul a 2).symm
  have hK : K ^ 2 = C * Real.exp (2 * D) := by
    dsimp only [K]
    rw [mul_pow, Real.sq_sqrt hC, hexp₂]
  have hproduct (x : ℝ) :
      Real.sqrt (gaussianPDFReal m v x) * Real.sqrt (gaussianPDFReal n w x) =
        K * gaussianPDFReal b z x := by
    have hright : 0 ≤ K * gaussianPDFReal b z x :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) (Real.exp_pos D).le)
        (gaussianPDFReal_nonneg b z x)
    apply (sq_eq_sq₀ (by positivity) hright).mp
    rw [mul_pow, Real.sq_sqrt (gaussianPDFReal_nonneg m v x),
      Real.sq_sqrt (gaussianPDFReal_nonneg n w x), mul_pow K, hK]
    have hleft : gaussianPDFReal m v x * gaussianPDFReal n w x =
        (2 * Real.pi * Real.sqrt (V * W))⁻¹ *
          Real.exp (-(x - m) ^ 2 / (2 * V) + -(x - n) ^ 2 / (2 * W)) := by
      rw [Real.exp_add, ← hnorm, mul_inv_rev]
      unfold gaussianPDFReal
      change ((Real.sqrt (2 * Real.pi * V))⁻¹ * _) * ((Real.sqrt (2 * Real.pi * W))⁻¹ * _) = _
      ring
    rw [hleft, hexp x, hcoeff, Real.exp_add, gaussianPDFReal, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * (z : ℝ)), hexp₂]
    ring
  have hA : affinity (gaussianPDFReal m v) (gaussianPDFReal n w) = K := by
    unfold affinity
    simp_rw [hproduct]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one b hz', mul_one]
  rw [hA, hK]
  unfold gaussianAffinitySquared
  congr 2
  change 2 * (-(m - n) ^ 2 / (4 * S)) = -(m - n) ^ 2 / (2 * S)
  field_simp [hS.ne']
  ring

private lemma ou_affinity_bound (x t : ℝ) (ht : 0 < t) :
    Real.sqrt (1 - gaussianAffinitySquared (contraction t x) 0 (ouVariance t) (1 / 2)) ≤
      Real.exp (-t) * (|x| + Real.exp (-t)) := by
  let r := Real.exp (-t)
  let v : ℝ := ouVariance t
  let s := v + 1 / 2
  let c := 2 * Real.sqrt (v * (1 / 2)) / s
  let d := (1 / 2 - v) / s
  let k := (r * x) ^ 2 / (2 * s)
  have hr : 0 < r := Real.exp_pos _
  have hv : 0 ≤ v := NNReal.coe_nonneg _
  have hs₀ : 1 / 2 ≤ s := by dsimp only [s]; linarith
  have hs : 0 < s := by linarith
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  -- One minus the squared prefactor equals the squared relative
  -- difference of the two variances.
  have hrel : c ^ 2 + d ^ 2 = 1 := by
    dsimp only [c, d]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ v * (1 / 2)),
      ← add_div]
    apply (div_eq_iff (pow_ne_zero _ hs.ne')).2
    dsimp only [s]
    ring
  have hc₁ : c ≤ 1 := (sq_le_sq₀ hc zero_le_one).1 (by nlinarith only [hrel, sq_nonneg d])
  have hd_eq : 1 / 2 - v = r ^ 2 / 2 := by
    change 1 / 2 - (ouVariance t : ℝ) = r ^ 2 / 2
    rw [variance_coe ht.le]
    dsimp only [r]
    ring
  have hd : 0 ≤ d := by
    dsimp only [d]
    rw [hd_eq]
    positivity
  have hd_le : d ≤ r ^ 2 := by
    apply (div_le_iff₀ hs).2
    rw [hd_eq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₀) (sq_nonneg r)]
  have hfirst : 1 - c ≤ r ^ 4 := calc
    1 - c ≤ 1 - c ^ 2 := by nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]
    _ = d ^ 2 := by linarith only [hrel]
    _ ≤ (r ^ 2) ^ 2 := (sq_le_sq₀ hd (sq_nonneg r)).2 hd_le
    _ = r ^ 4 := by ring
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hkle : k ≤ (r * x) ^ 2 := div_le_self (sq_nonneg _) (by linarith)
  have hexp : 0 ≤ 1 - Real.exp (-k) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk))
  have hsecond : c * (1 - Real.exp (-k)) ≤ (r * x) ^ 2 := calc
    _ ≤ 1 * (1 - Real.exp (-k)) := mul_le_mul_of_nonneg_right hc₁ hexp
    _ ≤ k := by linarith [Real.add_one_le_exp (-k)]
    _ ≤ _ := hkle
  have hbound : 1 - c * Real.exp (-k) ≤ (r * (|x| + r)) ^ 2 := calc
    _ = (1 - c) + c * (1 - Real.exp (-k)) := by ring
    _ ≤ r ^ 4 + (r * x) ^ 2 := add_le_add hfirst hsecond
    _ ≤ _ := by
      have hcross : 0 ≤ 2 * r ^ 3 * |x| := by positivity
      have hx : (r * x) ^ 2 = r ^ 2 * |x| ^ 2 := by rw [mul_pow, sq_abs]
      rw [hx]
      nlinarith only [hcross]
  have ha : gaussianAffinitySquared (contraction t x) 0 (ouVariance t) (1 / 2) =
      c * Real.exp (-k) := by
    unfold gaussianAffinitySquared contraction
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, neg_div]
    rfl
  rw [ha]
  exact Real.sqrt_le_iff.2 ⟨by positivity, hbound⟩

private lemma ou_tv_bound (x t : ℝ) (ht : 0 < t) :
    eventTV (ouLaw x t) ouInvariant ≤ Real.exp (-t) * (|x| + Real.exp (-t)) := by
  unfold ouLaw ouInvariant
  have hv := variance_ne_zero ht
  have hw : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have h := gaussian_hellinger (contraction t x) 0 hv hw
  rw [gaussian_affinity_sq _ _ hv hw] at h
  exact h.trans (ou_affinity_bound x t ht)

private lemma ou_tv_tendsto (x : ℝ) :
    Tendsto (fun t : ℝ => eventTV (ouLaw x t) ouInvariant) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have hbound : Tendsto (fun t : ℝ => Real.exp (-t) * (|x| + Real.exp (-t))) atTop (𝓝 0) := by
    simpa using h.mul (tendsto_const_nhds (x := |x|) |>.add h)
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ hbound
  · unfold ouLaw ouInvariant
    exact eventTV_nonneg _ _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ou_tv_bound x t ht

private lemma prob_Iic_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun R : ℝ => μ.real (Iic R)) atTop (𝓝 1) := by
  have h := tendsto_measure_Iic_atTop μ
  rw [measure_univ] at h
  simpa only [measureReal_def, ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h

private lemma prob_Iic_atBot (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun R : ℝ => μ.real (Iic R)) atBot (𝓝 0) := by
  have he : (⋂ r : ℝ, Iic r) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have h : x ≤ x - 1 := mem_iInter.1 hx (x - 1)
    linarith
  have h := tendsto_measure_iInter_atBot (μ := μ) (s := fun r : ℝ => Iic r)
    (fun _ => measurableSet_Iic.nullMeasurableSet) monotone_Iic ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at h
  simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private lemma ou_tv_sup (t : ℝ) :
    (⨆ x : ℝ, eventTV (ouLaw x t) ouInvariant) = 1 := by
  unfold ouLaw ouInvariant
  let μ := gaussianReal 0 (ouVariance t)
  let ν := gaussianReal 0 (1 / 2)
  let f := fun x => eventTV (gaussianReal (contraction t x) (ouVariance t)) ν
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hf (x : ℝ) : f x ≤ 1 := eventTV_le_one _ _
  change (⨆ x, f x) = 1
  refine le_antisymm (ciSup_le hf) ?_
  have hν : Tendsto (fun R : ℝ => ν.real (Iic (-R))) atTop (𝓝 0) :=
    (prob_Iic_atBot ν).comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun R : ℝ => μ.real (Iic R) - ν.real (Iic (-R))) atTop (𝓝 1) := by
    simpa only [sub_zero] using (prob_Iic_atTop μ).sub hν
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun R => ?_
  -- Translating the mean to -2R sends Iic R to Iic (-R).
  let x := (-2 * R) / Real.exp (-t)
  have hmean : contraction t x = -2 * R := by
    dsimp only [contraction, x]
    field_simp [Real.exp_ne_zero]
  have hmap : μ.map (fun y : ℝ => y + (-2 * R)) =
      gaussianReal (contraction t x) (ouVariance t) := by
    dsimp only [μ]
    rw [gaussianReal_map_add_const, zero_add, hmean]
  have hpre : (fun y : ℝ => y + (-2 * R)) ⁻¹' Iic (-R) = Iic R := by
    ext y
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro hy <;> linarith
  have hreal : (gaussianReal (contraction t x) (ouVariance t)).real (Iic (-R)) =
      μ.real (Iic R) := by
    rw [← hmap, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre]
    rfl
  calc
    _ = (gaussianReal (contraction t x) (ouVariance t)).real (Iic (-R)) -
          ν.real (Iic (-R)) := by rw [hreal]
    _ ≤ f x := (le_abs_self _).trans (event_le_tv _ _ measurableSet_Iic)
    _ ≤ _ := le_ciSup ⟨1, Set.forall_mem_range.mpr hf⟩ x

private lemma contraction_measurable (t : ℝ) : Measurable (contraction t) := by
  unfold contraction
  fun_prop

private lemma contraction_deriv (t x : ℝ) :
    HasDerivAt (fun s => contraction s x) (-contraction t x) t := by
  simpa [contraction, neg_mul, mul_comm] using ((hasDerivAt_id t).neg.exp.mul_const x)

private lemma contraction_invariant (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.map (contraction 1) = μ ↔ μ = Measure.dirac 0 := by
  constructor
  · intro hm
    -- The invariant measure preserves the integral of a bounded function
    -- that strictly increases under contraction at every nonzero point.
    let f := fun x : ℝ => Real.exp (-|x|)
    let g := f ∘ contraction 1
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have hg : Continuous g := by dsimp only [g, f, Function.comp_def, contraction]; fun_prop
    have hbound (x : ℝ) : ‖f x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have hfi : Integrable f μ :=
      (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hbound)
    have hgi : Integrable g μ :=
      (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
        (ae_of_all _ fun x => hbound (contraction 1 x))
    have hr : Real.exp (-(1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hle (x : ℝ) : f x ≤ g x := by
      dsimp only [f, g, Function.comp_apply, contraction]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (abs_nonneg _) hr.le))
    have hint : ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
      change _ = ∫ x, f (contraction 1 x) ∂μ
      rw [← integral_map (contraction_measurable 1).aemeasurable
        hf.measurable.aestronglyMeasurable, hm]
    have heq := (integral_eq_iff_of_ae_le hfi hgi (ae_of_all _ hle)).mp hint
    have hx : (fun x : ℝ => x) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [heq] with x h
      by_contra hn
      dsimp only [f, g, Function.comp_apply, contraction] at h
      rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h
      have hlt : Real.exp (-(1 : ℝ)) * |x| < |x| :=
        mul_lt_of_lt_one_left (abs_pos.mpr hn) hr
      exact (Real.exp_lt_exp.mpr (neg_lt_neg hlt)).ne h
    calc
      μ = μ.map (fun x => x) := Measure.map_id'.symm
      _ = μ.map (fun _ => 0) := Measure.map_congr hx
      _ = Measure.dirac 0 := by rw [Measure.map_const, measure_univ, one_smul]
  · rintro rfl
    rw [Measure.map_dirac' (contraction_measurable 1)]
    simp [contraction]

private lemma contraction_tv (x : ℝ) (hx : x ≠ 0) (t : ℝ) :
    eventTV ((Measure.dirac x).map (contraction t)) (Measure.dirac 0) = 1 := by
  rw [Measure.map_dirac' (contraction_measurable t)]
  apply le_antisymm (eventTV_le_one _ _)
  have hne : contraction t x ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hx
  have h := event_le_tv (Measure.dirac (contraction t x)) (Measure.dirac (0 : ℝ))
    (measurableSet_singleton (0 : ℝ))
  simpa [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), hne] using h

theorem OMA.solution : type_of% @OMA.S_mo_190533.main := by
  refine ⟨ouLaw_zero, ouLaw_step, ouInvariant_step, ?_, ou_tv_bound, ou_tv_tendsto,
    fun t _ => ou_tv_sup t, contraction_deriv, contraction_invariant,
    fun x hx t _ => contraction_tv x hx t⟩
  intro m n v w hv hw
  have h := gaussian_affinity_sq m n hv hw
  exact ⟨h, h ▸ gaussian_hellinger m n hv hw⟩
