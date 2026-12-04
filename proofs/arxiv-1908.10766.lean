import OMAStatements.S_arxiv_1908_10766

open OMA.S_arxiv_1908_10766
open Set MeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def radQ (x : Plane) : ℝ := ‖x‖ ^ 2

private noncomputable def radDQ (x : Plane) : Plane →L[ℝ] ℝ :=
  (2 * x.ofLp 0) • EuclideanSpace.proj 0 + (2 * x.ofLp 1) • EuclideanSpace.proj 1

private lemma radQ_coords (x : Plane) : radQ x = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [radQ, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma radQ_deriv (x : Plane) : HasFDerivAt radQ (radDQ x) x := by
  have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hd := (h₀.pow 2).add (h₁.pow 2)
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at hd
  change HasFDerivAt (fun y : Plane => y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) (radDQ x) x at hd
  rwa [show radQ = _ from funext radQ_coords]

private noncomputable def radA (ε q : ℝ) : ℝ := Real.sqrt (1 - ε / q)

private noncomputable def radB (ε q : ℝ) : ℝ := ε / (2 * radA ε q * q ^ 2)

private lemma radArg_pos {ε q : ℝ} (hq : 0 < q) (h : ε < q) :
    0 < 1 - ε / q := by
  rw [sub_pos, div_lt_iff₀ hq, one_mul]
  exact h

private lemma radA_deriv {ε q : ℝ} (hq : 0 < q) (h : ε < q) :
    HasDerivAt (radA ε) (radB ε q) q := by
  have hd : HasDerivAt (fun t : ℝ => ε / t) (-(ε / q ^ 2)) q := by
    have hh := (hasDerivAt_const q ε).div (hasDerivAt_id q) (ne_of_gt hq)
    change HasDerivAt (fun t : ℝ => ε / t) ((0 * q - ε * 1) / q ^ 2) q at hh
    simpa only [zero_mul, mul_one, zero_sub, neg_div] using hh
  have hs : HasDerivAt (fun t : ℝ => 1 - ε / t) (ε / q ^ 2) q := by
    have hh := (hasDerivAt_const q (1 : ℝ)).sub hd
    change HasDerivAt (fun t : ℝ => 1 - ε / t) (0 - -(ε / q ^ 2)) q at hh
    simpa only [zero_sub, neg_neg] using hh
  have hh := (Real.hasDerivAt_sqrt (ne_of_gt (radArg_pos hq h))).comp q hs
  change HasDerivAt (radA ε) ((1 / (2 * radA ε q)) * (ε / q ^ 2)) q at hh
  convert hh using 1
  unfold radB
  ring

private noncomputable def radD (ε : ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  radA ε (radQ x) • ContinuousLinearMap.id ℝ Plane +
    (radB ε (radQ x) • radDQ x).smulRight x

private lemma radA_eq (ε : ℝ) (x : Plane) (hq : 0 < radQ x) (h : ε < radQ x) :
    radA ε (radQ x) = Real.sqrt (‖x‖ ^ 2 - ε) / ‖x‖ := by
  have he : 1 - ε / radQ x = (radQ x - ε) / radQ x := by
    field_simp [ne_of_gt hq]
  rw [radA, he, Real.sqrt_div (sub_nonneg.mpr h.le), radQ, Real.sqrt_sq (norm_nonneg x)]

private lemma radD_deriv {ε : ℝ} {U : Set Plane}
    (hpos : ∀ x ∈ U, 0 < radQ x) (hgt : ∀ x ∈ U, ε < radQ x) {x : Plane} (hx : x ∈ U) :
    HasFDerivWithinAt (Φ ε) (radD ε x) U x := by
  have ha := (radA_deriv (hpos x hx) (hgt x hx)).comp_hasFDerivAt x (radQ_deriv x)
  have hf : HasFDerivAt (fun y : Plane => radA ε (radQ y) • y) (radD ε x) x :=
    ha.smul (ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  apply hf.hasFDerivWithinAt.congr
  · intro y hy
    rw [Φ, ← radA_eq ε y (hpos y hy) (hgt y hy)]
  · rw [Φ, ← radA_eq ε x (hpos x hx) (hgt x hx)]

private lemma radDet (a b : ℝ) (x : Plane) :
    (a • ContinuousLinearMap.id ℝ Plane + (b • radDQ x).smulRight x).det =
      a ^ 2 + 2 * a * b * radQ x := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : Plane →L[ℝ] Plane := a • ContinuousLinearMap.id ℝ Plane + (b • radDQ x).smulRight x
  have hmat (i j : Fin 2) : LinearMap.toMatrix B B L.toLinearMap i j =
      a * (if i = j then 1 else 0) +
        (b * ((2 * x.ofLp 0) * (if 0 = j then 1 else 0) +
              (2 * x.ofLp 1) * (if 1 = j then 1 else 0))) * x.ofLp i := by
    rw [LinearMap.toMatrix_apply]
    have hrepr (v : Plane) : (B.repr v) i = v.ofLp i := by
      simp [B, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    rw [hrepr]
    have hbasis : B j = EuclideanSpace.single j 1 := by
      simp [B, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [hbasis]
    change (L (EuclideanSpace.single j 1)).ofLp i = _
    have hsingle (k : Fin 2) : (EuclideanSpace.single j (1 : ℝ)).ofLp k =
        if k = j then 1 else 0 := PiLp.single_apply 2 ℝ j 1 k
    have hproj (k : Fin 2) : EuclideanSpace.proj k (EuclideanSpace.single j (1 : ℝ)) =
        if k = j then 1 else 0 := hsingle k
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply,
      radDQ, smul_eq_mul, hproj, hsingle]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two, hmat, hmat, hmat, hmat, radQ_coords]
  norm_num
  ring

private lemma radD_det {ε : ℝ} {x : Plane} (hq : 0 < radQ x) (h : ε < radQ x) :
    (radD ε x).det = 1 := by
  rw [radD, radDet]
  have hsq : radA ε (radQ x) ^ 2 = 1 - ε / radQ x :=
    Real.sq_sqrt (le_of_lt (radArg_pos hq h))
  have ha : radA ε (radQ x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (radArg_pos hq h))
  rw [hsq, radB]
  field_simp [ne_of_gt hq, ha]
  ring

private lemma radNorm {ε : ℝ} {x : Plane} (hx : 0 < ‖x‖) :
    ‖Φ ε x‖ = Real.sqrt (radQ x - ε) := by
  rw [Φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (Real.sqrt_nonneg _) hx.le), div_mul_cancel₀ _ (ne_of_gt hx)]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10766.main := by
  intro ε U hε hU hdisj
  have hr := Real.sqrt_pos.2 hε
  have hnorm (x : Plane) (hx : x ∈ U) : Real.sqrt ε < ‖x‖ := by
    by_contra! h
    have hc : x ∈ closure (Metric.ball (0 : Plane) (Real.sqrt ε)) := by
      rw [closure_ball _ (ne_of_gt hr), Metric.mem_closedBall, dist_zero_right]
      exact h
    obtain ⟨y, hyU, hyB⟩ := (mem_closure_iff.1 hc) U hU hx
    exact Set.disjoint_left.1 hdisj hyU hyB
  have hpos (x : Plane) (hx : x ∈ U) : 0 < radQ x :=
    pow_pos (hr.trans (hnorm x hx)) 2
  have hgt (x : Plane) (hx : x ∈ U) : ε < radQ x := by
    have hh := hnorm x hx
    have hs := Real.sq_sqrt hε.le
    have hn := mul_pos (sub_pos.mpr hh) (add_pos (hr.trans hh) hr)
    unfold radQ
    nlinarith
  have hinj : InjOn (Φ ε) U := by
    intro x hx y hy hxy
    have he := congrArg norm hxy
    rw [radNorm (hr.trans (hnorm x hx)), radNorm (hr.trans (hnorm y hy))] at he
    have hq : radQ x = radQ y := by
      have hh := congrArg (fun t : ℝ => t ^ 2) he
      simp only [Real.sq_sqrt (sub_nonneg.mpr (hgt x hx).le),
        Real.sq_sqrt (sub_nonneg.mpr (hgt y hy).le)] at hh
      linarith
    have hs : radA ε (radQ x) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (radArg_pos (hpos x hx) (hgt x hx)))
    have hh : radA ε (radQ x) • x = radA ε (radQ x) • y := by
      simpa only [Φ, ← radA_eq ε x (hpos x hx) (hgt x hx),
        ← radA_eq ε y (hpos y hy) (hgt y hy), ← hq] using hxy
    have hc := congrArg (fun z : Plane => (radA ε (radQ x))⁻¹ • z) hh
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using hc
  have hi := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Plane)
    hU.measurableSet (fun x hx => radD_deriv hpos hgt hx) hinj (fun _ => 1)
  have heq : (∫⁻ x in U, ENNReal.ofReal |(radD ε x).det| ∂volume) =
      ∫⁻ _ in U, (1 : ENNReal) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hU.measurableSet]
      with x hx
    simp [radD_det (hpos x hx) (hgt x hx)]
  simp only [mul_one] at hi
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using hi.trans heq
