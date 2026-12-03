import OMAStatements.S_mo_304943

/-!
The square-root cusp of wangtwo (https://mathoverflow.net/a/35372) gives the
obstruction for the first derivative. Taking a primitive and subtracting its
affine interpolant at the endpoints gives the required zero boundary values.
-/

open Set MeasureTheory OMA.S_mo_304943

private abbrev openInterval : Set ℝ := Ioo (-1) 1
private abbrev closedInterval : Set ℝ := Icc (-1) 1

private lemma endpoints_lt : (-1 : ℝ) < 1 := by norm_num

private lemma interval_closure : closure openInterval = closedInterval := closure_Ioo endpoints_lt.ne

private lemma uniqueDiff_interval : UniqueDiffOn ℝ closedInterval := uniqueDiffOn_Icc endpoints_lt

private lemma zero_mem_interval : 0 ∈ closedInterval := by
  constructor <;> norm_num

private lemma locallyHolder_id {s : Set ℝ} (hs : IsOpen s) :
    LocallyHolderSmooth 2 (1 / 2) s id := by
  refine ⟨contDiff_id.contDiffOn, fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, 0, le_rfl, ?_⟩⟩
  have second_zero (x : ℝ) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ 2 id s x = 0 := by
    rw [iteratedFDerivWithin_of_isOpen 2 hs hx]
    ext
    rw [iteratedFDeriv_two_apply]
    have h : fderiv ℝ (id : ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
      funext fun _ ↦ fderiv_id
    simp [h]
  intro y hy z hz
  simp [second_zero y hy.1, second_zero z hz.1]

private lemma regular_interval : RegularDomain 2 (1 / 2) openInterval := by
  refine ⟨isOpen_Ioo, isConnected_Ioo endpoints_lt, ?_⟩
  intro x hx
  rw [frontier_Ioo endpoints_lt, mem_insert_iff, mem_singleton_iff] at hx
  have id_ne_zero : ContinuousLinearMap.id ℝ ℝ ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h (1 : ℝ)
    norm_num at this
  rcases hx with rfl | rfl
  · refine ⟨OpenPartialHomeomorph.ofSet (Iio (1 : ℝ)) isOpen_Iio,
      -ContinuousLinearMap.id ℝ ℝ, endpoints_lt, neg_ne_zero.mpr id_ne_zero,
      locallyHolder_id isOpen_Iio, locallyHolder_id isOpen_Iio, ?_⟩
    intro y hy
    change y ∈ openInterval ↔ -y < -(-1 : ℝ)
    exact ⟨fun h ↦ neg_lt_neg h.1, fun h ↦ ⟨neg_lt_neg_iff.mp h, hy⟩⟩
  · refine ⟨OpenPartialHomeomorph.ofSet (Ioi (-1 : ℝ)) isOpen_Ioi,
      ContinuousLinearMap.id ℝ ℝ, endpoints_lt, id_ne_zero,
      locallyHolder_id isOpen_Ioi, locallyHolder_id isOpen_Ioi, ?_⟩
    intro y hy
    change y ∈ openInterval ↔ y < 1
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy, h⟩⟩

private noncomputable def boundarySlope : ℝ :=
  (∫ t in (-1 : ℝ)..1, Real.sqrt |t|) / 2

private noncomputable def cusp (x : ℝ) : ℝ :=
  (∫ t in (-1 : ℝ)..x, Real.sqrt |t|) - (x + 1) * boundarySlope

private lemma continuous_sqrt_abs : Continuous fun x : ℝ ↦ Real.sqrt |x| :=
  Real.continuous_sqrt.comp continuous_abs

private lemma hasDerivAt_cusp (x : ℝ) :
    HasDerivAt cusp (Real.sqrt |x| - boundarySlope) x := by
  have hi := intervalIntegral.integral_hasDerivAt_right
    (continuous_sqrt_abs.intervalIntegrable (-1) x)
    continuous_sqrt_abs.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_sqrt_abs.continuousAt
  have ha := ((hasDerivAt_id' x).add_const 1).mul_const boundarySlope
  simpa only [cusp, one_mul] using! hi.fun_sub ha

private lemma contDiff_cusp : ContDiff ℝ 1 cusp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_cusp x).differentiableAt, ?_⟩
  have h : deriv cusp = fun x ↦ Real.sqrt |x| - boundarySlope :=
    funext fun x ↦ (hasDerivAt_cusp x).deriv
  rw [h]
  exact continuous_sqrt_abs.sub continuous_const

private lemma cusp_jet_apply {x : ℝ} (hx : x ∈ closedInterval) :
    iteratedFDerivWithin ℝ 1 cusp closedInterval x (fun _ ↦ 1) = Real.sqrt |x| - boundarySlope := by
  rw [iteratedFDerivWithin_one_apply (uniqueDiff_interval x hx), fderivWithin_derivWithin]
  exact (hasDerivAt_cusp x).hasDerivWithinAt.derivWithin (uniqueDiff_interval x hx)

private lemma norm_eq_apply_ones
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ) :
    ‖A‖ = ‖A (fun _ ↦ 1)‖ :=
  ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) ℝ).symm.norm_map A).symm

private lemma sqrt_sub_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.abs_le_sqrt
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))]

private lemma boundaryZeroHolder_cusp : BoundaryZeroHolder 1 (1 / 2) openInterval cusp := by
  rw [BoundaryZeroHolder, interval_closure]
  refine ⟨contDiff_cusp.contDiffOn, ?_, ⟨1, zero_le_one, ?_⟩, ?_⟩
  · obtain ⟨C₀, h₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_cusp.continuous.continuousOn (s := closedInterval))
    obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_cusp.contDiffOn.continuousOn_iteratedFDerivWithin
        (m := 1) (by norm_num) uniqueDiff_interval)
    refine ⟨max C₀ C₁, (norm_nonneg _).trans ((h₀ 0 zero_mem_interval).trans
      (le_max_left _ _)), ?_⟩
    intro j hj x hx
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [norm_iteratedFDerivWithin_zero]
      exact (h₀ x hx).trans (le_max_left _ _)
    · exact (h₁ x hx).trans (le_max_right _ _)
  · intro x hx y hy
    simp only [norm_eq_apply_ones, sub_apply, cusp_jet_apply hx,
      cusp_jet_apply hy, sub_sub_sub_cancel_right, Real.norm_eq_abs, one_mul,
      ← Real.sqrt_eq_rpow, Real.dist_eq]
    exact (sqrt_sub_bound (abs_nonneg x) (abs_nonneg y)).trans
      (Real.sqrt_le_sqrt (abs_abs_sub_abs_le_abs_sub x y))
  · intro x hx
    rw [frontier_Ioo endpoints_lt, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp [cusp]
    · unfold cusp boundarySlope
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304943.main) := by
  intro h
  obtain ⟨g, hg, hclose⟩ := h ℝ 1 (1 / 2) openInterval (by norm_num) (by norm_num)
    regular_interval cusp boundaryZeroHolder_cusp (1 / 2) (by norm_num)
  have hgSmooth : ContDiffOn ℝ 2 g closedInterval := by
    simpa [interval_closure] using hg.1
  obtain ⟨C, hCnonneg, hC⟩ := hg.2.1
  rw [interval_closure] at hC hclose
  let F := iteratedFDerivWithin ℝ 1 cusp closedInterval
  let G := iteratedFDerivWithin ℝ 1 g closedInterval
  have hGdiff : DifferentiableOn ℝ G closedInterval :=
    hgSmooth.differentiableOn_iteratedFDerivWithin (by norm_num) uniqueDiff_interval
  have hGbound (x : ℝ) (hx : x ∈ closedInterval) : ‖fderivWithin ℝ G closedInterval x‖ ≤ C := by
    dsimp only [G]
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact hC 2 le_rfl x hx
  let t : ℝ := 1 / (2 * (C + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).2 (by linarith)
  have htMem : t ^ 2 ∈ closedInterval :=
    ⟨by linarith [sq_nonneg t], by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]⟩
  have hhalf : dist (t ^ 2) 0 ^ (1 / 2 : ℝ) = t := by
    rw [← Real.sqrt_eq_rpow, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le]
  have hFstep : ‖F (t ^ 2) - F 0‖ = t := by
    change ‖iteratedFDerivWithin ℝ 1 cusp closedInterval (t ^ 2) -
      iteratedFDerivWithin ℝ 1 cusp closedInterval 0‖ = t
    simp [norm_eq_apply_ones, cusp_jet_apply htMem, cusp_jet_apply zero_mem_interval,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.le, abs_of_nonneg ht.le]
  have hGstep : ‖G (t ^ 2) - G 0‖ ≤ C * t ^ 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using
      (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_fderivWithin_le
        hGdiff hGbound zero_mem_interval htMem
  have herror : ‖(F (t ^ 2) - G (t ^ 2)) - (F 0 - G 0)‖ ≤ (1 / 2 : ℝ) * t := by
    simpa only [hhalf] using hclose.2 (t ^ 2) htMem 0 zero_mem_interval
  have hineq : t ≤ (1 / 2 : ℝ) * t + C * t ^ 2 := calc
    t = ‖F (t ^ 2) - F 0‖ := hFstep.symm
    _ = ‖((F (t ^ 2) - G (t ^ 2)) - (F 0 - G 0)) + (G (t ^ 2) - G 0)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add herror hGstep)
  have hsmall : C * t < (1 / 2 : ℝ) := by
    dsimp [t]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  nlinarith only [hineq, mul_lt_mul_of_pos_right hsmall ht]
