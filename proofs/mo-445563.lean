import OMAStatements.S_mo_445563

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace unitInterval Manifold ENNReal

namespace OMA.Mo445563

open OMA.S_mo_445563

private lemma stationary_min {N E : Type*} [TopologicalSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : OpenPartialHomeomorph N E) (f : N → ℝ) {z : E} (hz : z ∈ c.target)
    (hp : ConvexPaths c f (c.symm z))
    (hd : DifferentiableAt ℝ (f ∘ c.symm) z)
    (hs : fderiv ℝ (f ∘ c.symm) z = 0) : ∀ y, f (c.symm z) ≤ f y := by
  intro y
  obtain ⟨g, h0, h1, hcont, hg, hconv⟩ := hp y
  have hc0 : (c ∘ g) 0 = z := by simp [h0, c.right_inv hz]
  have hco : ∀ᶠ t in 𝓝 0, g t ∈ c.source := by
    exact hcont (c.open_source.mem_nhds (h0 ▸ c.map_target hz))
  have heq : f ∘ g =ᶠ[𝓝 0] (f ∘ c.symm) ∘ (c ∘ g) := by
    filter_upwards [hco] with t ht
    simp [Function.comp_def, c.left_inv ht]
  have hd0 : HasFDerivAt (f ∘ c.symm) (0 : E →L[ℝ] ℝ) ((c ∘ g) 0) := by
    rw [hc0, ← hs]
    exact hd.hasFDerivAt
  have hder : HasDerivAt (f ∘ g) 0 0 := by
    have hh := (hd0.comp 0 hg.hasFDerivAt).congr_of_eventuallyEq heq
    simpa using hh.hasDerivAt
  have hle := hconv.le_slope_of_hasDerivAt
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one hder
  simpa [slope_def_field, Function.comp_def, h0, h1, sub_nonneg] using hle

private lemma chart_solution
    {P E M N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace P M] [TopologicalSpace N] [ChartedSpace E N]
    (F : M → N → ℝ) (best : M → N) (a : M)
    (hbest : ∀ b x, (∀ y, F b x ≤ F b y) ↔ x = best b)
    (hpath : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      ConvexPaths (chartAt E (best a)) (F ((chartAt P a).symm b)) ((chartAt E (best a)).symm z))
    (hsmooth : ∀ b ∈ (chartAt P a).target, ∀ z ∈ (chartAt E (best a)).target,
      DifferentiableAt ℝ (F ((chartAt P a).symm b) ∘ (chartAt E (best a)).symm) z)
    (hf : ContDiffAt ℝ 2
      (fun v : P × E => F ((chartAt P a).symm v.1) ((chartAt E (best a)).symm v.2))
      (chartAt P a a, chartAt E (best a) (best a)))
    (J : P × E →L[ℝ] (E →L[ℝ] ℝ))
    (hJ : J = fderiv ℝ (station (chartAt P a) (chartAt E (best a)) F)
      (chartAt P a a, chartAt E (best a) (best a)))
    (hinv : (J ∘L .inr ℝ P E).IsInvertible) :
    HasMFDerivAt 𝓘(ℝ,P) 𝓘(ℝ,E) best a
      (-(J ∘L .inr ℝ P E).inverse ∘L (J ∘L .inl ℝ P E)) := by
  let p := chartAt P a
  let c := chartAt E (best a)
  let u := (p a, c (best a))
  have hp : u.1 ∈ p.target := mem_chart_target P a
  have hc : u.2 ∈ c.target := mem_chart_target E (best a)
  have hpa : p.symm u.1 = a := p.left_inv (mem_chart_source P a)
  have hca : c.symm u.2 = best a := c.left_inv (mem_chart_source E (best a))
  have hmin : IsLocalMin (F (p.symm u.1) ∘ c.symm) u.2 := by
    apply Filter.Eventually.of_forall
    intro z
    simpa only [Function.comp_apply, hpa, hca] using
      (hbest a (best a)).mpr rfl (c.symm z)
  have hzero : station p c F u = 0 := hmin.fderiv_eq_zero
  have hf' : ContDiffAt ℝ 2
      (Function.uncurry (fun (v : P × E) z => F (p.symm v.1) (c.symm z))) (u, u.2) := by
    exact hf.comp (u, u.2) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ 1 (station p c F) u :=
    hf'.fderiv contDiff_snd.contDiffAt (by norm_num)
  have hd : HasStrictFDerivAt (station p c F) J u := by
    rw [hJ]
    exact hs.hasStrictFDerivAt one_ne_zero
  let k := hd.implicitFunctionOfProdDomain hinv
  have hk := hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hku : k u.1 = u.2 :=
    tendsto_nhds_unique hk.continuousAt (hd.tendsto_implicitFunctionOfProdDomain hinv)
  have hkt : ∀ᶠ b in 𝓝 u.1, k b ∈ c.target := by
    apply hk.continuousAt
    rw [show hd.implicitFunctionOfProdDomain hinv u.1 = u.2 from hku]
    exact c.open_target.mem_nhds hc
  have hmatch : (fun b => best (p.symm b)) =ᶠ[𝓝 u.1] fun b => c.symm (k b) := by
    filter_upwards [p.open_target.mem_nhds hp, hkt,
      hd.eventually_apply_implicitFunctionOfProdDomain hinv] with b hb hz hs0
    exact ((hbest (p.symm b) (c.symm (k b))).mp
      (stationary_min c _ hz (hpath b hb (k b) hz) (hsmooth b hb (k b) hz)
        (hs0.trans hzero))).symm
  have hchart : (fun b => c (best (p.symm b))) =ᶠ[𝓝 u.1] k := by
    filter_upwards [hmatch, hkt] with b hb hz
    rw [hb, c.right_inv hz]
  have hcon : ContinuousAt (fun b => c.symm (k b)) u.1 := by
    apply ContinuousAt.comp _ hk.continuousAt
    rw [show hd.implicitFunctionOfProdDomain hinv u.1 = u.2 from hku]
    exact c.continuousAt_symm hc
  have hcon' := hcon.congr hmatch.symm
  have hbestcont : ContinuousAt best a := by
    have hcomp : ContinuousAt (fun m : M => best (p.symm (p m))) a :=
      ContinuousAt.comp (f := (p : M → P)) (x := a) hcon'
        (p.continuousAt (mem_chart_source P a))
    exact hcomp.congr ((p.eventually_left_inverse (mem_chart_source P a)).mono
      fun x hx => congrArg best hx)
  refine ⟨hbestcont, ?_⟩
  have hder : HasFDerivAt (fun b => c (best (p.symm b)))
      (-(J ∘L .inr ℝ P E).inverse ∘L (J ∘L .inl ℝ P E)) u.1 := by
    exact hk.hasFDerivAt.congr_of_eventuallyEq hchart
  exact hder.hasFDerivWithinAt

private lemma evaluation_deriv
    {V D H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v : V} {G : V → D →L[ℝ] H} {G' : V →L[ℝ] (D →L[ℝ] H)}
    {s : V → D} {J : V →L[ℝ] D}
    (hG : HasStrictFDerivAt G G' v) (hJ : HasStrictFDerivAt s J v) (hzero : s v = 0) :
    HasStrictFDerivAt (fun w => G w (s w)) ((G v).comp J) v := by
  simpa [hzero] using hG.clm_apply hJ

private lemma coercive_invertible
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] (H →L[ℝ] ℝ)) (hB : IsCoercive B) : B.IsInvertible := by
  refine ⟨hB.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv, ?_⟩
  ext x y
  exact hB.continuousLinearEquivOfBilin_apply x y

private lemma max_sq_deriv (x : ℝ) :
    HasDerivAt (fun z : ℝ => (max z 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with z (hz : z < 0)
    simp [max_eq_right hz.le]
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun z : ℝ => max z 0) := continuous_id.max continuous_const
    have ht : Tendsto (fun z : ℝ => max z 0) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h' : Tendsto (fun z : ℝ => max z 0) (𝓝 0) (𝓝 (max 0 0)) := hc.continuousAt
      simpa only [max_self] using h'.mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    by_cases hz' : z ≤ 0
    · simp [max_eq_right hz']
    · simp [max_eq_left (le_of_not_ge hz'), sq, hz]
  · rw [max_eq_left hx.le]
    have hp : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with z (hz : 0 < z)
    simp [max_eq_left hz.le]

private lemma max_sq_smooth : ContDiff ℝ 1 (fun z : ℝ => (max z 0)^2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (max_sq_deriv x).differentiableAt, ?_⟩
  have he : deriv (fun z : ℝ => (max z 0)^2) = fun z => 2 * max z 0 :=
    funext fun z => (max_sq_deriv z).deriv
  rw [he]
  exact continuous_const.mul (continuous_id.max continuous_const)

private lemma max_sq_convex : ConvexOn ℝ univ (fun z : ℝ => (max z 0)^2) := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (max_sq_deriv x).differentiableAt)
  intro x y hxy
  rw [(max_sq_deriv x).deriv, (max_sq_deriv y).deriv]
  exact mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) (by norm_num)

private lemma energy_gap (t x : ℝ) :
    energy t (shift t) + (x - shift t)^2 / 2 ≤ energy t x := by
  by_cases ht : t ≤ 0
  · simp only [shift, if_pos ht, energy, max_eq_right ht, zero_pow (by decide : 2 ≠ 0)]
    nlinarith [sq_nonneg (max x 0)]
  · have hs : 0 ≤ t / 2 := by linarith
    simp only [shift, if_neg ht, energy, max_eq_left hs]
    by_cases hx : x ≤ 0
    · rw [max_eq_right hx]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt (lt_of_not_ge ht)) hx]
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hx))]
      nlinarith [sq_nonneg (x - t / 2)]

private lemma energy_min (t x : ℝ) : (∀ y, energy t x ≤ energy t y) ↔ x = shift t := by
  constructor
  · intro h
    have hg := energy_gap t x
    have h0 := h (shift t)
    have hsq : (x - shift t)^2 = 0 := by nlinarith [sq_nonneg (x - shift t)]
    by_contra hn
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)).ne' hsq
  · rintro rfl y
    linarith [energy_gap t y, sq_nonneg (y - shift t)]

private lemma incompatible_limits {f : ℝ → ℝ} {v : ℝ}
    (hl : f =ᶠ[𝓝[<] (0 : ℝ)] fun _ => 1)
    (hr : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 1 / 2)
    (h : Tendsto f (𝓝[≠] 0) (𝓝 v)) : False := by
  have hleft : v = 1 := tendsto_nhds_unique (h.mono_left (nhdsLT_le_nhdsNE 0))
    (tendsto_const_nhds.congr' hl.symm)
  have hright : v = 1 / 2 := tendsto_nhds_unique (h.mono_left (nhdsGT_le_nhdsNE 0))
    (tendsto_const_nhds.congr' hr.symm)
  linarith

private lemma shift_nondiff : ¬ DifferentiableAt ℝ shift 0 := by
  intro h
  have hd := h.hasDerivAt.tendsto_slope_zero
  apply incompatible_limits _ _ hd
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    simp [shift, hx.le, hx.ne]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [shift, hx.not_ge]
    field_simp

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_combo (x y : H) (a b : ℝ) (hab : a + b = 1) :
    ‖a • x + b • y‖^2 = a * ‖x‖^2 + b * ‖y‖^2 - a * b * ‖x - y‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  rw [show b = 1 - a by linarith]
  ring

private lemma loss_smooth (u e : H) :
    ContDiff ℝ 1 (fun w : ℝ × H => loss u e w.1 w.2) := by
  have hd : ContDiff ℝ 1 (fun w : ℝ × H => w.2 - u) :=
    contDiff_snd.sub contDiff_const
  have hm : ContDiff ℝ 1 (fun w : ℝ × H => meanShift u e w.2) :=
    contDiff_const.inner ℝ hd
  exact (((hd.norm_sq ℝ).add (max_sq_smooth.comp hm)).div_const _).sub
    (contDiff_fst.mul hm)

private lemma loss_strong (u e : H) (t : ℝ) {S : Set H} (hS : Convex ℝ S) :
    StrongConvexOn S 1 (loss u e t) := by
  refine ⟨hS, ?_⟩
  intro x hx y hy a b ha hb hab
  have hsub : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    symm
    calc
      a • (x - u) + b • (y - u) = a • x + b • y - (a • u + b • u) := by
        rw [smul_sub, smul_sub]
        abel
      _ = a • x + b • y - u := by rw [← add_smul, hab, one_smul]
  have hnorm := norm_combo (x - u) (y - u) a b hab
  rw [← hsub, sub_sub_sub_cancel_right] at hnorm
  have hm : meanShift u e (a • x + b • y) =
      a * meanShift u e x + b * meanShift u e y := by
    simp [meanShift, hsub, inner_add_right, real_inner_smul_right]
  have hcv := max_sq_convex.2 (mem_univ (meanShift u e x)) (mem_univ (meanShift u e y)) ha hb hab
  simp only [smul_eq_mul] at hcv
  change loss u e t (a • x + b • y) ≤
    a * loss u e t x + b * loss u e t y - a * b * (1 / 2 * ‖x - y‖^2)
  simp only [loss, hm, hnorm]
  linarith

private lemma geodesic_point (x y z : H) (r : ℝ)
    (hx : dist z x = r * dist y x) (hy : dist z y = (1 - r) * dist y x) :
    z = (1 - r) • x + r • y := by
  have he : (1 - r) • (z - x) + r • (z - y) = z - ((1 - r) • x + r • y) := by
    module
  have h := norm_combo (z - x) (z - y) (1 - r) r (by ring)
  rw [he, sub_sub_sub_cancel_left] at h
  simp only [dist_eq_norm] at hx hy
  rw [hx, hy] at h
  have hn : ‖z - ((1 - r) • x + r • y)‖ = 0 := by
    have hsq : ‖z - ((1 - r) • x + r • y)‖ ^ 2 = 0 := h.trans (by ring)
    by_contra hn
    exact (sq_pos_of_ne_zero hn).ne' hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma loss_as_energy (u e x : H) (he : ‖e‖ = 1) (t : ℝ) :
    loss u e t x = energy t (meanShift u e x) +
      ‖x - u - meanShift u e x • e‖^2 / 2 := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e (x - u),
    norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  unfold loss energy meanShift
  ring

private lemma loss_gap (u e x : H) (he : ‖e‖ = 1) (t : ℝ) :
    loss u e t (u + shift t • e) + ‖x - (u + shift t • e)‖^2 / 2 ≤ loss u e t x := by
  let m := meanShift u e x
  let s := shift t
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hopt : meanShift u e (u + s • e) = s := by
    simp [meanShift, real_inner_smul_right, he]
  have hdist : ‖x - (u + s • e)‖^2 = ‖x - u - m • e‖^2 + (m - s)^2 := by
    rw [show x - (u + s • e) = (x - u - m • e) + (m - s) • e by module,
      norm_add_sq_real, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      real_inner_comm e (x - u), hee, norm_smul, he, Real.norm_eq_abs]
    simp only [mul_one, sq_abs]
    have hm : ⟪e, x - u⟫_ℝ = m := rfl
    rw [hm]
    ring
  change loss u e t (u + s • e) + _ ≤ _
  rw [hdist, loss_as_energy u e (u + s • e) he, hopt, loss_as_energy u e x he]
  have hzero : (u + s • e) - u - s • e = 0 := by abel
  rw [hzero, norm_zero]
  linarith [energy_gap t m]

end Hilbert

private lemma loss_real (t x : ℝ) : loss (0 : ℝ) (1 : ℝ) t x = energy t x := by
  simp [loss, meanShift, energy, Real.norm_eq_abs, sq_abs]

private lemma energy_smooth : ContDiff ℝ 1 (fun w : ℝ × ℝ => energy w.1 w.2) := by
  simpa only [loss_real] using loss_smooth (0 : ℝ) (1 : ℝ)

private lemma energy_strong (t : ℝ) : StrongConvexOn univ 1 (energy t) := by
  have he : loss (0 : ℝ) (1 : ℝ) t = energy t := funext (loss_real t)
  rw [← he]
  exact loss_strong 0 1 t convex_univ

private lemma quantile_convex : Convex ℝ quantiles := by
  intro x hx y hy a b ha hb _
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨g, hg, hgy⟩ := hy
  refine ⟨fun z => a * f z + b * g z, ?_, ?_⟩
  · intro v hv w hw hvw
    exact add_le_add (mul_le_mul_of_nonneg_left (hf hv hw hvw) ha)
      (mul_le_mul_of_nonneg_left (hg hv hw hvw) hb)
  · filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y,
      hfx, hgy] with z h1 h2 h3 h4 h5
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h3, h4, h5] using h1

private lemma oneQ_norm : ‖oneQ‖ = 1 := by
  have huniv : (volume : Measure I) univ = 1 := by simp
  have h := Lp.norm_const' (2 : ℝ≥0∞) (volume : Measure I) (1 : ℝ) (by norm_num) (by norm_num)
  simpa [oneQ, Measure.real, huniv] using h

private lemma optimal_density (t : ℝ) : optimal t ∈ densityQuantiles := by
  have hu : (uniformQ : I → ℝ) =ᵐ[volume] fun z => (z : ℝ) := MemLp.coeFn_toLp _
  have ho : (oneQ : I → ℝ) =ᵐ[volume] fun _ => 1 := Lp.coeFn_const _ _ _
  have ht : (optimal t : I → ℝ) =ᵐ[volume] fun z => (z : ℝ) + shift t := by
    unfold optimal
    filter_upwards [Lp.coeFn_add uniformQ (shift t • oneQ), Lp.coeFn_smul (shift t) oneQ,
      hu, ho] with z h1 h2 h3 h4
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, h3, h4, mul_one] using h1
  refine ⟨⟨_, ?_, ht⟩, ?_⟩
  · intro x hx y hy hxy
    exact add_le_add_left (show (x : ℝ) ≤ (y : ℝ) from hxy) _
  · let f : ℝ → ℝ := fun x => x + shift t
    have hm : MeasurePreserving f volume volume := measurePreserving_add_right volume (shift t)
    have hcomp : (fun z : I => (z : ℝ) + shift t) = f ∘ Subtype.val := rfl
    rw [law, Measure.map_congr ht, hcomp, ← Measure.map_map hm.measurable measurable_subtype_coe,
      measurableSet_Icc.map_coe_volume]
    calc
      _ ≪ Measure.map f (volume : Measure ℝ) :=
        Measure.restrict_le_self.absolutelyContinuous.map hm.measurable
      _ = volume := hm.map_eq

private lemma optimal_min (t : ℝ) (x : QuantileSpace) :
    (∀ y ∈ densityQuantiles, loss uniformQ oneQ t x ≤ loss uniformQ oneQ t y) ↔
      x = optimal t := by
  constructor
  · intro h
    have hh := h (optimal t) (optimal_density t)
    have hg : loss uniformQ oneQ t (optimal t) + ‖x - optimal t‖^2 / 2 ≤
        loss uniformQ oneQ t x := loss_gap uniformQ oneQ x oneQ_norm t
    by_contra hn
    have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    linarith
  · rintro rfl y _
    have hg : loss uniformQ oneQ t (optimal t) + ‖y - optimal t‖^2 / 2 ≤
        loss uniformQ oneQ t y := loss_gap uniformQ oneQ y oneQ_norm t
    linarith [sq_nonneg ‖y - optimal t‖]

private lemma optimal_nondiff : ¬ DifferentiableAt ℝ optimal 0 := by
  intro h
  have hm : DifferentiableAt ℝ (fun x : QuantileSpace => meanShift uniformQ oneQ x) (optimal 0) :=
    (differentiableAt_const oneQ).inner ℝ (differentiableAt_id.sub_const _)
  have he : (fun t => meanShift uniformQ oneQ (optimal t)) = shift := by
    funext t
    simp [meanShift, optimal, real_inner_smul_right, oneQ_norm]
  exact shift_nondiff (he ▸ hm.comp 0 h)

private lemma optimal_speed (t : ℝ) : dist (optimal t) (optimal 0) = |shift t| := by
  have h0 : shift 0 = 0 := by simp [shift]
  rw [dist_eq_norm]
  simp [optimal, h0, norm_smul, oneQ_norm, Real.norm_eq_abs]

private lemma optimal_no_speed :
    ¬ ∃ v : ℝ, Tendsto (fun t : ℝ => dist (optimal t) (optimal 0) / |t|) (𝓝[≠] 0) (𝓝 v) := by
  rintro ⟨v, h⟩
  apply incompatible_limits _ _ h
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [optimal_speed, shift, ht.le, ht.ne]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [optimal_speed, shift, ht.not_ge, abs_of_pos ht, abs_of_pos (half_pos ht)]
    field_simp

end OMA.Mo445563

open OMA.Mo445563 OMA.S_mo_445563

theorem OMA.solution : type_of% @OMA.S_mo_445563.main := by
  refine ⟨chart_solution, evaluation_deriv, coercive_invertible,
    ⟨energy_smooth, energy_strong, energy_min, shift_nondiff⟩,
    loss_smooth uniformQ oneQ, fun t => loss_strong uniformQ oneQ t quantile_convex,
    ?_, optimal_density, fun t x _ => optimal_min t x, optimal_nondiff, optimal_no_speed⟩
  intro t r hr x y hx hy z h₀ h₁
  rw [geodesic_point x y z r h₀ h₁, dist_eq_norm]
  have h := (loss_strong uniformQ oneQ t quantile_convex).2 hx hy
    (sub_nonneg.mpr hr.2) hr.1 (by ring)
  simp only [smul_eq_mul] at h
  linarith only [h]
