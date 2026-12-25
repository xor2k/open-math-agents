import OMAStatements.S_mo_404911

/-!
Source: https://mathoverflow.net/questions/404911
Credit: @Kay0k1

Comparing a first integral on two nearby transversals forces its transverse derivative to vanish,
since the holonomy between them is real linear and not complex linear.
-/

namespace OMA.S_mo_404911

open ComplexConjugate Topology Filter

lemma den_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z * conj z ≠ 0 := by
  intro h
  have h1 : z * conj z = 1 := (sub_eq_zero.1 h).symm
  have h2 := congrArg norm h1
  rw [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [norm_nonneg z]

lemma param_leaf (z a : ℂ) (hz : ‖z‖ < 1) : leafParam (leafMap (z, a)) = a := by
  have h := den_ne hz
  simp only [leafParam, leafMap, map_add, map_mul, Complex.conj_conj]
  rw [div_eq_iff h]; ring

lemma leaf_param (z w : ℂ) (hz : ‖z‖ < 1) : leafMap (z, leafParam (z, w)) = (z, w) := by
  have h := den_ne hz
  have h' : 1 - conj z * z ≠ 0 := by rwa [mul_comm]
  simp only [leafParam, leafMap, map_div₀, map_sub, map_mul, map_one, Complex.conj_conj,
    Prod.mk.injEq, true_and]
  field_simp
  ring

lemma contDiff_leafMap : ContDiff ℝ (⊤ : ℕ∞) leafMap := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => conj p.2) :=
    Complex.conjCLE.contDiff.comp contDiff_snd
  exact contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul h1))

lemma contDiffOn_inv : ContDiffOn ℝ (⊤ : ℕ∞) chartInv D := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => conj p.1) :=
    Complex.conjCLE.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => conj p.2) :=
    Complex.conjCLE.contDiff.comp contDiff_snd
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => p.2 - p.1 * conj p.2) :=
    contDiff_snd.sub (contDiff_fst.mul h2)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℂ => 1 - p.1 * conj p.1) :=
    contDiff_const.sub (contDiff_fst.mul h1)
  refine contDiff_fst.contDiffOn.prodMk ?_
  have := hn.contDiffOn.mul (hd.contDiffOn.inv (s := D) fun p hp => den_ne hp)
  exact this.congr fun p _ => by simp [leafParam, div_eq_mul_inv]

/-- a complex linear functional identity across two holonomy maps forces both to vanish -/
lemma linear_zero (α β z0 z1 : ℂ) (hz : z0 ≠ z1)
    (h : ∀ c : ℂ, α * (c + z0 * conj c) = β * (c + z1 * conj c)) : α = 0 := by
  have h1 := h 1
  have h2 := h Complex.I
  simp only [map_one, mul_one] at h1
  rw [Complex.conj_I] at h2
  have h3 : α * (1 - z0) = β * (1 - z1) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination h2
  have hab : α = β := by linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h3
  subst hab
  have h4 : α * (z0 - z1) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hz)

lemma fderiv_apply_pair (L : ℂ × ℂ →L[ℂ] ℂ) (x y : ℂ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have : ((x, y) : ℂ × ℂ) = x • (1, 0) + y • (0, 1) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma first_integral (U : Set (ℂ × ℂ)) (hU : IsOpen U) (hUD : U ⊆ D) (f : ℂ × ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U)
    (ht : ∀ p ∈ U, fderiv ℂ f p (1, conj (leafParam p)) = 0) :
    ∀ p ∈ U, fderiv ℂ f p = 0 := by
  rintro ⟨z0, w0⟩ hp
  have hz0 : ‖z0‖ < 1 := hUD hp
  set a0 := leafParam (z0, w0) with ha0
  have hΦ0 : leafMap (z0, a0) = (z0, w0) := leaf_param z0 w0 hz0
  have hO : IsOpen (leafMap ⁻¹' U ∩ {q : ℂ × ℂ | ‖q.1‖ < 1}) :=
    (hU.preimage contDiff_leafMap.continuous).inter
      (isOpen_lt continuous_fst.norm continuous_const)
  have hmem : (z0, a0) ∈ leafMap ⁻¹' U ∩ {q : ℂ × ℂ | ‖q.1‖ < 1} :=
    ⟨by simp only [Set.mem_preimage, hΦ0]; exact hp, hz0⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hbox : ∀ z ∈ Metric.ball z0 r, ∀ a ∈ Metric.ball a0 r,
      leafMap (z, a) ∈ U ∧ ‖z‖ < 1 := by
    intro z hz a ha
    have : (z, a) ∈ Metric.ball (z0, a0) r := by
      rw [← ball_prod_same]; exact ⟨hz, ha⟩
    exact hsub this
  have hdiffAt : ∀ q ∈ U, DifferentiableAt ℂ f q := fun q hq =>
    (hf q hq).differentiableAt (hU.mem_nhds hq)
  have hconst : ∀ a ∈ Metric.ball a0 r, ∀ z ∈ Metric.ball z0 r,
      f (leafMap (z, a)) = f (leafMap (z0, a)) := by
    intro a ha z hz
    have hd : ∀ x ∈ Metric.ball z0 r,
        HasFDerivAt (fun x => f (leafMap (x, a))) (0 : ℂ →L[ℂ] ℂ) x := by
      intro x hx
      obtain ⟨hxU, hx1⟩ := hbox x hx a ha
      have hg : HasDerivAt (fun x : ℂ => leafMap (x, a)) (1, conj a) x := by
        have h2 : HasDerivAt (fun x : ℂ => a + x * conj a) (conj a) x := by
          simpa using ((hasDerivAt_id x).mul_const (conj a)).const_add a
        exact (hasDerivAt_id x).prodMk h2
      have hc := (hdiffAt _ hxU).hasFDerivAt.comp_hasDerivAt x hg
      have h0 := ht _ hxU
      rw [param_leaf x a hx1] at h0
      rw [h0] at hc
      simpa [Function.comp_def] using hc.hasFDerivAt
    have hr0 : z0 ∈ Metric.ball z0 r := Metric.mem_ball_self hr
    exact (convex_ball z0 r).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℂ) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]; exact (hd x hx).fderiv) hz hr0
  set z1 : ℂ := z0 + (r / 2 : ℝ) with hz1def
  have hz1 : z1 ∈ Metric.ball z0 r := by
    rw [Metric.mem_ball, dist_eq_norm, hz1def, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hne : z0 ≠ z1 := by
    intro h
    have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -hz1def - h
    rw [Complex.ofReal_eq_zero] at this
    linarith
  have ha0m : a0 ∈ Metric.ball a0 r := Metric.mem_ball_self hr
  have hr0 : z0 ∈ Metric.ball z0 r := Metric.mem_ball_self hr
  have key : ∀ z ∈ Metric.ball z0 r, HasFDerivAt (𝕜 := ℝ) (fun a => f (leafMap (z, a)))
      (((fderiv ℂ f (leafMap (z, a0))).restrictScalars ℝ).comp
        ((0 : ℂ →L[ℝ] ℂ).prod
          (ContinuousLinearMap.id ℝ ℂ + z • (Complex.conjCLE : ℂ →L[ℝ] ℂ)))) a0 := by
    intro z hz
    have hg : HasFDerivAt (𝕜 := ℝ) (fun a : ℂ => leafMap (z, a))
        ((0 : ℂ →L[ℝ] ℂ).prod
          (ContinuousLinearMap.id ℝ ℂ + z • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) a0 := by
      refine (hasFDerivAt_const z a0).prodMk ?_
      exact (hasFDerivAt_id a0).add ((Complex.conjCLE.hasFDerivAt (x := a0)).const_mul z)
    exact ((hdiffAt _ (hbox z hz a0 ha0m).1).hasFDerivAt.restrictScalars ℝ).comp a0 hg
  have heq : (fun a => f (leafMap (z1, a))) =ᶠ[𝓝 a0] (fun a => f (leafMap (z0, a))) := by
    filter_upwards [Metric.ball_mem_nhds a0 hr] with a ha
    exact hconst a ha z1 hz1
  have huniq := (key z1 hz1).unique ((key z0 hr0).congr_of_eventuallyEq heq)
  have hlin : ∀ c : ℂ, fderiv ℂ f (leafMap (z0, a0)) (0, 1) * (c + z0 * conj c)
      = fderiv ℂ f (leafMap (z1, a0)) (0, 1) * (c + z1 * conj c) := by
    intro c
    have h := DFunLike.congr_fun huniq c
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_restrictScalars',
      add_apply, ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul] at h
    rw [fderiv_apply_pair _ 0 (c + z1 * conj c), fderiv_apply_pair _ 0 (c + z0 * conj c)] at h
    linear_combination -h
  have hw := linear_zero _ _ z0 z1 hne hlin
  rw [hΦ0] at hw
  have hz := ht _ hp
  rw [fderiv_apply_pair, hw, mul_zero, add_zero, one_mul] at hz
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  rw [fderiv_apply_pair, hz, hw]
  simp

end OMA.S_mo_404911

open OMA.S_mo_404911 ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_404911.main := by
  refine ⟨⟨?_, ?_, contDiff_leafMap, contDiffOn_inv⟩, ?_, ?_, ?_⟩
  · refine ⟨fun p hp => hp, ?_, ?_⟩
    · intro p hp q hq h
      have h1 : p.1 = q.1 := by
        have := congrArg Prod.fst h
        exact this
      have h2 := congrArg leafParam h
      rw [param_leaf p.1 p.2 hp, param_leaf q.1 q.2 hq] at h2
      exact Prod.ext h1 h2
    · intro p hp
      exact ⟨chartInv p, hp, leaf_param p.1 p.2 hp⟩
  · exact ⟨fun p hp => Prod.ext rfl (param_leaf p.1 p.2 hp), fun p hp => leaf_param p.1 p.2 hp⟩
  · intro a
    exact (differentiable_id.mul_const (conj a)).const_add a
  · intro z1
    refine ⟨(contDiff_leafMap.comp (contDiff_const.prodMk contDiff_id)).snd, ?_⟩
    intro hz a h
    have hr : HasFDerivAt (𝕜 := ℝ) (fun b : ℂ => b + z1 * conj b)
        (ContinuousLinearMap.id ℝ ℂ + z1 • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) a :=
      (hasFDerivAt_id a).add ((Complex.conjCLE.hasFDerivAt (x := a)).const_mul z1)
    have h' : DifferentiableAt ℂ (fun b : ℂ => b + z1 * conj b) a := h
    have huniq := (h'.hasFDerivAt.restrictScalars ℝ).unique hr
    have e1 := DFunLike.congr_fun huniq 1
    have e2 := DFunLike.congr_fun huniq Complex.I
    simp only [ContinuousLinearMap.coe_restrictScalars', add_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_one,
      Complex.conj_I] at e1 e2
    have hI : (fderiv ℂ (fun b : ℂ => b + z1 * conj b) a) Complex.I
        = Complex.I * (fderiv ℂ (fun b : ℂ => b + z1 * conj b) a) 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [hI, e1] at e2
    have : z1 * Complex.I = 0 := by linear_combination (1 / 2 : ℂ) * e2
    exact hz ((mul_eq_zero.1 this).resolve_right Complex.I_ne_zero)
  · exact first_integral
