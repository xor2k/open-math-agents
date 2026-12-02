import OMAStatements.S_mo_429894

namespace OMA.Mo429894

open Filter Set Topology S_mo_429894

noncomputable section

private abbrev coord {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private def field (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 ^ 2, v 1]

private theorem field_smooth : ContDiff ℝ 1 field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ((coord 0).contDiff.pow 2)
  · exact (coord 1).contDiff

private def linearization : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![0, coord 1]

private theorem field_fderiv_zero : fderiv ℝ field 0 = linearization := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · simpa [field, linearization] using
      ((coord (0 : Fin 2)).hasFDerivAt (x := 0)).pow 2
  · have hlin : (coord (1 : Fin 2)).comp linearization = coord 1 := by
      ext v
      rfl
    change HasFDerivAt (coord (1 : Fin 2)) ((coord (1 : Fin 2)).comp linearization) 0
    rw [hlin]
    exact (coord 1).hasFDerivAt

-- If q' = q, then the integrating factor e⁻ᵗ makes q constant on each interval.
private theorem exp_factor_const {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    {q : ℝ → ℝ} (hq : ∀ t ∈ s, HasDerivAt q (q t) t) {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) :
    Real.exp (-t) * q t = Real.exp (-u) * q u := by
  have hd (v : ℝ) (hv : v ∈ s) :
      HasDerivAt (fun w => Real.exp (-w) * q w) 0 v := by
    have he : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-v)) v := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg' v).exp
    have h := he.mul (hq v hv)
    have hzero : -Real.exp (-v) * q v + Real.exp (-v) * q v = 0 := by ring
    rw [hzero] at h
    exact h
  exact hs.is_const_of_deriv_eq_zero hc
    (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hd v hv).deriv) ht hu

-- The expanding coordinate must vanish for a subexponentially growing solution.
private theorem center_eq :
    centerSubspace 2 (fderiv ℝ field 0) = {v | v 1 = 0} := by
  rw [field_fderiv_zero]
  ext v
  constructor
  · rintro ⟨z, hz, hode, hlim⟩
    have hcoord (t : ℝ) : HasDerivAt (fun u => z u 1) (z t 1) t :=
      (hasDerivAt_pi.mp (hode t)) 1
    have hf (t : ℝ) : Real.exp (-t) * z t 1 = v 1 := by
      simpa [hz] using exp_factor_const isOpen_univ isPreconnected_univ
        (q := fun u => z u 1) (fun u _ => hcoord u) (t := t) (u := 0) (mem_univ _) (mem_univ _)
    have hlim' : Tendsto (fun t => Real.exp (-(1 * |t|)) * ‖z t‖) atTop (𝓝 0) :=
      (hlim 1 zero_lt_one).mono_left atTop_le_cocompact
    have hle : ‖v 1‖ ≤ 0 := by
      apply ge_of_tendsto hlim'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      calc
        ‖v 1‖ = Real.exp (-t) * ‖z t 1‖ := by
          rw [← hf t, norm_mul, Real.norm_eq_abs (Real.exp (-t)), abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (-(1 * |t|)) * ‖z t‖ := by
          rw [one_mul, abs_of_nonneg ht]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (z t) 1) (Real.exp_pos _).le
    exact norm_le_zero_iff.mp hle
  · intro hv
    change v 1 = 0 at hv
    refine ⟨fun _ => v, rfl, fun t => ?_, fun ε hε => ?_⟩
    · have hzero : linearization v = 0 := by
        ext i
        fin_cases i
        · rfl
        · exact hv
      simpa only [hzero] using hasDerivAt_const t v
    · have habs : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := by
        rw [show (fun t : ℝ => |t|) = norm from funext fun t => (Real.norm_eq_abs t).symm]
        exact tendsto_norm_cocompact_atTop
      simpa only [Function.comp_apply, zero_mul] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (habs.const_mul_atTop hε))).mul_const ‖v‖

-- The one-sided flat graph has the same tangent at the origin as the axis.
private theorem glue_deriv (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x

private def graphMap (g : ℝ → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![u 0, g (u 0)]

private def graph (g : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {v | v 1 = g (v 0)}

private theorem graph_image (g : ℝ → ℝ) : graph g = graphMap g '' univ := by
  ext v
  constructor
  · intro hv
    refine ⟨fun _ => v 0, mem_univ _, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hv.symm
  · rintro ⟨u, -, rfl⟩
    rfl

private theorem graphMap_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (graphMap g) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (coord 0).contDiff
  · exact hg.comp (coord 0).contDiff

private theorem graphMap_fderiv_apply {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (u v : Fin 1 → ℝ) (i : Fin 2) :
    fderiv ℝ (graphMap g) u v i = fderiv ℝ (fun w => graphMap g w i) u v := by
  have hd := (graphMap_smooth hg).differentiable (by simp) u
  exact (congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L v) (fderiv_apply hd i)).symm

-- adapted from `OMA.P235293.F_imm` in proofs/mo-235293.lean
private theorem graphMap_fderiv_first {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (u v : Fin 1 → ℝ) : fderiv ℝ (graphMap g) u v 0 = v 0 := by
  have hd := (graphMap_smooth hg).differentiable (by simp) u
  have h := (coord (0 : Fin 2)).hasFDerivAt.comp u hd.hasFDerivAt
  have hproj : (coord (0 : Fin 2)) ∘ graphMap g = coord (0 : Fin 1) := rfl
  rw [hproj] at h
  exact congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L v)
    (h.unique (coord 0).hasFDerivAt)

private theorem graph_isCenterManifold {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hd0 : HasDerivAt g 0 0)
    (hode : ∀ x, deriv g x * x ^ 2 = g x) :
    IsCenterManifold 2 1 field 0 (graph g) := by
  refine ⟨1, graphMap g, univ, isOpen_univ, mem_univ _, graph_image g,
    (graphMap_smooth hg).contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · rfl
    · exact hg0
  · intro u _ v _ huv
    funext i
    fin_cases i
    exact congrFun huv 0
  · intro u _ v w hvw
    funext i
    fin_cases i
    change v 0 = w 0
    simpa only [graphMap_fderiv_first hg] using congrFun hvw 0
  · refine ⟨fun v _ => v 0, ?_, ?_⟩
    · exact (continuous_pi fun _ => (coord 0).continuous).continuousOn
    · intro u _
      funext i
      fin_cases i
      rfl
  · rw [center_eq]
    have hder (p : Fin 1 → ℝ) : fderiv ℝ (graphMap g) 0 p = ![p 0, 0] := by
      ext i
      fin_cases i
      · exact graphMap_fderiv_first hg 0 p
      · rw [graphMap_fderiv_apply hg]
        change fderiv ℝ (g ∘ coord (0 : Fin 1)) 0 p = 0
        rw [(hd0.hasFDerivAt.comp 0 (coord 0).hasFDerivAt).fderiv]
        simp
    ext v
    constructor
    · rintro ⟨p, rfl⟩
      rw [hder]
      rfl
    · intro hv
      refine ⟨fun _ => v 0, ?_⟩
      rw [hder]
      ext i
      fin_cases i
      · rfl
      · exact hv.symm
  · refine ⟨univ, univ_mem, fun a b x ha hb hx hx0 t ht => ?_⟩
    let q : ℝ → ℝ := fun u => x u 1 - g (x u 0)
    have hq (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt q (q u) u := by
      have h₁ : HasDerivAt (fun v => x v 0) (x u 0 ^ 2) u :=
        hasDerivAt_pi.mp (hx u hu).1 0
      have h₂ : HasDerivAt (fun v => x v 1) (x u 1) u :=
        hasDerivAt_pi.mp (hx u hu).1 1
      have hg' := ((hg.differentiable (by simp) (x u 0)).hasDerivAt).comp u h₁
      rw [hode] at hg'
      exact h₂.sub hg'
    have hq0 : q 0 = 0 := sub_eq_zero.mpr hx0
    have h := exp_factor_const isOpen_Ioo isPreconnected_Ioo hq ht ⟨ha, hb⟩
    rw [hq0, mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne')

private theorem axis_isCenterManifold :
    IsCenterManifold 2 1 field 0 (graph fun _ => 0) :=
  graph_isCenterManifold contDiff_const rfl (hasDerivAt_const 0 _) (by simp)

private theorem flatGraph_isCenterManifold :
    IsCenterManifold 2 1 field 0 (graph expNegInvGlue) := by
  refine graph_isCenterManifold expNegInvGlue.contDiff expNegInvGlue.zero ?_ ?_
  · simpa using glue_deriv 0
  · intro x
    rw [(glue_deriv x).deriv]
    by_cases hx : x = 0
    · simp [hx]
    · rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]

private theorem distinct_germs {V : Set (Fin 2 → ℝ)} (hV : V ∈ 𝓝 0) :
    graph (fun _ => 0) ∩ V ≠ graph expNegInvGlue ∩ V := by
  intro heq
  let p : ℝ → Fin 2 → ℝ := fun x => ![x, expNegInvGlue x]
  have hp : Continuous p := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact (expNegInvGlue.contDiff (n := 1)).continuous
  have hp0 : p 0 = 0 := by
    ext i
    fin_cases i
    · rfl
    · exact expNegInvGlue.zero
  have hpre : p ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    hp.continuousAt.preimage_mem_nhds (hp0.symm ▸ hV)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hpos : 0 < δ / 2 := by linarith
  have hpt : p (δ / 2) ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith)
  have hm : p (δ / 2) ∈ graph expNegInvGlue ∩ V := ⟨rfl, hpt⟩
  have hz : p (δ / 2) ∈ graph (fun _ => 0) ∩ V := heq ▸ hm
  exact (expNegInvGlue.pos_of_pos hpos).ne' hz.1

end

end OMA.Mo429894

open OMA.Mo429894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429894.main) := by
  intro h
  have hzero : field 0 = 0 := by
    ext i
    fin_cases i
    · simp [field]
    · rfl
  obtain ⟨V, hV, hEq⟩ :=
    (h 2 1 field 0 (by decide) field_smooth hzero).2 _ _
      axis_isCenterManifold flatGraph_isCenterManifold
  exact distinct_germs hV hEq
