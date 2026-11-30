import OMAStatements.S_mo_240198
import Mathlib

namespace OMA.P_mo_240198

open Filter Topology

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def e0 : E := EuclideanSpace.single 0 1
noncomputable def e1 : E := EuclideanSpace.single 1 1

/-- time change factor, zero on the unit circle (u = 1) -/
noncomputable def m (u : ℝ) : ℝ := 2 * u * (1 - u) / (u ^ 2 + (1 - u) ^ 2)

/-- the field: m(|x|^2) ((1-|x|^2)/2 x + J x) -/
noncomputable def X (x : E) : E :=
  (m (‖x‖ ^ 2) * ((1 - ‖x‖ ^ 2) / 2 * x 0 - x 1)) • e0 +
  (m (‖x‖ ^ 2) * ((1 - ‖x‖ ^ 2) / 2 * x 1 + x 0)) • e1

noncomputable def R (a : ℝ) : ℝ := √(Real.exp a / (1 + Real.exp a))

noncomputable def G (a : ℝ) : E := (R a * Real.cos a) • e0 + (R a * Real.sin a) • e1

noncomputable def γ (t : ℝ) : E := G (Real.arsinh t)

lemma coord0 (c d : ℝ) : (c • e0 + d • e1 : E) 0 = c := by
  simp [e0, e1]

lemma coord1 (c d : ℝ) : (c • e0 + d • e1 : E) 1 = d := by
  simp [e0, e1]

lemma normsq (c d : ℝ) : ‖(c • e0 + d • e1 : E)‖ ^ 2 = c ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, coord0, coord1]

lemma den_pos (u : ℝ) : 0 < u ^ 2 + (1 - u) ^ 2 := by nlinarith [sq_nonneg (2 * u - 1)]

lemma R_sq (a : ℝ) : R a ^ 2 = Real.exp a / (1 + Real.exp a) := by
  unfold R
  rw [Real.sq_sqrt]
  positivity

lemma R_pos (a : ℝ) : 0 < R a := by
  unfold R
  positivity

lemma R_le_one (a : ℝ) : R a ≤ 1 := by
  have h := R_sq a
  have hp := R_pos a
  have : Real.exp a / (1 + Real.exp a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  nlinarith

lemma normsq_G (a : ℝ) : ‖G a‖ ^ 2 = Real.exp a / (1 + Real.exp a) := by
  unfold G
  rw [normsq, ← R_sq]
  have := Real.sin_sq_add_cos_sq a
  nlinarith

lemma hasDerivAt_R (a : ℝ) :
    HasDerivAt R (R a * (1 - Real.exp a / (1 + Real.exp a)) / 2) a := by
  have hpos : 0 < 1 + Real.exp a := by positivity
  have h1 : HasDerivAt (fun a => Real.exp a / (1 + Real.exp a))
      ((Real.exp a * (1 + Real.exp a) - Real.exp a * Real.exp a) / (1 + Real.exp a) ^ 2) a := by
    have hd : HasDerivAt (fun a => 1 + Real.exp a) (Real.exp a) a := by
      simpa using (Real.hasDerivAt_exp a).const_add 1
    exact (Real.hasDerivAt_exp a).div hd hpos.ne'
  have hne : Real.exp a / (1 + Real.exp a) ≠ 0 := by positivity
  have h2 := h1.sqrt hne
  refine h2.congr_deriv ?_
  have hr := R_pos a
  have hrr := R_sq a
  change _ / (2 * R a) = _
  rw [div_eq_iff (by positivity)]
  have e : R a * (1 - Real.exp a / (1 + Real.exp a)) / 2 * (2 * R a)
      = R a ^ 2 * (1 - Real.exp a / (1 + Real.exp a)) := by ring
  rw [e, hrr]
  field_simp

lemma m_val (t : ℝ) :
    m (Real.exp (Real.arsinh t) / (1 + Real.exp (Real.arsinh t))) = (√(1 + t ^ 2))⁻¹ := by
  rw [← Real.cosh_arsinh, Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp (Real.arsinh t) := Real.exp_pos _
  generalize Real.exp (Real.arsinh t) = e at hpos
  unfold m
  have h1 : 0 < 1 + e := by positivity
  have h2 : 0 < e ^ 2 + 1 := by positivity
  have h3 : (e / (1 + e)) ^ 2 + (1 - e / (1 + e)) ^ 2 = (e ^ 2 + 1) / (1 + e) ^ 2 := by
    field_simp
    ring
  have h4 : (e + e⁻¹) / 2 = (e ^ 2 + 1) / (2 * e) := by
    field_simp
  rw [h3, h4]
  field_simp
  ring

lemma hasDerivAt_γ (t : ℝ) : HasDerivAt γ (X (γ t)) t := by
  set a := Real.arsinh t with ha
  set f := Real.exp a / (1 + Real.exp a) with hf
  set W := (√(1 + t ^ 2))⁻¹ with hW
  have hars : HasDerivAt Real.arsinh W t := Real.hasDerivAt_arsinh t
  have hR' := HasDerivAt.comp (h₂ := R) t (hasDerivAt_R a) hars
  have hR : HasDerivAt (fun t => R (Real.arsinh t)) (R a * (1 - f) / 2 * W) t := hR'
  have hc : HasDerivAt (fun t => Real.cos (Real.arsinh t)) (-Real.sin a * W) t :=
    HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos a) hars
  have hs : HasDerivAt (fun t => Real.sin (Real.arsinh t)) (Real.cos a * W) t :=
    HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin a) hars
  have h0 := (hR.mul hc).smul_const e0
  have h1 := (hR.mul hs).smul_const e1
  have hsum := h0.add h1
  have hX : X (γ t) = (R a * (1 - f) / 2 * W * Real.cos a + R a * (-Real.sin a * W)) • e0
      + (R a * (1 - f) / 2 * W * Real.sin a + R a * (Real.cos a * W)) • e1 := by
    have hn : ‖γ t‖ ^ 2 = f := normsq_G a
    have hm : m f = W := m_val t
    unfold X
    rw [hn, hm]
    have c0 : (γ t) 0 = R a * Real.cos a := coord0 _ _
    have c1 : (γ t) 1 = R a * Real.sin a := coord1 _ _
    rw [c0, c1]
    congr 2 <;> ring
  rw [hX]
  exact hsum

lemma m_one : m 1 = 0 := by simp [m]

lemma X_zero {p : E} (hp : ‖p‖ = 1) : X p = 0 := by
  unfold X
  rw [hp]
  simp [m_one]

lemma contDiff_X : ContDiff ℝ 1 X := by
  have hn : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hm : ContDiff ℝ 1 (fun x : E => m (‖x‖ ^ 2)) := by
    unfold m
    refine ContDiff.div ?_ ?_ (fun x => (den_pos _).ne')
    · exact (contDiff_const.mul hn).mul (contDiff_const.sub hn)
    · exact (hn.pow 2).add ((contDiff_const.sub hn).pow 2)
  have h0 : ContDiff ℝ 1 (fun x : E => x 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ 1 (fun x : E => x 1) := contDiff_piLp_apply 2
  unfold X
  have A : ContDiff ℝ 1 (fun x : E => m (‖x‖ ^ 2) * ((1 - ‖x‖ ^ 2) / 2 * x 0 - x 1)) :=
    hm.mul ((((contDiff_const.sub hn).div_const 2).mul h0).sub h1)
  have B : ContDiff ℝ 1 (fun x : E => m (‖x‖ ^ 2) * ((1 - ‖x‖ ^ 2) / 2 * x 1 + x 0)) :=
    hm.mul ((((contDiff_const.sub hn).div_const 2).mul h1).add h0)
  exact (A.smul contDiff_const).add (B.smul contDiff_const)

lemma tendsto_R : Tendsto R atTop (𝓝 1) := by
  have h1 : Tendsto (fun a : ℝ => 1 + Real.exp a) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop
  have h2 : Tendsto (fun a : ℝ => 1 - (1 + Real.exp a)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp h1)
  have h3 : Tendsto (fun a : ℝ => Real.exp a / (1 + Real.exp a)) atTop (𝓝 1) := by
    have e : (fun a : ℝ => Real.exp a / (1 + Real.exp a)) = fun a => 1 - (1 + Real.exp a)⁻¹ := by
      funext a
      have : 0 < 1 + Real.exp a := by positivity
      field_simp
      ring
    rw [e]
    simpa using h2
  have h4 := h3.sqrt
  show Tendsto (fun a : ℝ => √(Real.exp a / (1 + Real.exp a))) atTop (𝓝 1)
  simpa using h4

/-- the point at angle φ on the circle is an omega-limit point -/
lemma cluster (φ : ℝ) (hφ : 0 ≤ φ) :
    ClusterPt (Real.cos φ • e0 + Real.sin φ • e1 : E) (Filter.map γ atTop) := by
  let b : ℕ → ℝ := fun k => φ + k * (2 * Real.pi)
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have := Real.pi_gt_three
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show (k : ℝ) ≤ φ + k * (2 * Real.pi)
    nlinarith
  have hτ : Tendsto (fun k => Real.sinh (b k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hb
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 ≤ b k := by
      show 0 ≤ φ + k * (2 * Real.pi)
      have := Real.pi_pos
      positivity
    exact Real.self_le_sinh_iff.mpr this
  have hval : ∀ k, γ (Real.sinh (b k)) =
      (R (b k) * Real.cos φ) • e0 + (R (b k) * Real.sin φ) • e1 := by
    intro k
    unfold γ G
    rw [Real.arsinh_sinh]
    have hc : Real.cos (b k) = Real.cos φ := Real.cos_add_nat_mul_two_pi φ k
    have hs : Real.sin (b k) = Real.sin φ := Real.sin_add_nat_mul_two_pi φ k
    rw [hc, hs]
  have hRb : Tendsto (fun k => R (b k)) atTop (𝓝 1) := tendsto_R.comp hb
  have hlim : Tendsto (fun k => γ (Real.sinh (b k))) atTop
      (𝓝 (Real.cos φ • e0 + Real.sin φ • e1 : E)) := by
    have e : (fun k => γ (Real.sinh (b k))) = fun k =>
        (R (b k) * Real.cos φ) • e0 + (R (b k) * Real.sin φ) • e1 := funext hval
    rw [e]
    have t0 : Tendsto (fun k => (R (b k) * Real.cos φ) • e0) atTop
        (𝓝 ((1 * Real.cos φ) • e0)) := (hRb.mul_const _).smul_const e0
    have t1 : Tendsto (fun k => (R (b k) * Real.sin φ) • e1) atTop
        (𝓝 ((1 * Real.sin φ) • e1)) := (hRb.mul_const _).smul_const e1
    simpa using t0.add t1
  have hle : Filter.map (fun k => γ (Real.sinh (b k))) atTop ≤
      𝓝 (Real.cos φ • e0 + Real.sin φ • e1 : E) ⊓ Filter.map γ atTop := by
    refine le_inf hlim ?_
    have : (fun k => γ (Real.sinh (b k))) = γ ∘ (fun k => Real.sinh (b k)) := rfl
    rw [this, ← Filter.map_map]
    exact Filter.map_mono hτ
  have hne : (Filter.map (fun k => γ (Real.sinh (b k))) (atTop : Filter ℕ)).NeBot := inferInstance
  exact hne.mono hle

lemma cluster_const {l : Filter ℝ} [l.NeBot] (c q : E)
    (h : ClusterPt q (Filter.map (fun _ : ℝ => c) l)) : q = c := by
  rw [Filter.map_const, ← Filter.principal_singleton, ← mem_closure_iff_clusterPt,
    closure_singleton] at h
  exact h

/-- the point of the circle nearest to the trajectory -/
lemma approach (t : ℝ) (ht : 0 < t) :
    ∃ p : E, ‖p‖ = 1 ∧ dist (γ t) p < 1 / t := by
  set a := Real.arsinh t with ha
  refine ⟨Real.cos a • e0 + Real.sin a • e1, ?_, ?_⟩
  · have h := normsq (Real.cos a) (Real.sin a)
    have h2 := Real.sin_sq_add_cos_sq a
    have h3 : ‖(Real.cos a • e0 + Real.sin a • e1 : E)‖ ^ 2 = 1 := by rw [h]; linarith
    have h4 := norm_nonneg (Real.cos a • e0 + Real.sin a • e1 : E)
    nlinarith
  · rw [dist_eq_norm]
    have hd : γ t - (Real.cos a • e0 + Real.sin a • e1) =
        ((R a - 1) * Real.cos a) • e0 + ((R a - 1) * Real.sin a) • e1 := by
      unfold γ G
      rw [← ha]
      module
    rw [hd]
    have hsq := normsq ((R a - 1) * Real.cos a) ((R a - 1) * Real.sin a)
    have h2 := Real.sin_sq_add_cos_sq a
    have hsq2 : ‖(((R a - 1) * Real.cos a) • e0 + ((R a - 1) * Real.sin a) • e1 : E)‖ ^ 2
        = (1 - R a) ^ 2 := by
      rw [hsq]
      have : ((R a - 1) * Real.cos a) ^ 2 + ((R a - 1) * Real.sin a) ^ 2
          = (1 - R a) ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by ring
      rw [this, h2, mul_one]
    have hn := norm_nonneg (((R a - 1) * Real.cos a) • e0 + ((R a - 1) * Real.sin a) • e1 : E)
    have hR1 := R_le_one a
    have hR0 := R_pos a
    have hnorm : ‖(((R a - 1) * Real.cos a) • e0 + ((R a - 1) * Real.sin a) • e1 : E)‖
        = 1 - R a := by
      have h1R : 0 ≤ 1 - R a := by linarith
      nlinarith
    rw [hnorm]
    have hRsq := R_sq a
    have hexp : t ≤ Real.exp a := by
      rw [ha, Real.exp_arsinh]
      have := Real.sqrt_nonneg (1 + t ^ 2)
      linarith
    have hstep : 1 - R a ≤ 1 - R a ^ 2 := by nlinarith
    have hval : 1 - R a ^ 2 = 1 / (1 + Real.exp a) := by
      rw [hRsq]
      have : 0 < 1 + Real.exp a := by positivity
      field_simp
      ring
    have hlt : 1 / (1 + Real.exp a) < 1 / t := by
      apply one_div_lt_one_div_of_lt ht
      linarith
    linarith

end OMA.P_mo_240198

open Filter Topology OMA.P_mo_240198 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240198.main) := by
  intro h
  have hloc : ∀ p ∈ Metric.sphere (0 : E) 1,
      ∃ (U : Set E) (F : E → EuclideanSpace ℝ (Fin (2 - 1))) (g : E → ℝ),
        IsOpen U ∧ p ∈ U ∧ (∀ k : ℕ, ContDiffOn ℝ k F U) ∧
        (∀ k : ℕ, ContDiffOn ℝ k g U) ∧ Function.Surjective (fderiv ℝ F p) ∧
        (g p = 0 → Function.Surjective ((fderiv ℝ F p).prod (fderiv ℝ g p))) ∧
        (∀ q ∈ U, q ∈ Metric.sphere (0 : E) 1 ↔ F q = 0 ∧ 0 ≤ g q) := by
    intro p hp
    have hp1 : ‖p‖ = 1 := by simpa using hp
    let i0 : Fin (2 - 1) := ⟨0, by norm_num⟩
    let e : EuclideanSpace ℝ (Fin (2 - 1)) := EuclideanSpace.single i0 1
    have he : e ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (2 - 1)) => v i0) h0
      simp [e] at this
    refine ⟨Set.univ, fun q => (‖q‖ ^ 2 - 1) • e, fun _ => 1, isOpen_univ, Set.mem_univ _,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact (((contDiff_norm_sq ℝ).sub contDiff_const).smul contDiff_const).contDiffOn
    · intro k
      exact contDiff_const.contDiffOn
    · have hF : HasFDerivAt (fun q : E => (‖q‖ ^ 2 - 1) • e)
          ((2 • (innerSL ℝ p)).smulRight e) p :=
        ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1).smul_const e
      rw [hF.fderiv]
      intro y
      refine ⟨(y i0 / 2) • p, ?_⟩
      have hin : inner ℝ p ((y i0 / 2) • p) = y i0 / 2 := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp1]
        ring
      have hy : y = (y i0) • e := by
        ext j
        have hj : j = i0 := Fin.ext (by have := j.isLt; simp only [i0]; omega)
        subst hj
        simp [e]
      have hval : ((2 • (innerSL ℝ p)).smulRight e) ((y i0 / 2) • p) = (y i0) • e := by
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
          innerSL_apply_apply, hin]
        congr 1
        first
          | (rw [nsmul_eq_mul]; push_cast; ring)
          | (simp only [smul_eq_mul]; ring)
      exact hval.trans hy.symm
    · intro hg
      exact absurd hg one_ne_zero
    · intro q _
      simp only [mem_sphere_iff_norm, sub_zero, smul_eq_zero, he, or_false, zero_le_one, and_true]
      constructor
      · intro hq
        rw [hq]
        norm_num
      · intro hq
        have := norm_nonneg q
        nlinarith
  have horb : ∀ p ∈ Metric.sphere (0 : E) 1, ∃ u : ℝ → E, u 0 = p ∧
      ((∀ t, u t ∈ Metric.sphere (0 : E) 1) ∧ (∀ t, HasDerivAt u (X (u t)) t)) := by
    intro p hp
    have hp1 : ‖p‖ = 1 := by simpa using hp
    refine ⟨fun _ => p, rfl, fun _ => hp, fun t => ?_⟩
    rw [X_zero hp1]
    exact hasDerivAt_const t p
  have hγ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (X (γ t)) (Set.Ici 0) t :=
    fun t _ => (hasDerivAt_γ t).hasDerivWithinAt
  have happ : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∃ p ∈ Metric.sphere (0 : E) 1, dist (γ t) p < ε := by
    intro ε hε
    filter_upwards [eventually_gt_atTop (1 / ε), eventually_gt_atTop (0 : ℝ)] with t ht ht0
    obtain ⟨p, hp, hd⟩ := approach t ht0
    refine ⟨p, by simpa using hp, hd.trans ?_⟩
    rw [div_lt_iff₀ hε] at ht
    rw [div_lt_iff₀ ht0]
    linarith
  have h2 := h 2 1 (by norm_num) X (Metric.sphere (0 : E) 1) contDiff_X (isCompact_sphere 0 1)
    hloc horb γ hγ happ
  obtain ⟨u, ⟨huS, hud⟩, hlim⟩ := h2
  have hconst : ∀ t, u t = u 0 := by
    intro t
    have hd0 : ∀ s, deriv u s = 0 := by
      intro s
      have hs1 : ‖u s‖ = 1 := by simpa using huS s
      have := hud s
      rw [X_zero hs1] at this
      exact this.deriv
    exact is_const_of_deriv_eq_zero (fun s => (hud s).differentiableAt) hd0 t 0
  have hu : u = fun _ => u 0 := funext hconst
  have hP : (Real.cos 0 • e0 + Real.sin 0 • e1 : E) ∈ {p | ClusterPt p (Filter.map γ atTop)} :=
    cluster 0 le_rfl
  have hQ : (Real.cos Real.pi • e0 + Real.sin Real.pi • e1 : E) ∈
      {p | ClusterPt p (Filter.map γ atTop)} := cluster Real.pi Real.pi_pos.le
  have key : ∀ l : Filter ℝ, l.NeBot →
      {p | ClusterPt p (Filter.map γ atTop)} = {p | ClusterPt p (Filter.map u l)} → False := by
    intro l hl heq
    have hP' : (Real.cos 0 • e0 + Real.sin 0 • e1 : E) ∈ {p | ClusterPt p (Filter.map u l)} :=
      (Set.ext_iff.mp heq _).mp hP
    have hQ' : (Real.cos Real.pi • e0 + Real.sin Real.pi • e1 : E) ∈
        {p | ClusterPt p (Filter.map u l)} := (Set.ext_iff.mp heq _).mp hQ
    rw [hu] at hP' hQ'
    have e1' := cluster_const (u 0) _ hP'
    have e2' := cluster_const (u 0) _ hQ'
    have e3 := e1'.trans e2'.symm
    have e4 := congrArg (fun v : E => v 0) e3
    simp only [coord0] at e4
    rw [Real.cos_zero, Real.cos_pi] at e4
    norm_num at e4
  rcases hlim with hl | hl
  · exact key atTop inferInstance hl
  · exact key atBot inferInstance hl
