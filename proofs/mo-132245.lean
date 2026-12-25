import OMAStatements.S_mo_132245

open OMA.S_mo_132245 MeasureTheory Set
open scoped Topology

namespace OMA.P132245

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance i1 : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance i2 : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
noncomputable local instance i3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance i4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance i5 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem solve (G : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → ℝ → E)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hsym : ∀ x v w, G x v w = G x w v)
    (hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => c p.1 p.2))
    (hper : ∀ s t, c s (t + 1) = c s t) (hgeo : ∀ s, IsGeodesic G (c s))
    (s₁ t₁ s₂ t₂ : ℝ) :
    G (c s₁ t₁) (vel c s₁ t₁) (vel c s₁ t₁) = G (c s₂ t₂) (vel c s₂ t₂) (vel c s₂ t₂) := by
  set C : ℝ × ℝ → E := fun p => c p.1 p.2 with hC
  have htwo : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hC2 : ContDiff ℝ 2 C := hc.of_le htwo
  have hG1 : ContDiff ℝ 1 G := hG.of_le (le_trans (by norm_num) htwo)
  have dC : Differentiable ℝ C := hC2.differentiable two_ne_zero
  have hD1 : ContDiff ℝ 1 (fderiv ℝ C) := hC2.fderiv_right (by norm_num)
  set V : ℝ × ℝ → E := fun p => fderiv ℝ C p (0, 1) with hV
  set W : ℝ × ℝ → E := fun p => fderiv ℝ C p (1, 0) with hW
  have V1 : ContDiff ℝ 1 V := hD1.clm_apply contDiff_const
  have W1 : ContDiff ℝ 1 W := hD1.clm_apply contDiff_const
  have dV : Differentiable ℝ V := V1.differentiable one_ne_zero
  have dW : Differentiable ℝ W := W1.differentiable one_ne_zero
  have pt : ∀ s t : ℝ, HasDerivAt (fun τ : ℝ => (s, τ)) ((0:ℝ), (1:ℝ)) t := fun s t =>
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have ps : ∀ s t : ℝ, HasDerivAt (fun σ : ℝ => (σ, t)) ((1:ℝ), (0:ℝ)) s := fun s t =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have ct : ∀ s t, HasDerivAt (c s) (V (s, t)) t := fun s t =>
    (dC (s, t)).hasFDerivAt.comp_hasDerivAt t (pt s t)
  have cs : ∀ s t, HasDerivAt (fun σ => c σ t) (W (s, t)) s := fun s t =>
    (dC (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (σ, t)) s (ps s t)
  have vel_eq : ∀ s t, deriv (c s) t = V (s, t) := fun s t => (ct s t).deriv
  have symm : ∀ p : ℝ × ℝ, fderiv ℝ V p (1, 0) = fderiv ℝ W p (0, 1) := by
    intro p
    have h2 : IsSymmSndFDerivAt ℝ C p := hC2.contDiffAt.isSymmSndFDerivAt (by simp)
    have d : DifferentiableAt ℝ (fderiv ℝ C) p := (hD1.differentiable one_ne_zero) p
    have e : ∀ v : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ C q v) p
        = (fderiv ℝ (fderiv ℝ C) p).flip v := by
      intro v
      rw [fderiv_clm_apply d (differentiableAt_const v)]
      simp
    rw [hV, hW]
    simp only [e, ContinuousLinearMap.flip_apply]
    exact h2 _ _
  have Vt : ∀ s t, HasDerivAt (fun τ => V (s, τ)) (fderiv ℝ V (s, t) (0, 1)) t := fun s t =>
    (dV (s, t)).hasFDerivAt.comp_hasDerivAt t (pt s t)
  have Vs : ∀ s t, HasDerivAt (fun σ => V (σ, t)) (fderiv ℝ W (s, t) (0, 1)) s := by
    intro s t
    rw [← symm]
    exact (dV (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => (σ, t)) s (ps s t)
  have Wt : ∀ s t, HasDerivAt (fun τ => W (s, τ)) (fderiv ℝ W (s, t) (0, 1)) t := fun s t =>
    (dW (s, t)).hasFDerivAt.comp_hasDerivAt t (pt s t)
  have dG : Differentiable ℝ G := hG1.differentiable one_ne_zero
  -- derivative of the energy along any curve in the plane
  have energy : ∀ (x v : ℝ → E) (x' v' : E) (r : ℝ), HasDerivAt x x' r → HasDerivAt v v' r →
      HasDerivAt (fun τ => G (x τ) (v τ) (v τ))
        (fderiv ℝ G (x r) x' (v r) (v r) + 2 * G (x r) (v r) v') r := by
    intro x v x' v' r hx hv
    have h1 : HasDerivAt (fun τ => G (x τ)) (fderiv ℝ G (x r) x') r := by
      have k := (dG (x r)).hasFDerivAt.comp_hasDerivAt r hx
      exact k
    have h2 := (h1.clm_apply hv).clm_apply hv
    refine h2.congr_deriv ?_
    simp only [ContinuousLinearMap.add_apply]
    rw [hsym (x r) v' (v r)]
    ring
  have geo : ∀ s t (h : E), HasDerivAt (fun τ => 2 * G (c s τ) (V (s, τ)) h)
      (fderiv ℝ G (c s t) h (V (s, t)) (V (s, t))) t := by
    intro s t h
    have := hgeo s t h
    simp only [vel_eq] at this
    exact this
  -- momentum applied to a moving vector
  have mom : ∀ s t (w : ℝ → E) (w' : E), HasDerivAt w w' t →
      HasDerivAt (fun τ => 2 * G (c s τ) (V (s, τ)) (w τ))
        (fderiv ℝ G (c s t) (w t) (V (s, t)) (V (s, t)) + 2 * G (c s t) (V (s, t)) w') t := by
    intro s t w w' hw
    have h1 : HasDerivAt (fun τ => G (c s τ)) (fderiv ℝ G (c s t) (V (s, t))) t := by
      have k := (dG (c s t)).hasFDerivAt.comp_hasDerivAt t (ct s t)
      exact k
    have hm := h1.clm_apply (Vt s t)
    have full := (hm.clm_apply hw).const_mul 2
    refine full.congr_deriv ?_
    have fixed := ((hm.clm_apply (hasDerivAt_const t (w t))).const_mul 2).unique (geo s t (w t))
    rw [map_zero, add_zero] at fixed
    rw [mul_add, fixed]
  set e : ℝ → ℝ → ℝ := fun s t => G (c s t) (V (s, t)) (V (s, t)) with he
  have et : ∀ s t, HasDerivAt (e s) 0 t := by
    intro s t
    have a := energy (c s) (fun τ => V (s, τ)) _ _ t (ct s t) (Vt s t)
    have b := mom s t (fun τ => V (s, τ)) _ (Vt s t)
    have b' : HasDerivAt (fun τ => 2 * e s τ)
        (fderiv ℝ G (c s t) (V (s, t)) (V (s, t)) (V (s, t))
          + 2 * G (c s t) (V (s, t)) (fderiv ℝ V (s, t) (0, 1))) t := b
    have u := (a.const_mul 2).unique b'
    refine a.congr_deriv ?_
    linarith
  have econst : ∀ s t, e s t = e s 0 := fun s t =>
    is_const_of_deriv_eq_zero (fun x => (et s x).differentiableAt) (fun x => (et s x).deriv) t 0
  -- derivative in the family direction
  set e' : ℝ → ℝ → ℝ := fun s t =>
    fderiv ℝ G (c s t) (W (s, t)) (V (s, t)) (V (s, t))
      + 2 * G (c s t) (V (s, t)) (fderiv ℝ W (s, t) (0, 1)) with he'
  have es : ∀ s t, HasDerivAt (fun σ => e σ t) (e' s t) s := fun s t =>
    energy (fun σ => c σ t) (fun σ => V (σ, t)) _ _ s (cs s t) (Vs s t)
  have cC : Continuous C := hC2.continuous
  have cV : Continuous V := V1.continuous
  have cW : Continuous W := W1.continuous
  have cG : Continuous G := hG1.continuous
  have cDG : Continuous (fderiv ℝ G) := hG1.continuous_fderiv one_ne_zero
  have cDW : Continuous (fun p => fderiv ℝ W p (0, 1)) :=
    (W1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ce : Continuous fun p : ℝ × ℝ => e p.1 p.2 :=
    ((cG.comp cC).clm_apply cV).clm_apply cV
  have ce' : Continuous fun p : ℝ × ℝ => e' p.1 p.2 := by
    refine Continuous.add ?_ (continuous_const.mul (((cG.comp cC).clm_apply cV).clm_apply cDW))
    exact (((cDG.comp cC).clm_apply cW).clm_apply cV).clm_apply cV
  have cet : ∀ s, Continuous (e s) := fun s => ce.comp (Continuous.prodMk_right s)
  have ce't : ∀ s, Continuous (e' s) := fun s => ce'.comp (Continuous.prodMk_right s)
  have Wper : ∀ s, W (s, 1) = W (s, 0) := by
    intro s
    have h1 : (fun σ => c σ 1) = fun σ => c σ 0 := by
      funext σ; simpa using hper σ 0
    have := cs s 1
    rw [h1] at this
    exact this.unique (cs s 0)
  have Vper : ∀ s, V (s, 1) = V (s, 0) := by
    intro s
    have h1 : HasDerivAt (fun τ => c s (τ + 1)) (V (s, 1)) 0 := by
      apply HasDerivAt.comp_add_const (f := c s) (x := (0:ℝ)) (a := (1:ℝ))
      rw [zero_add]; exact ct s 1
    have h2 : (fun τ => c s (τ + 1)) = c s := funext (hper s)
    rw [h2] at h1
    exact h1.unique (ct s 0)
  have zero : ∀ s, ∫ t in (0:ℝ)..1, e' s t = 0 := by
    intro s
    have d : ∀ t, HasDerivAt (fun τ => 2 * G (c s τ) (V (s, τ)) (W (s, τ))) (e' s t) t :=
      fun t => mom s t (fun τ => W (s, τ)) _ (Wt s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
      ((ce't s).intervalIntegrable _ _)]
    have c1 : c s 1 = c s 0 := by simpa using hper s 0
    rw [c1, Vper, Wper, sub_self]
  set A : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..1, e s t with hA
  have dA : ∀ s, HasDerivAt A 0 s := by
    intro s
    have K : IsCompact (Metric.closedBall s 1 ×ˢ Icc (0:ℝ) 1) :=
      (isCompact_closedBall s 1).prod isCompact_Icc
    obtain ⟨M, hM⟩ := K.exists_bound_of_continuousOn ce'.continuousOn
    have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := e) (F' := e') (x₀ := s) (a := 0) (b := 1) (bound := fun _ => M)
      (s := Metric.ball s 1) (μ := volume) (Metric.ball_mem_nhds s one_pos)
      (Filter.Eventually.of_forall fun σ => (cet σ).aestronglyMeasurable)
      ((cet s).intervalIntegrable _ _) (ce't s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ht σ hσ => hM (σ, t)
        ⟨Metric.ball_subset_closedBall hσ, by
          rw [uIoc_of_le (zero_le_one' ℝ)] at ht
          exact Ioc_subset_Icc_self ht⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ σ _ => es σ t)
    have h := this.2
    rw [zero s] at h
    exact h
  have Ae : ∀ s, A s = e s 0 := by
    intro s
    have : A s = ∫ _ in (0:ℝ)..1, e s 0 := by
      exact intervalIntegral.integral_congr fun t _ => econst s t
    rw [this]; simp
  have Aconst : A s₁ = A s₂ :=
    is_const_of_deriv_eq_zero (fun x => (dA x).differentiableAt) (fun x => (dA x).deriv) s₁ s₂
  unfold vel
  rw [vel_eq, vel_eq]
  change e s₁ t₁ = e s₂ t₂
  rw [econst s₁ t₁, econst s₂ t₂, ← Ae, ← Ae, Aconst]

end OMA.P132245

theorem OMA.solution : type_of% @OMA.S_mo_132245.main := by
  intro E _ _ G c hG hsym hc hper hgeo s₁ t₁ s₂ t₂
  exact OMA.P132245.solve G c hG hsym hc hper hgeo s₁ t₁ s₂ t₂
