import OMAStatements.S_mo_369299
import Mathlib

namespace M369299

open Set
open scoped NNReal Topology

lemma gb_lin (K ε x : ℝ) : gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  by_cases hK : K = 0
  · simp [gronwallBound_K0, hK]
  · simp only [gronwallBound_of_K_ne_0 hK]; ring

lemma gb_nonneg (K x : ℝ) (hK : 0 ≤ K) (hx : 0 ≤ x) : 0 ≤ gronwallBound 0 K 1 x := by
  have := gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one hK hx
  simpa [gronwallBound_x0] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {τ : ℝ} (hτ : 0 < τ) {v : E → C(Icc (0 : ℝ) τ, E)} {K : ℝ≥0}

lemma pt_lip (hK : LipschitzWith K v) (a b : E) (t : Icc (0 : ℝ) τ) :
    ‖v a t - v b t‖ ≤ K * ‖a - b‖ := by
  have h1 := hK.dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 : ‖(v a - v b) t‖ ≤ ‖v a - v b‖ := ContinuousMap.norm_coe_le_norm _ _
  simp only [ContinuousMap.sub_apply] at h2
  linarith

lemma joint (hK : LipschitzWith K v) : Continuous (fun p : Icc (0 : ℝ) τ × E => v p.2 p.1) :=
  continuous_eval.comp ((hK.continuous.comp continuous_snd).prodMk continuous_fst)

lemma fderiv_bound (hK : LipschitzWith K v) (t : Icc (0 : ℝ) τ) (z : E) :
    ‖fderiv ℝ (fun z => v z t) z‖ ≤ K := by
  apply norm_fderiv_le_of_lipschitz
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  exact pt_lip hK a b t

/-- uniform remainder estimate along one trajectory -/
lemma remainder (hK : LipschitzWith K v)
    (hC1 : ∀ t : Icc (0 : ℝ) τ, ContDiff ℝ 1 (fun z : E => v z t))
    (hcont : Continuous (fun p : Icc (0 : ℝ) τ × E => fderiv ℝ (fun z => v z p.1) p.2))
    (γ : C(Icc (0 : ℝ) τ, E)) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ t : Icc (0 : ℝ) τ, ∀ a : E, ‖a - γ t‖ < δ →
      ‖v a t - v (γ t) t - fderiv ℝ (fun z => v z t) (γ t) (a - γ t)‖ ≤ η * ‖a - γ t‖ := by
  let f : E → Icc (0 : ℝ) τ → (E →L[ℝ] E) := fun b t => fderiv ℝ (fun z => v z t) (γ t + b)
  have hf : ContinuousOn (Function.uncurry f) (univ ×ˢ univ) := by
    apply Continuous.continuousOn
    have : Function.uncurry f = (fun p : Icc (0 : ℝ) τ × E => fderiv ℝ (fun z => v z p.1) p.2) ∘
        (fun q : E × Icc (0 : ℝ) τ => (q.2, γ q.2 + q.1)) := rfl
    rw [this]
    exact hcont.comp (continuous_snd.prodMk ((γ.continuous.comp continuous_snd).add continuous_fst))
  obtain ⟨V, hV, hVu⟩ := isCompact_univ.mem_uniformity_of_prod hf (mem_univ (0 : E))
    (Metric.dist_mem_uniformity hη)
  rw [nhdsWithin_univ] at hV
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, hδ, fun t a ha => ?_⟩
  have hdiff : ∀ z ∈ Metric.ball (γ t) δ, DifferentiableAt ℝ (fun z => v z t) z :=
    fun z _ => ((hC1 t).differentiable one_ne_zero) z
  have hbd : ∀ z ∈ Metric.ball (γ t) δ,
      ‖fderiv ℝ (fun z => v z t) z - fderiv ℝ (fun z => v z t) (γ t)‖ ≤ η := by
    intro z hz
    have hzV : z - γ t ∈ V := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]; rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz)
    have := hVu (z - γ t) hzV t (mem_univ _)
    simp only [f, add_sub_cancel, add_zero, Set.mem_setOf_eq] at this
    rw [← dist_eq_norm]; exact this.le
  have := (convex_ball (γ t) δ).norm_image_sub_le_of_norm_fderiv_le' hdiff hbd
    (Metric.mem_ball_self hδ) (by rw [Metric.mem_ball, dist_eq_norm]; exact ha)
  exact this

end M369299

theorem OMA.solution : type_of% @OMA.S_mo_369299.main := by
  intro E _ _ _ τ hτ v hKex hC1 hcont X Y c hX hY x
  obtain ⟨K, hK⟩ := hKex
  have hc : ∀ t ∈ Set.Icc (0 : ℝ) τ, (c t : ℝ) = t := fun t ht => by
    simp only [c, Set.projIcc_of_mem _ ht]
  have hcc : Continuous c := continuous_projIcc
  let g : E → ℝ → E := fun y s => v (X y (c s)) (c s)
  have hg : ∀ y, Continuous (g y) := fun y =>
    (M369299.joint hK).comp (hcc.prodMk ((X y).continuous.comp hcc))
  have hFX : ∀ y t, t ∈ Set.Icc (0 : ℝ) τ → X y (c t) = y + ∫ s in (0 : ℝ)..t, g y s := by
    intro y t ht; rw [hX y (c t), hc t ht]
  have hdX : ∀ y t, HasDerivAt (fun t => y + ∫ s in (0 : ℝ)..t, g y s) (g y t) t :=
    fun y t => ((hg y).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y
  let A : ℝ → E →L[ℝ] E := fun s => fderiv ℝ (fun z => v z (c s)) (X x (c s))
  have hA : Continuous A := hcont.comp (hcc.prodMk ((X x).continuous.comp hcc))
  let B : ℝ → E →L[ℝ] E := fun s => (A s).comp (Y x (c s))
  have hB : Continuous B := hA.clm_comp ((Y x).continuous.comp hcc)
  have hFY : ∀ t ∈ Set.Icc (0 : ℝ) τ,
      Y x (c t) = ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, B s := by
    intro t ht; rw [hY x (c t), hc t ht]
  have hdY : ∀ (h : E) t, HasDerivAt
      (fun t => (ContinuousLinearMap.id ℝ E + ∫ s in (0 : ℝ)..t, B s) h) (B t h) t := by
    intro h t
    have := (((hB.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
      (ContinuousLinearMap.id ℝ E))).clm_apply (hasDerivAt_const t h)
    simpa using this
  let D : E →L[ℝ] C(Set.Icc (0 : ℝ) τ, E) := LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => Y x t h, (Y x).continuous.clm_apply continuous_const⟩
      map_add' := by intro a b; ext t; simp
      map_smul' := by intro r a; ext t; simp }
    ‖Y x‖ (fun h => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      exact ((Y x t).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)))
  refine ⟨D, ?_, fun h t => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set M := Real.exp (K * τ) with hMdef
  set G := gronwallBound 0 K 1 τ with hGdef
  have hG : 0 ≤ G := M369299.gb_nonneg K τ K.2 hτ.le
  have hM : 0 < M := Real.exp_pos _
  set η := ε / (M * G + 1) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hrem⟩ := M369299.remainder hK hC1 hcont (X x) η hη
  filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hδ hM)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hhM : ‖h‖ * M < δ := by rwa [lt_div_iff₀ hM] at hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  let f1 : ℝ → E := fun s => (x + h + ∫ u in (0 : ℝ)..s, g (x + h) u) - (x + ∫ u in (0 : ℝ)..s, g x u)
  have hdf1 : ∀ s, HasDerivAt f1 (g (x + h) s - g x s) s := fun s => (hdX (x + h) s).sub (hdX x s)
  have hf1X : ∀ s ∈ Set.Icc (0 : ℝ) τ, f1 s = X (x + h) (c s) - X x (c s) := by
    intro s hs; rw [hFX _ _ hs, hFX _ _ hs]
  have hf1 : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖f1 s‖ ≤ ‖h‖ * M := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := f1)
      (f' := fun s => g (x + h) s - g x s) (δ := ‖h‖) (K := K) (ε := 0) (a := 0) (b := τ)
      (fun s _ => (hdf1 s).continuousAt.continuousWithinAt)
      (fun s _ => (hdf1 s).hasDerivWithinAt)
      (by simp [f1])
      (fun s hs => by
        rw [add_zero, hf1X s (Set.Ico_subset_Icc_self hs)]
        exact M369299.pt_lip hK _ _ _)
    intro s hs
    have h1 := this s hs
    rw [gronwallBound_ε0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.2)) (norm_nonneg _))
  let e : ℝ → E := fun s => f1 s - (ContinuousLinearMap.id ℝ E + ∫ u in (0 : ℝ)..s, B u) h
  have hde : ∀ s, HasDerivAt e (g (x + h) s - g x s - B s h) s := fun s => (hdf1 s).sub (hdY h s)
  have he : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖e s‖ ≤ (η * (‖h‖ * M)) * G := by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := e)
      (f' := fun s => g (x + h) s - g x s - B s h) (δ := 0) (K := K) (ε := η * (‖h‖ * M))
      (a := 0) (b := τ)
      (fun s _ => (hde s).continuousAt.continuousWithinAt)
      (fun s _ => (hde s).hasDerivWithinAt)
      (by simp [e, f1])
      (fun s hs => by
        have hs' := Set.Ico_subset_Icc_self hs
        have hes : e s = (X (x + h) (c s) - X x (c s)) - Y x (c s) h := by
          simp only [e]; rw [hf1X s hs', hFY s hs']
        have hsplit : g (x + h) s - g x s - B s h =
            (v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) - A s (X (x + h) (c s) - X x (c s)))
              + A s (e s) := by
          rw [hes]
          simp only [g, B, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hsplit]
        have hsm : ‖X (x + h) (c s) - X x (c s)‖ < δ := by
          rw [← hf1X s hs']; exact lt_of_le_of_lt (hf1 s hs') hhM
        have h1 := hrem (c s) (X (x + h) (c s)) hsm
        have h2 : ‖A s (e s)‖ ≤ K * ‖e s‖ :=
          ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
            (M369299.fderiv_bound hK _ _) (norm_nonneg _))
        have h3 : ‖X (x + h) (c s) - X x (c s)‖ ≤ ‖h‖ * M := by
          rw [← hf1X s hs']; exact hf1 s hs'
        calc _ ≤ ‖v (X (x + h) (c s)) (c s) - v (X x (c s)) (c s) - A s (X (x + h) (c s) - X x (c s))‖
              + ‖A s (e s)‖ := norm_add_le _ _
          _ ≤ η * ‖X (x + h) (c s) - X x (c s)‖ + K * ‖e s‖ := add_le_add h1 h2
          _ ≤ η * (‖h‖ * M) + K * ‖e s‖ := by gcongr
          _ = K * ‖e s‖ + η * (‖h‖ * M) := by ring)
    intro s hs
    have h1 := this s hs
    rw [M369299.gb_lin, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one K.2 hs.2
  have ht : ((t : ℝ)) ∈ Set.Icc (0 : ℝ) τ := t.2
  have hct : c t = t := by simp [c]
  have hfinal : (X (x + h) - X x - D h) t = e t := by
    simp only [e, ContinuousMap.sub_apply]
    rw [hf1X t ht, hct]
    have : (D h) t = Y x t h := rfl
    rw [this, ← hFY t ht, hct]
  rw [hfinal]
  refine (he t ht).trans ?_
  have : η * (M * G) ≤ ε := by
    rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hM.le hG]
  calc η * (‖h‖ * M) * G = (η * (M * G)) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)

