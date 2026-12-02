import OMAStatements.S_mo_482613
import Mathlib

namespace OMA.P_mo_482613

open MeasureTheory SchwartzMap Real Complex
open scoped FourierTransform RealInnerProductSpace ContDiff

/-- a smooth bump around -3/2, supported in the ball of radius 1/4 -/
noncomputable def bump : ContDiffBump (-(3 / 2 : ℝ)) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def bc : ℝ → ℂ := fun t => ((bump t : ℝ) : ℂ)

lemma bc_hasCompactSupport : HasCompactSupport bc :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma bc_smooth : ContDiff ℝ ∞ bc :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma bc_eq_zero {t : ℝ} (ht : -1 ≤ t) : bc t = 0 := by
  have : bump t = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    show (1 / 4 : ℝ) ≤ _
    linarith
  simp [bc, this]

lemma bc_center : bc (-(3 / 2)) = 1 := by
  have : bump (-(3 / 2)) = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by
    show (0 : ℝ) ≤ 1 / 8
    norm_num))
  simp [bc, this]

noncomputable def bS : 𝓢(ℝ, ℂ) := bc_hasCompactSupport.toSchwartzMap bc_smooth

lemma bS_apply (t : ℝ) : bS t = bc t := rfl

/-- a Schwartz function whose Fourier transform is the bump -/
noncomputable def hS : 𝓢(ℝ, ℂ) := 𝓕⁻ bS

lemma fourier_hS (t : ℝ) : 𝓕 (hS : ℝ → ℂ) t = bc t := by
  rw [← SchwartzMap.fourier_coe, hS, FourierInvPair.fourier_fourierInv_eq]
  rfl

lemma hS_ne : ∃ t, hS t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 : (hS : ℝ → ℂ) = 0 := funext hcon
  have := fourier_hS (-(3 / 2))
  rw [h0, bc_center] at this
  simp [Real.fourier_eq] at this

/-- the two factors -/
noncomputable def G : Fin 2 → ℝ → ℂ := ![bc, (hS : ℝ → ℂ)]

lemma G_integrable (i : Fin 2) : Integrable (G i) := by
  fin_cases i
  · exact bS.integrable
  · exact hS.integrable

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def F : E2 → ℂ := fun x => bc (x 0) * hS (x 1)

lemma F_eq (x : E2) : F x = ∏ i, G i (x i) := by
  simp [F, G, Fin.prod_univ_two]

lemma F_integrable : Integrable F := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have := Integrable.fintype_prod (f := G) (μ := fun _ => volume) G_integrable
  simpa [Function.comp_def, F_eq, volume_pi] using this

lemma F_continuous : Continuous F := by
  unfold F
  have h1 : Continuous fun x : E2 => x 0 := by fun_prop
  have h2 : Continuous fun x : E2 => x 1 := by fun_prop
  exact (bS.continuous.comp h1).mul (hS.continuous.comp h2)

lemma F_temperate : F.HasTemperateGrowth := by
  have h1 : (fun x : E2 => bc (x 0)) = (bS : ℝ → ℂ) ∘ (EuclideanSpace.proj (0 : Fin 2)) := rfl
  have h2 : (fun x : E2 => hS (x 1)) = (hS : ℝ → ℂ) ∘ (EuclideanSpace.proj (1 : Fin 2)) := rfl
  have t1 : (fun x : E2 => bc (x 0)).HasTemperateGrowth := by
    rw [h1]
    exact bS.hasTemperateGrowth.comp (ContinuousLinearMap.hasTemperateGrowth _)
  have t2 : (fun x : E2 => hS (x 1)).HasTemperateGrowth := by
    rw [h2]
    exact hS.hasTemperateGrowth.comp (ContinuousLinearMap.hasTemperateGrowth _)
  exact t1.mul t2

lemma fourier_F (ξ : E2) : 𝓕 F ξ = 𝓕 bc (ξ 0) * 𝓕 (hS : ℝ → ℂ) (ξ 1) := by
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have key := integral_fintype_prod_volume_eq_prod
    (f := fun i (v : ℝ) => Complex.exp (↑(-2 * π * v * ξ i) * Complex.I) * G i v)
  simp only [Fin.prod_univ_two] at key
  have e : ∀ v : Fin 2 → ℝ,
      cexp (↑(-2 * π * ⟪(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) v, ξ⟫) * I) •
        F ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) v)
      = cexp (↑(-2 * π * v 0 * ξ 0) * I) * G 0 (v 0) *
        (cexp (↑(-2 * π * v 1 * ξ 1) * I) * G 1 (v 1)) := by
    intro v
    simp only [MeasurableEquiv.toLp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, smul_eq_mul, F, G]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((-2 * π * (ξ 0 * v 0 + ξ 1 * v 1) : ℝ) : ℂ) * I
        = (↑(-2 * π * v 0 * ξ 0) * I) + (↑(-2 * π * v 1 * ξ 1) * I) by push_cast; ring,
      Complex.exp_add]
    ring
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [key]
  rfl

lemma fourier_F_zero {ξ : E2} (h : 0 < ξ 1) : 𝓕 F ξ = 0 := by
  rw [fourier_F, fourier_hS, bc_eq_zero (by linarith), mul_zero]

noncomputable def C : ConvexCone ℝ E2 where
  carrier := {x | 0 < x 0 ∧ 0 < x 1}
  smul_mem' c hc x hx := by
    simp only [Set.mem_setOf_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨mul_pos hc hx.1, mul_pos hc hx.2⟩
  add_mem' x hx y hy := by
    simp only [Set.mem_setOf_eq, PiLp.add_apply] at hx hy ⊢
    exact ⟨add_pos hx.1 hy.1, add_pos hx.2 hy.2⟩

lemma C_open : IsOpen (C : Set E2) := by
  show IsOpen ({x : E2 | 0 < EuclideanSpace.proj (0 : Fin 2) x} ∩
    {x : E2 | 0 < EuclideanSpace.proj (1 : Fin 2) x})
  exact (isOpen_lt continuous_const (EuclideanSpace.proj _).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj _).continuous)

end OMA.P_mo_482613

open OMA.P_mo_482613 MeasureTheory SchwartzMap in
theorem OMA.solution : type_of% @OMA.S_mo_482613.main := by
  refine ⟨2, F, F_temperate.toTemperedDistribution volume, C, F_integrable.locallyIntegrable,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro φ _
    simp [Function.HasTemperateGrowth.toTemperedDistribution_apply volume, smul_eq_mul]
  · intro hae
    have hF0 : F = 0 := (F_continuous.ae_eq_iff_eq volume continuous_const).1 hae
    obtain ⟨t, ht⟩ := hS_ne
    have := congrFun hF0 (WithLp.toLp 2 ![-(3 / 2), t])
    simp [F, bc_center, ht] at this
  · rw [C_open.interior_eq]
    exact ⟨WithLp.toLp 2 ![1, 1], by
      show (0 : ℝ) < _ ∧ (0 : ℝ) < _
      simp⟩
  · intro x hx
    have hx' : 0 < x 0 ∧ 0 < x 1 := hx
    simp [F, bc_eq_zero (show (-1 : ℝ) ≤ x 0 by linarith [hx'.1])]
  · intro φ hφ
    rw [TemperedDistribution.fourier_apply,
      Function.HasTemperateGrowth.toTemperedDistribution_apply volume,
      SchwartzMap.fourier_coe]
    have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ E2) (e := Real.fourierChar) (f := (φ : E2 → ℂ)) (g := F)
      Real.continuous_fourierChar
      (show Continuous fun p : E2 × E2 => inner ℝ p.1 p.2 from continuous_fst.inner continuous_snd)
      φ.integrable F_integrable
    have hflip : (innerₗ E2).flip = innerₗ E2 := by
      ext x y
      simp
    rw [hflip] at key
    change ∫ ξ, (VectorFourier.fourierIntegral
      Real.fourierChar volume (innerₗ E2) (φ : E2 → ℂ) ξ) • F ξ = 0
    rw [key]
    have : ∀ x, φ x • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E2) F x = 0 := by
      intro x
      by_cases hx : φ x = 0
      · simp [hx]
      · have hxC : x ∈ (C : Set E2) := by
          rw [← C_open.interior_eq]
          exact hφ (subset_tsupport _ hx)
        have hx1 : 0 < x 1 := hxC.2
        have := fourier_F_zero hx1
        rw [smul_eq_mul, show VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E2) F x
          = FourierTransform.fourier F x from rfl, this, mul_zero]
    exact (integral_congr_ae (ae_of_all _ this)).trans (integral_zero _ _)
