import OMAReductions.R_mo_375198_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of `OMA.R_mo_375198_R1.H1`

Ambient Riemannian isometries preserve the area of smoothly embedded tori in `S × S¹`.
Given `AreCongruent g f h` with ambient isometry `A` and `A '' range f = range h`:
1. `A` preserves `torusArea` directly by the chain rule and metric invariance.
2. Since `f` and `h` are smooth embeddings with `A '' range f = range h`, there is a smooth
   diffeomorphism `Φ : Circle × Circle ≃ₘ^∞ Circle × Circle` with `h ∘ Φ = A ∘ f`.
3. On the open full-measure square `Q = (0, 2π) × (0, 2π)`, `toAngles ∘ Φ ∘ fromAngles` is a
   smooth diffeomorphism between open full-measure subsets `U, V ⊆ Q` (whose complements in `Q`
   have Lebesgue measure zero as differentiable images of coordinate lines).
4. The change-of-variables formula `integral_image_eq_integral_abs_det_fderiv_smul` and the
   2×2 Gram determinant identity give `torusArea g (h ∘ Φ) = torusArea g h`.
-/

open OMA.S_mo_375198 OMA.R_mo_375198_R1 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace OMA.P_mo_375198_R1_H1

noncomputable section

private lemma contMDiff_coe_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

private lemma contMDiff_fromAngles :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) TorusModel ∞ fromAngles :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

private def areaIntegrand
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (f : Circle × Circle → S × Circle) (a : ℝ × ℝ) : ℝ :=
  let p := f (fromAngles a)
  let D := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a
  let v := D (1, 0)
  let w := D (0, 1)
  Real.sqrt (productInner g p v v * productInner g p w w - productInner g p v w ^ 2)

private lemma torusArea_eq_integral_areaIntegrand
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (f : Circle × Circle → S × Circle) :
    torusArea g f =
      ∫ a in (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)), areaIntegrand g f a :=
  rfl

private lemma torusArea_comp_isometry
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S)
    (A : Diffeomorph SurfaceCircleModel SurfaceCircleModel (S × Circle) (S × Circle) ∞)
    (hA : ∀ p v w,
      let D := mfderiv SurfaceCircleModel SurfaceCircleModel A p
      productInner g (A p) (D v) (D w) = productInner g p v w)
    (f : Circle × Circle → S × Circle)
    (hf : ContMDiff TorusModel SurfaceCircleModel ∞ f) :
    torusArea g (A ∘ f) = torusArea g f := by
  rw [torusArea_eq_integral_areaIntegrand, torusArea_eq_integral_areaIntegrand]
  congr 1
  ext a
  unfold areaIntegrand
  have hfa : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a :=
    (hf.comp contMDiff_fromAngles).mdifferentiableAt (by simp)
  have hAd : MDifferentiableAt SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a)) :=
    A.contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a =
      (mfderiv SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a) := by
    change mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (A ∘ (f ∘ fromAngles)) a = _
    exact mfderiv_comp a hAd hfa
  let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ) a := (1, 0)
  let e2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) a := (0, 1)
  have hv : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1 =
      mfderiv SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a e1) :=
    DFunLike.congr_fun hcomp e1
  have hw : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2 =
      mfderiv SurfaceCircleModel SurfaceCircleModel A (f (fromAngles a))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (f ∘ fromAngles) a e2) :=
    DFunLike.congr_fun hcomp e2
  dsimp only [Function.comp_apply]
  change Real.sqrt (productInner g (A (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1) *
    productInner g (A (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2) -
    productInner g (A (f (fromAngles a)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((A ∘ f) ∘ fromAngles) a e2) ^ 2) = _
  rw [hv, hw, hA, hA, hA]

private lemma contMDiff_lift_through_embedding
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {gMap h : Circle × Circle → S × Circle} {φ : Circle × Circle → Circle × Circle}
    (hg : ContMDiff TorusModel SurfaceCircleModel ∞ gMap)
    (hh : IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ h)
    (hcomp : ∀ x, h (φ x) = gMap x) :
    ContMDiff TorusModel TorusModel ∞ φ := by
  have hcont : Continuous φ := by
    rw [hh.isEmbedding.continuous_iff]
    have heq : h ∘ φ = gMap := funext hcomp
    rw [heq]
    exact hg.continuous
  intro x₀
  rcases hh.isImmersion with ⟨F, hF1, hF2, hF⟩
  have hy := hF (φ x₀)
  have hcod_mem : gMap x₀ ∈ hy.codChart.source := by
    rw [← hcomp x₀]
    exact hy.mem_codChart_source
  have hlocal : φ =ᶠ[nhds x₀]
      (fun x => hy.domChart.symm (Prod.fst (hy.equiv.symm (hy.codChart (gMap x))))) := by
    have hopen : IsOpen (φ ⁻¹' hy.domChart.source) :=
      hy.domChart.open_source.preimage hcont
    filter_upwards [hopen.mem_nhds hy.mem_domChart_source] with x hx
    have hmem : hy.domChart (φ x) ∈ (hy.domChart.extend TorusModel).target := by
      simp only [OpenPartialHomeomorph.extend, PartialEquiv.trans_target, Set.mem_inter_iff]
      exact ⟨TorusModel.map_source (by simp), hy.domChart.map_source hx⟩
    have hw := hy.writtenInCharts hmem
    have hchart : hy.codChart (gMap x) = hy.equiv (hy.domChart (φ x), 0) := by
      change hy.codChart (h (hy.domChart.symm (hy.domChart (φ x)))) = hy.equiv (hy.domChart (φ x), 0) at hw
      rw [hy.domChart.left_inv hx, hcomp x] at hw
      exact hw
    rw [hchart, hy.equiv.symm_apply_apply, hy.domChart.left_inv hx]
  have h1 : ContMDiffAt TorusModel SurfaceCircleModel ∞ gMap x₀ := hg.contMDiffAt
  have h2 : ContMDiffAt SurfaceCircleModel SurfaceCircleModel ∞ hy.codChart (gMap x₀) :=
    contMDiffAt_of_mem_maximalAtlas hy.codChart_mem_maximalAtlas hcod_mem
  let proj : (Coordinates × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) F).comp
      hy.equiv.symm.toContinuousLinearMap
  have h3 : ContMDiffAt SurfaceCircleModel TorusModel ∞
      (fun z : ModelProd Coordinates (EuclideanSpace ℝ (Fin 1)) =>
        TorusModel.symm (proj (SurfaceCircleModel z)))
      (hy.codChart (gMap x₀)) := by
    rw [contMDiffAt_iff]
    refine ⟨proj.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞ proj _ _
    exact proj.contDiff.contDiffAt.contDiffWithinAt
  have hpt : TorusModel.symm (proj (SurfaceCircleModel (hy.codChart (gMap x₀)))) =
      hy.domChart (φ x₀) := by
    have hmem : hy.domChart (φ x₀) ∈ (hy.domChart.extend TorusModel).target := by
      simp only [OpenPartialHomeomorph.extend, PartialEquiv.trans_target, Set.mem_inter_iff]
      exact ⟨TorusModel.map_source (by simp), hy.domChart.map_source hy.mem_domChart_source⟩
    have hw := hy.writtenInCharts hmem
    have hchart : hy.codChart (gMap x₀) = hy.equiv (hy.domChart (φ x₀), 0) := by
      change hy.codChart (h (hy.domChart.symm (hy.domChart (φ x₀)))) =
        hy.equiv (hy.domChart (φ x₀), 0) at hw
      rw [hy.domChart.left_inv hy.mem_domChart_source, hcomp x₀] at hw
      exact hw
    change Prod.fst (hy.equiv.symm (hy.codChart (gMap x₀))) = hy.domChart (φ x₀)
    rw [hchart, hy.equiv.symm_apply_apply]
  have h4 : ContMDiffAt TorusModel TorusModel ∞ hy.domChart.symm
      (TorusModel.symm (proj (SurfaceCircleModel (hy.codChart (gMap x₀))))) := by
    rw [hpt]
    exact contMDiffAt_symm_of_mem_maximalAtlas hy.domChart_mem_maximalAtlas
      (hy.domChart.map_source hy.mem_domChart_source)
  have h12 : ContMDiffAt TorusModel SurfaceCircleModel ∞ (hy.codChart ∘ gMap) x₀ :=
    h2.comp x₀ h1
  have h123 : ContMDiffAt TorusModel TorusModel ∞
      ((fun z : ModelProd Coordinates (EuclideanSpace ℝ (Fin 1)) =>
        TorusModel.symm (proj (SurfaceCircleModel z))) ∘ (hy.codChart ∘ gMap)) x₀ :=
    h3.comp x₀ h12
  have hsmooth : ContMDiffAt TorusModel TorusModel ∞
      (hy.domChart.symm ∘
        ((fun z : ModelProd Coordinates (EuclideanSpace ℝ (Fin 1)) =>
          TorusModel.symm (proj (SurfaceCircleModel z))) ∘ (hy.codChart ∘ gMap))) x₀ :=
    h4.comp x₀ h123
  exact hsmooth.congr_of_eventuallyEq hlocal

private lemma exists_diffeomorph_of_congruent
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {f h : Circle × Circle → S × Circle}
    (hf : IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ f)
    (hh : IsSmoothEmbedding TorusModel SurfaceCircleModel ∞ h)
    (A : Diffeomorph SurfaceCircleModel SurfaceCircleModel (S × Circle) (S × Circle) ∞)
    (himg : A '' range f = range h) :
    ∃ Φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞,
      ∀ x, h (Φ x) = A (f x) := by
  have hex_phi : ∀ x, ∃ y, h y = A (f x) := by
    intro x
    have hmem : A (f x) ∈ range h := by
      rw [← himg]
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
    exact hmem
  choose φ hφ using hex_phi
  have hex_psi : ∀ y, ∃ x, f x = A.symm (h y) := by
    intro y
    have hmem : h y ∈ A '' range f := by
      rw [himg]
      exact ⟨y, rfl⟩
    rcases hmem with ⟨z, ⟨x, rfl⟩, hzx⟩
    refine ⟨x, ?_⟩
    rw [← hzx, A.symm_apply_apply]
  choose ψ hψ using hex_psi
  have hleft : Function.LeftInverse ψ φ := by
    intro x
    apply hf.isEmbedding.injective
    rw [hψ (φ x), hφ x, A.symm_apply_apply]
  have hright : Function.RightInverse ψ φ := by
    intro y
    apply hh.isEmbedding.injective
    rw [hφ (ψ y), hψ y, A.apply_symm_apply]
  have hφ_smooth : ContMDiff TorusModel TorusModel ∞ φ :=
    contMDiff_lift_through_embedding (A.contMDiff.comp hf.contMDiff) hh hφ
  have hψ_smooth : ContMDiff TorusModel TorusModel ∞ ψ :=
    contMDiff_lift_through_embedding (A.symm.contMDiff.comp hh.contMDiff) hf hψ
  refine ⟨⟨⟨φ, ψ, hleft, hright⟩, hφ_smooth, hψ_smooth⟩, hφ⟩

private def toAngle (z : Circle) : ℝ := Complex.arg (-(z : ℂ)) + Real.pi

private def toAngles (p : Circle × Circle) : ℝ × ℝ := (toAngle p.1, toAngle p.2)

private lemma neg_mem_slitPlane_of_ne_one {z : Circle} (hz : z ≠ 1) :
    -(z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have hre_le : (-(z : ℂ)).re ≤ 0 := hnot.1
  have him_eq : (-(z : ℂ)).im = 0 := hnot.2
  have hre : 0 ≤ (z : ℂ).re := by simpa using hre_le
  have him : (z : ℂ).im = 0 := by simpa using him_eq
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hns : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    simpa [Complex.normSq_apply, sq] using hns
  rw [him, zero_pow two_ne_zero, add_zero] at hsq
  have hre1 : (z : ℂ).re = 1 := by nlinarith
  apply hz
  apply Subtype.ext
  apply Complex.ext
  · simpa using hre1
  · simpa using him

private lemma toAngle_mem_Ioo {z : Circle} (hz : z ≠ 1) :
    toAngle z ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
  unfold toAngle
  have hlt1 : -Real.pi < Complex.arg (-(z : ℂ)) := Complex.neg_pi_lt_arg _
  have hle2 : Complex.arg (-(z : ℂ)) ≤ Real.pi := Complex.arg_le_pi _
  have hne2 : Complex.arg (-(z : ℂ)) ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi (neg_mem_slitPlane_of_ne_one hz)
  have hlt2 : Complex.arg (-(z : ℂ)) < Real.pi := lt_of_le_of_ne hle2 hne2
  constructor <;> linarith

private lemma circleExp_toAngle (z : Circle) :
    Circle.exp (toAngle z) = z := by
  apply Subtype.ext
  unfold toAngle
  change Complex.exp (((Complex.arg (-(z : ℂ)) + Real.pi : ℝ) : ℂ) * Complex.I) = (z : ℂ)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have hnorm : ‖-(z : ℂ)‖ = 1 := by simp [Circle.norm_coe]
  have harg := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [hnorm, Complex.ofReal_one, one_mul] at harg
  rw [harg]
  ring

private lemma toAngle_circleExp {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    toAngle (Circle.exp t) = t := by
  unfold toAngle
  have hneg : -(Circle.exp t : ℂ) = Complex.exp (((t - Real.pi : ℝ) : ℂ) * Complex.I) := by
    change -Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp (((t - Real.pi : ℝ) : ℂ) * Complex.I)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [hneg, ← Complex.log_im]
  have him1 : -Real.pi < (((t - Real.pi : ℝ) : ℂ) * Complex.I).im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith [ht.1]
  have him2 : (((t - Real.pi : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith [ht.2]
  rw [Complex.log_exp him1 him2]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero]
  ring

private lemma circleExp_ne_one_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Circle.exp t ≠ 1 := by
  intro heq
  have harg := toAngle_circleExp ht
  rw [heq] at harg
  unfold toAngle at harg
  have hneg1 : -((1 : Circle) : ℂ) = -1 := by simp
  rw [hneg1, Complex.arg_neg_one] at harg
  linarith [ht.2]

private lemma contMDiffAt_toAngle {z : Circle} (hz : z ≠ 1) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ toAngle z := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (-(z : ℂ)) :=
    (Complex.contDiffAt_log (neg_mem_slitPlane_of_ne_one hz)).restrict_scalars ℝ
  have harg : ContDiffAt ℝ ∞ Complex.arg (-(z : ℂ)) := by
    have heq : Complex.arg = fun w : ℂ => Complex.imCLM (Complex.log w) := by
      ext w
      exact (Complex.log_im w).symm
    rw [heq]
    exact Complex.imCLM.contDiff.contDiffAt.comp (-(z : ℂ)) hlog
  have hadd : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.arg (-w) + Real.pi) (z : ℂ) :=
    (harg.comp (z : ℂ) contDiff_neg.contDiffAt).add contDiffAt_const
  exact hadd.contMDiffAt.comp z contMDiff_coe_circle.contMDiffAt

private lemma contMDiffAt_toAngles {p : Circle × Circle} (hp1 : p.1 ≠ 1) (hp2 : p.2 ≠ 1) :
    ContMDiffAt TorusModel 𝓘(ℝ, ℝ × ℝ) ∞ toAngles p :=
  ((contMDiffAt_toAngle hp1).comp p contMDiffAt_fst).prodMk_space
    ((contMDiffAt_toAngle hp2).comp p contMDiffAt_snd)

private lemma productInner_symm
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (u v : TangentSpace SurfaceCircleModel p) :
    productInner g p u v = productInner g p v u :=
  congrArg₂ (· + ·) (g.symm p.1 u.1 v.1) (real_inner_comm _ _)

private lemma productInner_add_left
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (u₁ u₂ v : TangentSpace SurfaceCircleModel p) :
    productInner g p (u₁ + u₂) v = productInner g p u₁ v + productInner g p u₂ v := by
  have h1 : g.inner p.1 (u₁ + u₂).1 v.1 = g.inner p.1 u₁.1 v.1 + g.inner p.1 u₂.1 v.1 :=
    DFunLike.congr_fun (map_add (g.inner p.1) u₁.1 u₂.1) v.1
  have h2 : @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 (u₁ + u₂).2)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 v.2) =
      @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 u₁.2)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 v.2) +
      @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 u₂.2)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 v.2) :=
    (congrArg (fun x : ℂ => @inner ℝ ℂ _ x _) (map_add _ u₁.2 u₂.2)).trans (inner_add_left _ _ _)
  exact (congrArg₂ (· + ·) h1 h2).trans (add_add_add_comm _ _ _ _)

private lemma productInner_smul_left
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (c : ℝ) (u v : TangentSpace SurfaceCircleModel p) :
    productInner g p (c • u) v = c * productInner g p u v := by
  have h1 : g.inner p.1 (c • u).1 v.1 = c * g.inner p.1 u.1 v.1 :=
    DFunLike.congr_fun (map_smul (g.inner p.1) c u.1) v.1
  have h2 : @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 (c • u).2)
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 v.2) =
      c * @inner ℝ ℂ _ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 u.2)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.2 v.2) :=
    (congrArg (fun x : ℂ => @inner ℝ ℂ _ x _) (map_smul _ c u.2)).trans (real_inner_smul_left _ _ _)
  exact (congrArg₂ (· + ·) h1 h2).trans (mul_add c _ _).symm

private lemma productInner_add_right
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (u v₁ v₂ : TangentSpace SurfaceCircleModel p) :
    productInner g p u (v₁ + v₂) = productInner g p u v₁ + productInner g p u v₂ := by
  rw [productInner_symm, productInner_add_left, productInner_symm g p v₁ u,
    productInner_symm g p v₂ u]

private lemma productInner_smul_right
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (c : ℝ) (u v : TangentSpace SurfaceCircleModel p) :
    productInner g p u (c • v) = c * productInner g p u v := by
  rw [productInner_symm, productInner_smul_left, productInner_symm]

private lemma gram_det_linear_comb
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (p : S × Circle) (v w : TangentSpace SurfaceCircleModel p)
    (a b c d : ℝ) :
    let v' := a • v + c • w
    let w' := b • v + d • w
    productInner g p v' v' * productInner g p w' w' - productInner g p v' w' ^ 2 =
      (a * d - b * c) ^ 2 *
        (productInner g p v v * productInner g p w w - productInner g p v w ^ 2) := by
  dsimp only
  simp only [productInner_add_left, productInner_add_right, productInner_smul_left,
    productInner_smul_right, productInner_symm g p w v]
  ring

private lemma det_clm_finTwoProd (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    M.det = (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
  let a := (M (1, 0)).1
  let c := (M (1, 0)).2
  let b := (M (0, 1)).1
  let d := (M (0, 1)).2
  have heq : (M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d] := by
    ext <;> simp [a, b, c, d, Matrix.toLin_finTwoProd_apply]
  change LinearMap.det (M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = a * d - b * c
  rw [heq, LinearMap.det_toLin, Matrix.det_fin_two_of]

private lemma volume_singleton_prod_univ (c : ℝ) :
    volume (({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_univ_prod_singleton (c : ℝ) :
    volume ((Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma Ioo_prod_ae_eq_Icc_prod :
    ((Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ (Ioo (0 : ℝ) (2 * Real.pi))) =ᵐ[volume]
      ((Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Icc (0 : ℝ) (2 * Real.pi))) := by
  have hsub : (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ⊆
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hdiff_sub :
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) \
        (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ⊆
      (({(0 : ℝ)} ×ˢ Set.univ) ∪ ({2 * Real.pi} ×ˢ Set.univ)) ∪
      ((Set.univ ×ˢ {(0 : ℝ)}) ∪ (Set.univ ×ˢ {2 * Real.pi})) := by
    rintro ⟨x, y⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩
    by_cases hx : x ∈ Ioo (0 : ℝ) (2 * Real.pi)
    · have hy : y ∉ Ioo (0 : ℝ) (2 * Real.pi) := fun hy => hnot ⟨hx, hy⟩
      right
      rcases eq_or_lt_of_le hy1 with rfl | hy1'
      · exact Or.inl ⟨Set.mem_univ _, rfl⟩
      · have hy2' : y = 2 * Real.pi := by
          by_contra hne
          exact hy ⟨hy1', lt_of_le_of_ne hy2 hne⟩
        exact Or.inr ⟨Set.mem_univ _, hy2'⟩
    · left
      rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · exact Or.inl ⟨rfl, Set.mem_univ _⟩
      · have hx2' : x = 2 * Real.pi := by
          by_contra hne
          exact hx ⟨hx1', lt_of_le_of_ne hx2 hne⟩
        exact Or.inr ⟨hx2', Set.mem_univ _⟩
  have hzero :
      volume ((Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) \
        (Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi))) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    refine measure_union_null (measure_union_null ?_ ?_) (measure_union_null ?_ ?_)
    · exact volume_singleton_prod_univ 0
    · exact volume_singleton_prod_univ (2 * Real.pi)
    · exact volume_univ_prod_singleton 0
    · exact volume_univ_prod_singleton (2 * Real.pi)
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hzero⟩

private lemma volume_Q_diff_good_eq_zero
    (Φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞) :
    let Q := Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
    let U := {a ∈ Q | (Φ (fromAngles a)).1 ≠ 1 ∧ (Φ (fromAngles a)).2 ≠ 1}
    volume (Q \ U) = 0 := by
  intro Q U
  let W : Set (ℝ × ℝ) :=
    {z | (Φ.symm (fromAngles z)).1 ≠ 1 ∧ (Φ.symm (fromAngles z)).2 ≠ 1}
  let G : ℝ × ℝ → ℝ × ℝ := fun z => toAngles (Φ.symm (fromAngles z))
  have hW_open : IsOpen W := by
    have hcont : Continuous (fun z : ℝ × ℝ => Φ.symm (fromAngles z)) :=
      Φ.symm.continuous.comp contMDiff_fromAngles.continuous
    have h1 : IsOpen {p : Circle × Circle | p.1 ≠ 1} :=
      isOpen_ne.preimage continuous_fst
    have h2 : IsOpen {p : Circle × Circle | p.2 ≠ 1} :=
      isOpen_ne.preimage continuous_snd
    exact (h1.inter h2).preimage hcont
  have hG_diff : DifferentiableOn ℝ G W := by
    intro z hz
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ G z :=
      (contMDiffAt_toAngles hz.1 hz.2).comp z
        (Φ.symm.contMDiff.contMDiffAt.comp z contMDiff_fromAngles.contMDiffAt)
    have hcd : ContDiffAt ℝ ∞ G z := (contMDiffAt_iff_contDiffAt.mp hsm)
    exact (hcd.differentiableAt (by simp)).differentiableWithinAt
  have hsub : Q \ U ⊆ G '' ((({(0 : ℝ)} ×ˢ Set.univ) ∩ W) ∪ ((Set.univ ×ˢ {(0 : ℝ)}) ∩ W)) := by
    intro a ha
    have haQ : a ∈ Q := ha.1
    have hnot : ¬ ((Φ (fromAngles a)).1 ≠ 1 ∧ (Φ (fromAngles a)).2 ≠ 1) := by
      intro hgood
      exact ha.2 ⟨haQ, hgood⟩
    have ha1 : (fromAngles a).1 ≠ 1 := circleExp_ne_one_of_mem_Ioo haQ.1
    have ha2 : (fromAngles a).2 ≠ 1 := circleExp_ne_one_of_mem_Ioo haQ.2
    have hto : toAngles (fromAngles a) = a :=
      Prod.ext (toAngle_circleExp haQ.1) (toAngle_circleExp haQ.2)
    have hcase : (Φ (fromAngles a)).1 = 1 ∨ (Φ (fromAngles a)).2 = 1 := by tauto
    rcases hcase with h1 | h2
    · obtain ⟨θ, hθ⟩ := Circle.exp_surjective (Φ (fromAngles a)).2
      have hfr : fromAngles (0, θ) = Φ (fromAngles a) :=
        Prod.ext (by simp [fromAngles, h1.symm]) (by simp [fromAngles, hθ])
      refine ⟨(0, θ), Or.inl ⟨⟨rfl, Set.mem_univ _⟩, ?_⟩, ?_⟩
      · simp only [W, Set.mem_ofPred_eq, hfr, Φ.symm_apply_apply]
        exact ⟨ha1, ha2⟩
      · simp only [G, hfr, Φ.symm_apply_apply, hto]
    · obtain ⟨θ, hθ⟩ := Circle.exp_surjective (Φ (fromAngles a)).1
      have hfr : fromAngles (θ, 0) = Φ (fromAngles a) :=
        Prod.ext (by simp [fromAngles, hθ]) (by simp [fromAngles, h2.symm])
      refine ⟨(θ, 0), Or.inr ⟨⟨Set.mem_univ _, rfl⟩, ?_⟩, ?_⟩
      · simp only [W, Set.mem_ofPred_eq, hfr, Φ.symm_apply_apply]
        exact ⟨ha1, ha2⟩
      · simp only [G, hfr, Φ.symm_apply_apply, hto]
  have hzero_dom :
      volume ((({(0 : ℝ)} ×ˢ Set.univ) ∩ W) ∪ ((Set.univ ×ˢ {(0 : ℝ)}) ∩ W)) = 0 := by
    refine measure_union_null ?_ ?_
    · exact measure_mono_null Set.inter_subset_left (volume_singleton_prod_univ 0)
    · exact measure_mono_null Set.inter_subset_left (volume_univ_prod_singleton 0)
  have hsub_W : ((({(0 : ℝ)} ×ˢ Set.univ) ∩ W) ∪ ((Set.univ ×ˢ {(0 : ℝ)}) ∩ W)) ⊆ W :=
    Set.union_subset Set.inter_subset_right Set.inter_subset_right
  refine measure_mono_null hsub ?_
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hG_diff.mono hsub_W) hzero_dom

private lemma torusArea_comp_diffeo
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S)
    (h : Circle × Circle → S × Circle) (hh : ContMDiff TorusModel SurfaceCircleModel ∞ h)
    (Φ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞) :
    torusArea g (h ∘ Φ) = torusArea g h := by
  let Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)
  let U : Set (ℝ × ℝ) := {a ∈ Q | (Φ (fromAngles a)).1 ≠ 1 ∧ (Φ (fromAngles a)).2 ≠ 1}
  let V : Set (ℝ × ℝ) := {b ∈ Q | (Φ.symm (fromAngles b)).1 ≠ 1 ∧ (Φ.symm (fromAngles b)).2 ≠ 1}
  let ψ : ℝ × ℝ → ℝ × ℝ := fun a => toAngles (Φ (fromAngles a))
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun a : ℝ × ℝ => Φ (fromAngles a)) :=
      Φ.continuous.comp contMDiff_fromAngles.continuous
    have h1 : IsOpen {p : Circle × Circle | p.1 ≠ 1} := isOpen_ne.preimage continuous_fst
    have h2 : IsOpen {p : Circle × Circle | p.2 ≠ 1} := isOpen_ne.preimage continuous_snd
    exact hQ_open.inter ((h1.inter h2).preimage hcont)
  have hU_ae : U =ᵐ[volume] Q := by
    have hzero := volume_Q_diff_good_eq_zero Φ
    have hsub : U ⊆ Q := fun _ ha => ha.1
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hzero⟩
  have hV_ae : V =ᵐ[volume] Q := by
    have hzero := volume_Q_diff_good_eq_zero Φ.symm
    have hsub : V ⊆ Q := fun _ hb => hb.1
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hzero⟩
  have hfrom_ψ : ∀ a ∈ U, fromAngles (ψ a) = Φ (fromAngles a) := by
    intro a _
    exact Prod.ext (circleExp_toAngle _) (circleExp_toAngle _)
  have hψ_img : ψ '' U = V := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨toAngle_mem_Ioo ha.2.1, toAngle_mem_Ioo ha.2.2⟩, ?_⟩
      rw [hfrom_ψ a ha, Φ.symm_apply_apply]
      exact ⟨circleExp_ne_one_of_mem_Ioo ha.1.1, circleExp_ne_one_of_mem_Ioo ha.1.2⟩
    · intro hb
      let a := toAngles (Φ.symm (fromAngles b))
      have haQ : a ∈ Q := ⟨toAngle_mem_Ioo hb.2.1, toAngle_mem_Ioo hb.2.2⟩
      have hfrom_a : fromAngles a = Φ.symm (fromAngles b) :=
        Prod.ext (circleExp_toAngle _) (circleExp_toAngle _)
      have haU : a ∈ U := by
        refine ⟨haQ, ?_⟩
        rw [hfrom_a, Φ.apply_symm_apply]
        exact ⟨circleExp_ne_one_of_mem_Ioo hb.1.1, circleExp_ne_one_of_mem_Ioo hb.1.2⟩
      refine ⟨a, haU, ?_⟩
      dsimp only [ψ]
      rw [hfrom_a, Φ.apply_symm_apply]
      exact Prod.ext (toAngle_circleExp hb.1.1) (toAngle_circleExp hb.1.2)
  have hψ_inj : Set.InjOn ψ U := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 := hfrom_ψ a₁ ha₁
    have h2 := hfrom_ψ a₂ ha₂
    rw [heq] at h1
    have hfr : fromAngles a₁ = fromAngles a₂ := Φ.injective (h1.symm.trans h2)
    have ht1 : toAngles (fromAngles a₁) = a₁ :=
      Prod.ext (toAngle_circleExp ha₁.1.1) (toAngle_circleExp ha₁.1.2)
    have ht2 : toAngles (fromAngles a₂) = a₂ :=
      Prod.ext (toAngle_circleExp ha₂.1.1) (toAngle_circleExp ha₂.1.2)
    rw [← ht1, ← ht2, hfr]
  have hψ_diff : ∀ a ∈ U, HasFDerivAt ψ (fderiv ℝ ψ a) a := by
    intro a ha
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ a :=
      (contMDiffAt_toAngles ha.2.1 ha.2.2).comp a
        (Φ.contMDiff.contMDiffAt.comp a contMDiff_fromAngles.contMDiffAt)
    exact ((contMDiffAt_iff_contDiffAt.mp hsm).differentiableAt (by simp)).hasFDerivAt
  have hpt : ∀ a ∈ U,
      |(fderiv ℝ ψ a).det| • areaIntegrand g h (ψ a) = areaIntegrand g (h ∘ Φ) a := by
    intro a ha
    have hev : ((h ∘ Φ) ∘ fromAngles) =ᶠ[nhds a] ((h ∘ fromAngles) ∘ ψ) := by
      filter_upwards [hU_open.mem_nhds ha] with y hy
      simp only [Function.comp_apply, hfrom_ψ y hy]
    have hhf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a) :=
      (hh.comp contMDiff_fromAngles).mdifferentiableAt (by simp)
    have hψm : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ a (fderiv ℝ ψ a) :=
      (hψ_diff a ha).hasMFDerivAt
    have hcomp_d : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a)).comp (fderiv ℝ ψ a) := by
      rw [hev.mfderiv_eq]
      exact (hhf.hasMFDerivAt.comp a hψm).mfderiv
    let p := h (fromAngles (ψ a))
    have hp_eq : (h ∘ Φ) (fromAngles a) = p := by
      simp only [Function.comp_apply, p, hfrom_ψ a ha]
    let Dh := mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel (h ∘ fromAngles) (ψ a)
    let M := fderiv ℝ ψ a
    let c1 := (M (1, 0)).1
    let c3 := (M (1, 0)).2
    let c2 := (M (0, 1)).1
    let c4 := (M (0, 1)).2
    let e1 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (ψ a) := (1, 0)
    let e2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) (ψ a) := (0, 1)
    have hM1_raw : M (1, 0) = c1 • ((1 : ℝ), (0 : ℝ)) + c3 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [c1, c3]
    have hM2_raw : M (0, 1) = c2 • ((1 : ℝ), (0 : ℝ)) + c4 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [c2, c4]
    have hM1 : (M (1, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (ψ a)) = c1 • e1 + c3 • e2 := hM1_raw
    have hM2 : (M (0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (ψ a)) = c2 • e1 + c4 • e2 := hM2_raw
    have hv' : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0) =
        c1 • Dh e1 + c3 • Dh e2 := by
      have h1 := DFunLike.congr_fun hcomp_d (1, 0)
      change mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0) =
        Dh (M (1, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (ψ a)) at h1
      rw [h1, hM1, map_add, map_smul, map_smul]
    have hw' : mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1) =
        c2 • Dh e1 + c4 • Dh e2 := by
      have h2 := DFunLike.congr_fun hcomp_d (0, 1)
      change mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1) =
        Dh (M (0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (ψ a)) at h2
      rw [h2, hM2, map_add, map_smul, map_smul]
    have hdet : M.det = c1 * c4 - c2 * c3 := det_clm_finTwoProd M
    unfold areaIntegrand
    dsimp only
    have hinner_eq :
        productInner g ((h ∘ Φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0)) *
        productInner g ((h ∘ Φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1)) -
        productInner g ((h ∘ Φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1)) ^ 2 =
        (c1 * c4 - c2 * c3) ^ 2 *
          (productInner g p (Dh (1, 0)) (Dh (1, 0)) *
           productInner g p (Dh (0, 1)) (Dh (0, 1)) -
           productInner g p (Dh (1, 0)) (Dh (0, 1)) ^ 2) := by
      have hcongr : ∀ {q₁ q₂ : S × Circle} (hq : q₁ = q₂)
          (u₁ u₂ : TangentSpace SurfaceCircleModel q₁)
          (v₁ v₂ : TangentSpace SurfaceCircleModel q₂),
          HEq u₁ v₁ → HEq u₂ v₂ → productInner g q₁ u₁ u₂ = productInner g q₂ v₁ v₂ := by
        intro q₁ q₂ hq
        subst hq
        intro u₁ u₂ v₁ v₂ h1 h2
        rw [eq_of_heq h1, eq_of_heq h2]
      have heq1 : productInner g ((h ∘ Φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0)) =
          productInner g p (c1 • Dh (1, 0) + c3 • Dh (0, 1)) (c1 • Dh (1, 0) + c3 • Dh (0, 1)) :=
        hcongr hp_eq _ _ _ _ (heq_of_eq hv') (heq_of_eq hv')
      have heq2 : productInner g ((h ∘ Φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1)) =
          productInner g p (c2 • Dh (1, 0) + c4 • Dh (0, 1)) (c2 • Dh (1, 0) + c4 • Dh (0, 1)) :=
        hcongr hp_eq _ _ _ _ (heq_of_eq hw') (heq_of_eq hw')
      have heq3 : productInner g ((h ∘ Φ) (fromAngles a))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) SurfaceCircleModel ((h ∘ Φ) ∘ fromAngles) a (0, 1)) =
          productInner g p (c1 • Dh (1, 0) + c3 • Dh (0, 1)) (c2 • Dh (1, 0) + c4 • Dh (0, 1)) :=
        hcongr hp_eq _ _ _ _ (heq_of_eq hv') (heq_of_eq hw')
      rw [heq1, heq2, heq3]
      exact gram_det_linear_comb g p (Dh (1, 0)) (Dh (0, 1)) c1 c2 c3 c4
    rw [hinner_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← hdet, smul_eq_mul]
  rw [torusArea_eq_integral_areaIntegrand, torusArea_eq_integral_areaIntegrand]
  rw [← setIntegral_congr_set Ioo_prod_ae_eq_Icc_prod,
      ← setIntegral_congr_set Ioo_prod_ae_eq_Icc_prod]
  rw [← setIntegral_congr_set hU_ae, ← setIntegral_congr_set hV_ae]
  rw [← hψ_img]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hU_open.measurableSet (fun a ha => (hψ_diff a ha).hasFDerivWithinAt) hψ_inj
    (areaIntegrand g h)]
  exact (MeasureTheory.setIntegral_congr_fun hU_open.measurableSet hpt).symm

end

end OMA.P_mo_375198_R1_H1

theorem OMA.solution : OMA.R_mo_375198_R1.H1 := by
  intro S _ _ _ _ _ _ g f h hf hh hcong
  rcases hcong with ⟨A, hA, himg⟩
  obtain ⟨Φ, hΦ⟩ := OMA.P_mo_375198_R1_H1.exists_diffeomorph_of_congruent hf hh A himg
  have h1 : OMA.S_mo_375198.torusArea g (A ∘ f) = OMA.S_mo_375198.torusArea g f :=
    OMA.P_mo_375198_R1_H1.torusArea_comp_isometry g A hA f hf.contMDiff
  have hcomp : h ∘ Φ = A ∘ f := funext hΦ
  have h2 : OMA.S_mo_375198.torusArea g (h ∘ Φ) = OMA.S_mo_375198.torusArea g h :=
    OMA.P_mo_375198_R1_H1.torusArea_comp_diffeo g h hh.contMDiff Φ
  rw [← h1, ← hcomp, h2]
