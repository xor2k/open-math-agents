import OMAStatements.S_mo_240321
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Filter Topology
open scoped ENNReal Convolution
open OMA.S_mo_240321

namespace OMA.Mo240321Proof

private abbrev G := UnitAddCircle
private noncomputable abbrev μ : Measure G := haarProb G
private noncomputable abbrev A := Lp ℂ ⊤ μ
private abbrev B := StrongDual ℂ (StrongDual ℂ A)
private noncomputable abbrev M := ContinuousLinearMap.mul ℂ ℂ

private instance : IsProbabilityMeasure μ :=
  ⟨Measure.addHaarMeasure_self⟩

private theorem ae_norm_le (f : A) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖f‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_exponent_top]
    exact ae_le_eLpNormEssSup
  simpa only [enorm_le_iff_norm_le] using h

private theorem lp_integrable (f : A) : Integrable f μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent le_top)

private noncomputable def integralNorm (f : A) : ℝ :=
  ∫ x, ‖f x‖ ∂μ

private theorem integralNorm_nonneg (f : A) : 0 ≤ integralNorm f :=
  integral_nonneg fun _ => norm_nonneg _

private theorem integralNorm_le (f : A) : integralNorm f ≤ ‖f‖ := by
  unfold integralNorm
  calc
    _ ≤ ∫ _ : G, ‖f‖ ∂μ :=
      integral_mono_ae (lp_integrable f).norm (integrable_const _) (ae_norm_le f)
    _ = _ := by simp [Measure.real]

private theorem integrand_bound (f g : A) (x : G) :
    ∀ᵐ y ∂μ, ‖f y * g (x - y)‖ ≤ ‖f y‖ * ‖g‖ := by
  have h : ∀ᵐ y ∂μ, ‖g (x - y)‖ ≤ ‖g‖ :=
    (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.tendsto_ae.eventually
      (p := fun y : G => ‖g y‖ ≤ ‖g‖) (ae_norm_le g)
  filter_upwards [h] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

private theorem convolution_exists (f g : A) : ConvolutionExists (⇑f) (⇑g) M μ := by
  intro x
  apply Integrable.mono' ((lp_integrable f).norm.mul_const ‖g‖)
  · exact (Lp.aestronglyMeasurable f).convolution_integrand_snd M
      (Lp.aestronglyMeasurable g) x
  · exact integrand_bound f g x

private theorem convolution_bound (f g : A) (x : G) :
    ‖(⇑f ⋆[M, μ] ⇑g) x‖ ≤ integralNorm f * ‖g‖ := by
  rw [convolution_mul]
  calc
    _ ≤ ∫ y, ‖f y * g (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ * ‖g‖ ∂μ :=
      integral_mono_ae ((convolution_exists f g x).integrable.norm)
        ((lp_integrable f).norm.mul_const ‖g‖) (integrand_bound f g x)
    _ = _ := integral_mul_const _ _

private theorem convolution_memLp (f g : A) : MemLp (⇑f ⋆[M, μ] ⇑g) ⊤ μ :=
  MemLp.of_bound ((lp_integrable f).integrable_convolution M (lp_integrable g)).aestronglyMeasurable
    (integralNorm f * ‖g‖) (Eventually.of_forall (convolution_bound f g))

private noncomputable def product (f g : A) : A :=
  (convolution_memLp f g).toLp (⇑f ⋆[M, μ] ⇑g)

private theorem ae_product (f g : A) : ⇑(product f g) =ᵐ[μ] ⇑f ⋆[M, μ] ⇑g :=
  (convolution_memLp f g).coeFn_toLp

private theorem product_bound (f g : A) : ‖product f g‖ ≤ integralNorm f * ‖g‖ := by
  have h := Lp.norm_le_of_ae_bound (f := product f g)
    (mul_nonneg (integralNorm_nonneg f) (norm_nonneg g))
    ((ae_product f g).mono fun x hx => by rw [hx]; exact convolution_bound f g x)
  simpa using h

private theorem product_comm (f g : A) : product f g = product g f := by
  apply Lp.ext
  refine (ae_product f g).trans (EventuallyEq.trans ?_ (ae_product g f).symm)
  apply EventuallyEq.of_eq
  funext x
  rw [convolution_mul, convolution_mul_swap]
  simp only [mul_comm]

private theorem product_add (f₁ f₂ g : A) :
    product (f₁ + f₂) g = product f₁ g + product f₂ g := by
  apply Lp.ext
  refine (ae_product _ _).trans ?_
  have h := convolution_congr M (Lp.coeFn_add f₁ f₂) (EventuallyEq.rfl (f := ⇑g))
  rw [h, (convolution_exists f₁ g).add_distrib (convolution_exists f₂ g)]
  exact ((Lp.coeFn_add (product f₁ g) (product f₂ g)).trans
    ((ae_product f₁ g).add (ae_product f₂ g))).symm

private theorem product_smul (c : ℂ) (f g : A) :
    product (c • f) g = c • product f g := by
  apply Lp.ext
  refine (ae_product _ _).trans ?_
  have h := convolution_congr M (Lp.coeFn_smul c f) (EventuallyEq.rfl (f := ⇑g))
  rw [h, smul_convolution]
  exact ((Lp.coeFn_smul c (product f g)).trans ((ae_product f g).const_smul c)).symm

private noncomputable def conv : A →L[ℂ] A →L[ℂ] A :=
  (LinearMap.mk₂ ℂ product product_add product_smul
    (fun f g₁ g₂ => by simpa only [product_comm f _] using product_add g₁ g₂ f)
    (fun c f g => by simpa only [product_comm f _] using product_smul c g f)).mkContinuous₂ 1
    (fun f g => by
      simpa only [one_mul, LinearMap.mk₂_apply] using
        (product_bound f g).trans (mul_le_mul_of_nonneg_right (integralNorm_le f) (norm_nonneg g)))

private theorem conv_spec : IsLinftyConvolution conv := fun f g => ae_product f g

private theorem conv_comm (f g : A) : conv f g = conv g f :=
  product_comm f g

private theorem conv_bound (f g : A) : ‖conv f g‖ ≤ integralNorm f * ‖g‖ :=
  product_bound f g

private noncomputable def continuousLp : C(G, ℂ) →ₗᵢ[ℂ] A where
  toLinearMap := (ContinuousMap.toLp ⊤ μ ℂ).toLinearMap
  norm_map' f := by
    change ‖ContinuousMap.toLp ⊤ μ ℂ f‖ = ‖f‖
    let a : A := ContinuousMap.toLp ⊤ μ ℂ f
    have ha : ⇑a =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
    apply le_antisymm
    · have h := Lp.norm_le_of_ae_bound (f := a) (norm_nonneg f)
        (ha.mono fun x hx => by rw [hx]; exact f.norm_coe_le_norm x)
      simpa using h
    · refine (f.norm_le (norm_nonneg a)).2 ?_
      let s : Set G := {x | ‖f x‖ ≤ ‖a‖}
      have hs : IsClosed s := isClosed_le f.continuous.norm continuous_const
      have hae : ∀ᵐ x ∂μ, x ∈ s := by
        filter_upwards [ha, ae_norm_le a] with x hx hle
        change ‖f x‖ ≤ ‖a‖
        rwa [← hx]
      have huniv : s =ᵐ[μ] Set.univ := by
        rw [ae_eq_univ]
        exact ae_iff.mp hae
      have hsu := hs.ae_eq_univ_iff_eq.mp huniv
      intro x
      have hx : x ∈ s := hsu.symm ▸ Set.mem_univ x
      exact hx

private theorem continuousLp_apply (f : C(G, ℂ)) :
    continuousLp f = ContinuousMap.toLp ⊤ μ ℂ f :=
  rfl

private theorem exists_eval_extension :
    ∃ φ : StrongDual ℂ A, ∀ f : C(G, ℂ), φ (continuousLp f) = f 0 := by
  let e := continuousLp.equivRange
  let ev : StrongDual ℂ (LinearMap.range continuousLp.toLinearMap) :=
    (ContinuousMap.evalCLM ℂ (0 : G)).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨φ, hφ, _⟩ := exists_extension_norm_eq _ ev
  refine ⟨φ, fun f => ?_⟩
  change φ ((e f : LinearMap.range continuousLp.toLinearMap) : A) = f 0
  rw [hφ]
  change (e.symm (e f)) 0 = f 0
  rw [e.symm_apply_apply]

private noncomputable def peakBase (x : G) : ℝ := (1 + ‖x‖)⁻¹

private theorem peakBase_nonneg (x : G) : 0 ≤ peakBase x := by
  unfold peakBase
  positivity

private theorem peakBase_le_one (x : G) : peakBase x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg x))

private theorem peakBase_continuous : Continuous peakBase :=
  (Continuous.inv₀ (by fun_prop : Continuous (fun x : G => 1 + ‖x‖))
    (fun x => ne_of_gt (by positivity : 0 < (1 : ℝ) + ‖x‖)))

private noncomputable def peak (n : ℕ) : C(G, ℂ) :=
  ⟨fun x => Complex.ofReal (peakBase x ^ n),
    Complex.continuous_ofReal.comp (peakBase_continuous.pow n)⟩

private theorem peak_norm (n : ℕ) (x : G) : ‖peak n x‖ = peakBase x ^ n := by
  change ‖Complex.ofReal (peakBase x ^ n)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (peakBase_nonneg x) n)]

private theorem peak_norm_le (n : ℕ) : ‖continuousLp (peak n)‖ ≤ 1 := by
  rw [continuousLp.norm_map]
  refine ((peak n).norm_le zero_le_one).2 fun x => ?_
  rw [peak_norm]
  exact pow_le_one₀ (peakBase_nonneg x) (peakBase_le_one x)

private theorem peak_at_zero (n : ℕ) : peak n 0 = 1 := by
  change Complex.ofReal (peakBase 0 ^ n) = 1
  simp [peakBase]

private theorem haar_zero_singleton : μ ({0} : Set G) = 0 := by
  have hμ : (volume : Measure G) = μ := by
    change ENNReal.ofReal (1 : ℝ) • μ = μ
    rw [ENNReal.ofReal_one, one_smul]
  rw [← hμ, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
  norm_num

private theorem peak_integral_tendsto :
    Tendsto (fun n => integralNorm (continuousLp (peak n))) atTop (𝓝 0) := by
  have heq (n : ℕ) : integralNorm (continuousLp (peak n)) = ∫ x, peakBase x ^ n ∂μ := by
    rw [integralNorm, continuousLp_apply]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ (peak n)] with x hx
    rw [hx, peak_norm]
  simp only [heq]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => peakBase x ^ n) atTop (𝓝 0) := by
    have hne : ∀ᵐ x ∂μ, x ≠ (0 : G) := by
      rw [ae_iff]
      convert haar_zero_singleton using 2
      ext x
      simp
    filter_upwards [hne] with x hx
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (peakBase_nonneg x) ?_
    exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (norm_pos_iff.mpr hx))
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
    (F := fun n x => peakBase x ^ n) (fun _ => 1)
    (fun n => (peakBase_continuous.pow n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (peakBase_nonneg x) n)]
      exact pow_le_one₀ (peakBase_nonneg x) (peakBase_le_one x))
    hlim
  simpa using h

-- adapted from `cluster_eq` in mo-204438.lean
private theorem cluster_eq {u : ℕ → ℂ} {a b : ℂ} (h : MapClusterPt a atTop u)
    (hu : Tendsto u atTop (𝓝 b)) : a = b :=
  eq_of_nhds_neBot (ClusterPt.mono h hu)

private theorem exists_bidual_cluster_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : ℕ → E) (hv : ∀ k, ‖v k‖ ≤ 1) :
    ∃ m : StrongDual ℂ (StrongDual ℂ E), ∀ (φ : StrongDual ℂ E) (z : ℂ),
      Tendsto (fun k => φ (v k)) atTop (𝓝 z) → m φ = z := by
  let u (k : ℕ) : WeakDual ℂ (StrongDual ℂ E) :=
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual ℂ E (v k))
  let ball : Set (StrongDual ℂ E) := {φ | ‖φ‖ < 1}
  have hball : ball ∈ 𝓝 (0 : StrongDual ℂ E) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  let s := WeakDual.polar ℂ ball
  have hu : ∀ k, u k ∈ s := by
    intro k
    change ∀ φ ∈ ball, ‖φ (v k)‖ ≤ 1
    intro φ hφ
    have hφle : ‖φ‖ ≤ 1 := le_of_lt hφ
    calc
      _ ≤ ‖φ‖ * ‖v k‖ := φ.le_opNorm (v k)
      _ ≤ 1 * 1 := mul_le_mul hφle (hv k) (norm_nonneg (v k)) zero_le_one
      _ = 1 := one_mul 1
  have hc : IsCompact s := WeakDual.isCompact_polar ℂ hball
  obtain ⟨m, _, hm⟩ := hc.exists_mapClusterPt (f := atTop) (u := u)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hu)))
  refine ⟨m.toStrongDual, fun φ z hz => ?_⟩
  have hφ : MapClusterPt (m φ) atTop (fun k => φ (v k)) :=
    hm.continuousAt_comp (WeakDual.eval_continuous φ).continuousAt
  exact cluster_eq hφ hz

private noncomputable def arensStep (n : B) (φ : StrongDual ℂ A) : StrongDual ℂ A :=
  ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ n).comp
    ((ContinuousLinearMap.compL ℂ A A ℂ).flip.comp conv).flip) φ

private theorem arensStep_apply (n : B) (φ : StrongDual ℂ A) (a : A) :
    arensStep n φ a = n (φ.comp (conv a)) :=
  rfl

private theorem arens_apply (m n : B) (φ : StrongDual ℂ A) :
    firstArensProduct conv m n φ = m (arensStep n φ) :=
  rfl

private theorem conv_opNorm (a : A) : ‖conv a‖ ≤ integralNorm a :=
  (conv a).opNorm_le_bound (integralNorm_nonneg a) (conv_bound a)

/-- A weak-star cluster point of functions peaking at the identity is a nonzero
two-sided annihilator for the first Arens product. -/
private theorem exists_annihilator :
    ∃ m : B, m ≠ 0 ∧ (∀ n, firstArensProduct conv m n = 0) ∧
      (∀ n, firstArensProduct conv n m = 0) := by
  obtain ⟨m, hm⟩ := exists_bidual_cluster_point (fun k => continuousLp (peak k)) peak_norm_le
  obtain ⟨φ₀, hφ₀⟩ := exists_eval_extension
  have hm₁ : m φ₀ = 1 := by
    apply hm
    simpa only [hφ₀, peak_at_zero] using (tendsto_const_nhds (x := (1 : ℂ)) (f := atTop))
  refine ⟨m, fun h => by simp [h] at hm₁, ?_, ?_⟩
  · intro n
    apply ContinuousLinearMap.ext
    intro φ
    rw [arens_apply, zero_apply]
    apply hm
    refine squeeze_zero_norm
      (a := fun k => (‖n‖ * ‖φ‖) * integralNorm (continuousLp (peak k))) ?_ ?_
    · intro k
      let a := continuousLp (peak k)
      rw [arensStep_apply]
      calc
        _ ≤ ‖n‖ * ‖φ.comp (conv a)‖ := n.le_opNorm _
        _ ≤ ‖n‖ * (‖φ‖ * ‖conv a‖) :=
          mul_le_mul_of_nonneg_left (φ.opNorm_comp_le (conv a)) (norm_nonneg n)
        _ ≤ ‖n‖ * (‖φ‖ * integralNorm a) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (conv_opNorm a) (norm_nonneg φ)) (norm_nonneg n)
        _ = _ := (mul_assoc _ _ _).symm
    · simpa only [mul_zero] using peak_integral_tendsto.const_mul (‖n‖ * ‖φ‖)
  · intro n
    apply ContinuousLinearMap.ext
    intro φ
    rw [arens_apply, zero_apply]
    have hz : arensStep m φ = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      rw [arensStep_apply, zero_apply]
      apply hm
      refine squeeze_zero_norm
        (a := fun k => (‖φ‖ * ‖a‖) * integralNorm (continuousLp (peak k))) ?_ ?_
      · intro k
        let b := continuousLp (peak k)
        change ‖φ (conv a b)‖ ≤ _
        rw [conv_comm a b]
        calc
          _ ≤ ‖φ‖ * ‖conv b a‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * (integralNorm b * ‖a‖) :=
            mul_le_mul_of_nonneg_left (conv_bound b a) (norm_nonneg _)
          _ = _ := by rw [mul_comm (integralNorm b) ‖a‖, ← mul_assoc]
      · simpa only [mul_zero] using peak_integral_tendsto.const_mul (‖φ‖ * ‖a‖)
    rw [hz, map_zero]

private theorem refute (h : type_of% @OMA.S_mo_240321.main) : False := by
  obtain ⟨m, hm, hl, hr⟩ := exists_annihilator
  rcases h G conv conv_spec with hleft | hright
  · exact hm (hleft m hl)
  · exact hm (hright m hr)

end OMA.Mo240321Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240321.main) := by
  exact OMA.Mo240321Proof.refute
