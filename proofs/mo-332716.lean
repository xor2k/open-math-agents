import OMAStatements.S_mo_332716

open OMA.S_mo_332716
open MeasureTheory Laplacian
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

namespace Elliptic332716

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable abbrev basis4 := EuclideanSpace.basisFun (Fin 4) ℝ

lemma diff_partial {u : Space → V} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (partialDeriv i u) := by
  exact (ContinuousLinearMap.apply ℝ V (basis4 i)).contDiff.comp
    (hu.fderiv_right (by simp))

lemma compact_partial {u : Space → V} (hu : HasCompactSupport u) (i : Fin 4) :
    HasCompactSupport (partialDeriv i u) :=
  (hu.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] V => L (basis4 i)) rfl

lemma compact_bilinear {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : E →L[ℝ] F →L[ℝ] W) {f : Space → E} {g : Space → F}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => B (f x) (g x)) := by
  apply HasCompactSupport.intro' hf isClosed_closure
  intro x hx
  have hz : f x = 0 := Function.notMem_support.mp fun h => hx (subset_closure h)
  simp [hz]

lemma int_inner {f g : Space → V} (hf : Continuous f) (hg : Continuous g)
    (hs : HasCompactSupport f) : Integrable (fun x => ⟪f x, g x⟫_ℝ) volume :=
  (hf.inner hg).integrable_of_hasCompactSupport (compact_bilinear (innerSL ℝ) hs)

lemma lap_partial {u : Space → V} (hu : ContDiff ℝ ∞ u) (x : Space) :
    (Δ u) x = ∑ i, partialDeriv i (partialDeriv i u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u basis4]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he := ((ContinuousLinearMap.apply ℝ V (basis4 i)).hasFDerivAt.comp x
    (hd x).hasFDerivAt).fderiv
  change _ = fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ V (basis4 i)) ∘ fderiv ℝ u) x (basis4 i)
  rw [he]
  rfl

lemma lp_two_sq {f : Space → V} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma green_partial {u : Space → V} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (i : Fin 4) :
    (∫ x, ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ) =
      -(lpNorm (partialDeriv i u) 2 volume ^ 2) := by
  have hc := (diff_partial hu i).continuous
  have hsc := compact_partial hs i
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := basis4 i) (μ := (volume : Measure Space))
    (int_inner hc hc hsc)
    (int_inner hu.continuous (diff_partial (diff_partial hu i) i).continuous hs)
    (int_inner hu.continuous hc hs)
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => (diff_partial hu i).differentiable (by simp) x)
  rw [lp_two_sq (hc.memLp_of_hasCompactSupport hsc)]
  change (∫ x, ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ) =
    -(∫ x, ⟪partialDeriv i u x, partialDeriv i u x⟫_ℝ) at h
  simpa only [real_inner_self_eq_norm_sq] using h

lemma opNorm_partial (L : Space →L[ℝ] V) : ‖L‖ ≤ ∑ i, ‖L (basis4 i)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  conv_lhs => rw [← basis4.sum_repr x, map_sum]
  calc
    ‖∑ i, L ((basis4.repr x).ofLp i • basis4 i)‖ ≤
        ∑ i, ‖L ((basis4.repr x).ofLp i • basis4 i)‖ := norm_sum_le _ _
    _ ≤ (∑ i, ‖L (basis4 i)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, norm_smul, mul_comm, basis4.repr_apply_apply]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa [Real.norm_eq_abs, basis4.orthonormal.norm_eq_one i] using
        (abs_real_inner_le_norm (basis4 i) x)

lemma lp_four_sobolev (u : Space → V) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    lpNorm u 4 volume ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2 : ℝ) *
      ∑ i, lpNorm (partialDeriv i u) 2 volume := by
  let C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2
  have hd := (hu.fderiv_right (m := ∞) (by simp)).continuous
  have hd2 : MemLp (fderiv ℝ u) 2 volume :=
    hd.memLp_of_hasCompactSupport (hs.fderiv ℝ)
  have hu4 : MemLp u 4 volume := hu.continuous.memLp_of_hasCompactSupport hs
  have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Space)
    (hu.of_le (by simp)) hs (p := 2) (p' := 4)
    (by norm_num) (by norm_num [finrank_euclideanSpace_fin])
    (by norm_num [finrank_euclideanSpace_fin])
  have hS : lpNorm u 4 volume ≤ (C : ℝ) * lpNorm (fderiv ℝ u) 2 volume := by
    rw [← toReal_eLpNorm hu4.aestronglyMeasurable,
      ← toReal_eLpNorm hd2.aestronglyMeasurable, ← ENNReal.coe_toReal C,
      ← ENNReal.toReal_mul]
    apply (ENNReal.toReal_le_toReal hu4.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hd2.eLpNorm_ne_top)).2
    simpa [C] using hSob
  apply hS.trans
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  let g : Fin 4 → Space → ℝ := fun i x => ‖partialDeriv i u x‖
  have hg (i : Fin 4) : MemLp (g i) 2 volume :=
    ((diff_partial hu i).continuous.memLp_of_hasCompactSupport (compact_partial hs i)).norm
  have hgs : MemLp (∑ i, g i) 2 volume := memLp_finsetSum' _ (fun i _ => hg i)
  calc
    lpNorm (fderiv ℝ u) 2 volume ≤ lpNorm (∑ i, g i) 2 volume := by
      rw [← toReal_eLpNorm hd2.aestronglyMeasurable,
        ← toReal_eLpNorm hgs.aestronglyMeasurable]
      apply (ENNReal.toReal_le_toReal hd2.eLpNorm_ne_top hgs.eLpNorm_ne_top).2
      apply eLpNorm_mono
      intro x
      rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact opNorm_partial (fderiv ℝ u x)
    _ ≤ ∑ i, lpNorm (partialDeriv i u) 2 volume := by
      simpa only [g, lpNorm_norm (diff_partial hu _).continuous.aestronglyMeasurable] using
        (lpNorm_sum_le (s := Finset.univ) (f := g) (fun i _ => hg i) (by norm_num : (1 : ℝ≥0∞) ≤ 2))

end Elliptic332716

namespace Elliptic332716

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma holder_two {f g : Space → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (fn : ∀ x, 0 ≤ f x) (gn : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x) ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  have hh : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hh
    (Filter.Eventually.of_forall fn) (Filter.Eventually.of_forall gn)
    (show MemLp f (ENNReal.ofReal 2) volume by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) volume by simpa using hg)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (fn _), Real.norm_of_nonneg (gn _),
    one_div] using h

lemma bracket_estimate (B : V →L[ℝ] V →L[ℝ] V) {a u d : Space → V}
    (ha : Continuous a) (hua : Continuous u) (hd : Continuous d)
    (hsa : HasCompactSupport a) (hsu : HasCompactSupport u) (hsd : HasCompactSupport d) :
    -(‖B‖ * (lpNorm a 4 volume * lpNorm u 4 volume * lpNorm d 2 volume)) ≤
      ∫ x, ⟪u x, B (a x) (d x)⟫_ℝ := by
  let f : Space → ℝ := fun x => ‖a x‖
  let g : Space → ℝ := fun x => ‖u x‖
  let j : Space → ℝ := fun x => ‖d x‖
  have hf : MemLp f 4 volume := (ha.memLp_of_hasCompactSupport hsa).norm
  have hg : MemLp g 4 volume := (hua.memLp_of_hasCompactSupport hsu).norm
  have hj : MemLp j 2 volume := (hd.memLp_of_hasCompactSupport hsd).norm
  haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
    change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1
    norm_num⟩
  have hp : MemLp (f * g) 2 volume := hg.smul hf
  have hprod : lpNorm (f * g) 2 volume ≤ lpNorm a 4 volume * lpNorm u 4 volume := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      hg.aestronglyMeasurable hf.aestronglyMeasurable
    rw [← lpNorm_norm ha.aestronglyMeasurable 4, ← lpNorm_norm hua.aestronglyMeasurable 4]
    rw [← toReal_eLpNorm hp.aestronglyMeasurable,
      ← toReal_eLpNorm hf.aestronglyMeasurable,
      ← toReal_eLpNorm hg.aestronglyMeasurable, ← ENNReal.toReal_mul]
    exact (ENNReal.toReal_le_toReal hp.eLpNorm_ne_top
      (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)).2 h
  have hH := holder_two hp hj (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun x => norm_nonneg _)
  rw [show lpNorm j 2 volume = lpNorm d 2 volume from lpNorm_norm hd.aestronglyMeasurable _] at hH
  have hbound := mul_le_mul_of_nonneg_left
    (hH.trans (mul_le_mul_of_nonneg_right hprod lpNorm_nonneg)) (norm_nonneg B)
  have hc : Continuous (fun x => (f * g) x * j x) :=
    (ha.norm.mul hua.norm).mul hd.norm
  have hs : HasCompactSupport (fun x => (f * g) x * j x) :=
    (hsd.comp_left (g := fun x : V => ‖x‖) norm_zero).mul_left
  have hi := hc.integrable_of_hasCompactSupport (μ := (volume : Measure Space)) hs
  have hh := int_inner hua ((B.continuous.comp ha).clm_apply hd) hsu
  calc
    _ ≤ -(‖B‖ * ∫ x, (f * g) x * j x) := neg_le_neg hbound
    _ = ∫ x, (-‖B‖) * ((f * g) x * j x) := by rw [integral_const_mul, neg_mul]
    _ ≤ _ := by
      apply integral_mono (hi.const_mul _) hh
      intro x
      have h1 := abs_real_inner_le_norm (u x) (B (a x) (d x))
      have h2 := mul_le_mul_of_nonneg_left (B.le_opNorm₂ (a x) (d x)) (norm_nonneg (u x))
      have h3 := (neg_abs_le ⟪u x, B (a x) (d x)⟫_ℝ)
      have hm : (-‖B‖) * ((f * g) x * j x) =
          -(‖u x‖ * (‖B‖ * ‖a x‖ * ‖d x‖)) := by
        change (-‖B‖) * (‖a x‖ * ‖u x‖ * ‖d x‖) = _
        ring
      change (-‖B‖) * ((f * g) x * j x) ≤ ⟪u x, B (a x) (d x)⟫_ℝ
      rw [hm]
      linarith

end Elliptic332716

namespace Elliptic332716

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma sum_four_sq (d : Fin 4 → ℝ) : (∑ i, d i) ^ 2 ≤ 4 * ∑ i, d i ^ 2 := by
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (d 0 - d 1), sq_nonneg (d 0 - d 2), sq_nonneg (d 0 - d 3),
    sq_nonneg (d 1 - d 2), sq_nonneg (d 1 - d 3), sq_nonneg (d 2 - d 3)]

lemma core_positive [Bracket V V] (B : V →L[ℝ] V →L[ℝ] V)
    (hB : ∀ a b, B a b = ⁅a, b⁆) {A : OMA.S_mo_332716.Field V}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hsA : ∀ i, HasCompactSupport (A i))
    (hsmall : 4 * (‖B‖ * (eLpNormLESNormFDerivOfEqInnerConst
      (volume : Measure Space) 2 : ℝ)) * coefficientSize A ≤ 1) :
    coreGraph A ⊆ {p | 0 ≤ ⟪p.1, p.2⟫_ℝ} := by
  rintro p ⟨u, hu, hs, hu2, hLu, rfl⟩
  let C : ℝ := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2
  let d (i : Fin 4) := lpNorm (partialDeriv i u) 2 volume
  let a (i : Fin 4) := lpNorm (A i) 4 volume
  let N := ∑ i, d i
  have hn : 0 ≤ N := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hsob : lpNorm u 4 volume ≤ C * N := lp_four_sobolev u hu hs
  have hd (i : Fin 4) : d i ≤ N :=
    Finset.single_le_sum (fun j _ => (lpNorm_nonneg : 0 ≤ d j)) (Finset.mem_univ i)
  have hc (i : Fin 4) : Continuous (partialDeriv i u) := (diff_partial hu i).continuous
  have hi (i : Fin 4) : Integrable (fun x => ⟪u x, B (A i x) (partialDeriv i u x)⟫_ℝ) volume :=
    int_inner hu.continuous ((B.continuous.comp (hA i).continuous).clm_apply (hc i)) hs
  have hb (i : Fin 4) :
      -(‖B‖ * C * a i * N ^ 2) ≤ ∫ x, ⟪u x, B (A i x) (partialDeriv i u x)⟫_ℝ := by
    refine le_trans (neg_le_neg ?_) (bracket_estimate B (hA i).continuous hu.continuous
      (hc i) (hsA i) hs (compact_partial hs i))
    calc
      ‖B‖ * (a i * lpNorm u 4 volume * d i) ≤ ‖B‖ * (a i * (C * N) * N) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hsob (show 0 ≤ a i from lpNorm_nonneg))
            (hd i) (show 0 ≤ d i from lpNorm_nonneg) (mul_nonneg (show 0 ≤ a i from lpNorm_nonneg)
              (mul_nonneg hC hn))) (norm_nonneg B)
      _ = ‖B‖ * C * a i * N ^ 2 := by ring
  have he (i : Fin 4) : Integrable (fun x => ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ) volume :=
    int_inner hu.continuous (diff_partial (diff_partial hu i) i).continuous hs
  have hcalc :
      (∫ x, ⟪u x, differential A u x⟫_ℝ) =
        (∑ i, d i ^ 2) + ∑ i, ∫ x, ⟪u x, B (A i x) (partialDeriv i u x)⟫_ℝ := by
    have hh : (fun x => ⟪u x, differential A u x⟫_ℝ) =
        fun x => -(∑ i, ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ) +
          ∑ i, ⟪u x, B (A i x) (partialDeriv i u x)⟫_ℝ := by
      funext x
      simp only [differential, lap_partial hu, inner_add_right, inner_neg_right, inner_sum, hB]
    have hleft : Integrable (fun x => -(∑ i, ⟪u x, partialDeriv i (partialDeriv i u) x⟫_ℝ)) volume :=
      (integrable_finsetSum Finset.univ (fun i _ => he i)).neg
    have hright : Integrable (fun x => ∑ i, ⟪u x, B (A i x) (partialDeriv i u x)⟫_ℝ) volume :=
      integrable_finsetSum Finset.univ (fun i _ => hi i)
    rw [hh, integral_add hleft hright, integral_neg,
      integral_finsetSum _ (fun i _ => he i), integral_finsetSum _ (fun i _ => hi i)]
    simp only [green_partial hu hs, Finset.sum_neg_distrib, neg_neg, d]
  change 0 ≤ ⟪hu2.toLp u, hLu.toLp (differential A u)⟫_ℝ
  rw [L2.inner_def, integral_congr_ae (g := fun x => ⟪u x, differential A u x⟫_ℝ) ?_, hcalc]
  · have hb' := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hb i)
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hb'
    change -(‖B‖ * C * coefficientSize A * N ^ 2) ≤ _ at hb'
    have hsq : N ^ 2 ≤ 4 * ∑ i, d i ^ 2 := sum_four_sq d
    have hsm : 4 * (‖B‖ * C) * coefficientSize A ≤ 1 := hsmall
    have hm := mul_le_mul_of_nonneg_right hsm (sq_nonneg N)
    linarith
  · filter_upwards [hu2.coeFn_toLp, hLu.coeFn_toLp] with x hx hy
    rw [hx, hy]

end Elliptic332716

open Elliptic332716 in
theorem OMA.solution : type_of% @OMA.S_mo_332716.main := by
  intro V _ _ _ G _ _ _ _ _ _
  intro hinv
  letI : LieGroup (modelWithCornersSelf ℝ V) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (show minSmoothness ℝ 3 ≤ (∞ : WithTop ℕ∞) by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
  letI : Bracket V V :=
    (inferInstance : Bracket (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)
      (GroupLieAlgebra (modelWithCornersSelf ℝ V) G))
  letI : LieRing (Module.End ℝ (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)) :=
    LieRing.ofAssociativeRing
  letI : FiniteDimensional ℝ (GroupLieAlgebra (modelWithCornersSelf ℝ V) G) :=
    ‹FiniteDimensional ℝ V›
  letI : T2Space (GroupLieAlgebra (modelWithCornersSelf ℝ V) G) :=
    (inferInstance : T2Space V)
  let B : V →L[ℝ] V →L[ℝ] V :=
    (LieAlgebra.ad ℝ (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)).toLinearMap.toContinuousBilinearMap
  have hB (a b : V) : B a b = ⁅a, b⁆ := rfl
  let C : ℝ := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2
  let K := 4 * (‖B‖ * C)
  have hk : 0 ≤ K := mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg B) (NNReal.coe_nonneg _))
  have hk' : 0 < K + 1 := by linarith
  refine ⟨1 / (K + 1), one_div_pos.mpr hk', ?_⟩
  intro A hA hsA hdiv hsize lam hlam hspec
  have hAn : 0 ≤ coefficientSize A := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hsmall : K * coefficientSize A ≤ 1 := by
    have h := (lt_div_iff₀ hk').mp hsize
    nlinarith
  obtain ⟨⟨u, hune, hug⟩, -⟩ := hspec
  have hclosed : IsClosed {p : Hilbert V × Hilbert V | 0 ≤ ⟪p.1, p.2⟫_ℝ} :=
    isClosed_le continuous_const (continuous_fst.inner continuous_snd)
  have hp := closure_minimal (core_positive B hB hA hsA hsmall) hclosed hug
  change 0 ≤ ⟪u, lam • u⟫_ℝ at hp
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hune)))
