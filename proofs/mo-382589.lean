import OMAStatements.S_mo_382589
import Mathlib
open OMA.S_mo_382589
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Interval NNReal Topology
namespace MO382589
abbrev E := EuclideanSpace ℝ (Fin 1)
noncomputable def axis : E ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun y := EuclideanSpace.single 0 y
  left_inv x := by ext i; fin_cases i; simp
  right_inv y := by simp
  map_add' x y := rfl
  map_smul' c x := rfl
  norm_map' x := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]; rfl
@[simp] lemma axis_apply (x : E) : axis x = x 0 := rfl
@[simp] lemma axis_single : axis (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by simp
noncomputable def J : Set ℝ := Ioo 0 1
noncomputable def D : Set E := axis ⁻¹' J
noncomputable def N (x : E) : E := if axis x = 0 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1

lemma grad_linear (c d : ℝ) (x : E) :
    spatialGrad (fun y : E => c * axis y + d) x = EuclideanSpace.single 0 c := by
  have hh : HasFDerivAt (fun y : E => c * axis y + d) (c • axis.toContinuousLinearEquiv.toContinuousLinearMap) x := by
    convert
      (axis.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_smul c).add_const d using 1 <;> rfl
  ext i
  fin_cases i
  change fderiv ℝ (fun y : E => c * axis y + d) x (EuclideanSpace.single 0 1) = c
  rw [hh.fderiv]
  change c * axis (EuclideanSpace.single 0 1) = c
  simp

lemma smoothDomain : IsSmoothBoundedDomain D N := by
  have hc : IsCompact (axis ⁻¹' Icc (0:ℝ) 1) :=
    axis.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hf (x : E) (hx : x ∈ frontier D) : axis x = 0 ∨ axis x = 1 := by
    have he := axis.toHomeomorph.preimage_frontier J
    change axis ⁻¹' frontier J = frontier D at he
    rw [← he] at hx
    have hx' : axis x ∈ frontier J := hx
    simpa [J, frontier_Ioo (by norm_num : (0:ℝ) < 1)] using hx'
  refine ⟨isOpen_Ioo.preimage axis.continuous, ?_, hc.isBounded.subset (preimage_mono Ioo_subset_Icc_self), ?_⟩
  · have h : IsConnected J := (convex_Ioo (0:ℝ) 1).isConnected (nonempty_Ioo.mpr zero_lt_one)
    convert h.image axis.symm axis.symm.continuous.continuousOn using 1
    ext x
    constructor
    · intro hx
      exact ⟨axis x, hx, axis.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change axis (axis.symm y) ∈ J
      simpa only [axis.apply_symm_apply] using hy
  · intro x hx
    have he : frontier D = axis ⁻¹' frontier J := (axis.toHomeomorph.preimage_frontier J).symm
    rcases hf x hx with h | h
    · refine ⟨axis ⁻¹' Iio 1, (fun y => (-1:ℝ) * axis y + 0),
        isOpen_Iio.preimage axis.continuous, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change axis x < 1
        rw [h]; norm_num
      · exact ((contDiff_const.mul axis.toContinuousLinearEquiv.contDiff).add contDiff_const).contDiffOn
      · ext y
        change (axis y < 1 ∧ 0 < axis y ∧ axis y < 1) ↔
          (axis y < 1 ∧ (-1:ℝ) * axis y + 0 < 0)
        exact ⟨fun hy => ⟨hy.1, by linarith [hy.2.1]⟩, fun hy => ⟨hy.1, by linarith [hy.2], hy.1⟩⟩
      · rw [he]
        ext y
        simp only [mem_inter_iff, mem_preimage, J, frontier_Ioo zero_lt_one, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, mem_Iio]
        constructor <;> intro hy
        · rcases hy.2 with hh | hh
          · exact ⟨hy.1, by linarith⟩
          · linarith [hy.1]
        · exact ⟨hy.1, Or.inl (by linarith [hy.2])⟩
      · rw [grad_linear]
        intro hh
        have := congrArg axis hh
        simp at this
      · rw [grad_linear]
        simp [N, h]
        ext i
        fin_cases i
        simp
    · refine ⟨axis ⁻¹' Ioi 0, (fun y => (1:ℝ) * axis y + (-1)),
        isOpen_Ioi.preimage axis.continuous, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change 0 < axis x
        rw [h]; norm_num
      · exact ((contDiff_const.mul axis.toContinuousLinearEquiv.contDiff).add contDiff_const).contDiffOn
      · ext y
        change (0 < axis y ∧ 0 < axis y ∧ axis y < 1) ↔
          (0 < axis y ∧ (1:ℝ) * axis y + (-1) < 0)
        exact ⟨fun hy => ⟨hy.1, by linarith [hy.2.2]⟩, fun hy => ⟨hy.1, hy.1, by linarith [hy.2]⟩⟩
      · rw [he]
        ext y
        simp only [mem_inter_iff, mem_preimage, J, frontier_Ioo zero_lt_one, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, mem_Ioi]
        constructor <;> intro hy
        · rcases hy.2 with hh | hh
          · linarith [hy.1]
          · exact ⟨hy.1, by linarith⟩
        · exact ⟨hy.1, Or.inr (by linarith [hy.2])⟩
      · rw [grad_linear]
        intro hh
        have := congrArg axis hh
        simp at this
      · rw [grad_linear]
        simp [N, h]

noncomputable def F (x : ℝ) : ℝ := x ^ (-(1/2 : ℝ))
noncomputable def U (p : ℝ × E) : ℝ := F (p.1 + axis p.2)
noncomputable def V (p : ℝ × ℝ) : ℝ := F (p.1 + p.2)
noncomputable abbrev μ : Measure ℝ := volume.restrict J
instance : IsFiniteMeasure μ := ⟨by
  change volume.restrict (Ioo (0:ℝ) 1) univ < ⊤
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top⟩
noncomputable def P : (ℝ × ℝ) ≃ᵐ (ℝ × E) :=
  (MeasurableEquiv.refl ℝ).prodCongr axis.symm.toHomeomorph.toMeasurableEquiv

lemma axisMP : MeasurePreserving axis (volume.restrict D) μ :=
  axis.measurePreserving.restrict_preimage measurableSet_Ioo
lemma axisMP' : MeasurePreserving axis.symm μ (volume.restrict D) := by
  have h := axisMP
  refine ⟨axis.symm.continuous.measurable, ?_⟩
  rw [← h.map_eq, Measure.map_map axis.symm.continuous.measurable h.measurable]
  simp
lemma PMP : MeasurePreserving P (μ.prod μ) (volume.restrict (OMA.S_mo_382589.cylinder 1 D 1)) := by
  change MeasurePreserving P (μ.prod μ) (((volume : Measure ℝ).prod (volume : Measure E)).restrict (J ×ˢ D))
  rw [← Measure.prod_restrict]
  exact (MeasurePreserving.id μ).prod axisMP'
lemma PMP' : MeasurePreserving P.symm (volume.restrict (OMA.S_mo_382589.cylinder 1 D 1)) (μ.prod μ) := by
  refine ⟨P.symm.measurable, ?_⟩
  rw [← PMP.map_eq, Measure.map_map P.symm.measurable P.measurable]
  simp

lemma intF : Integrable F μ := by
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)

lemma memV : MemLp V 2 (μ.prod μ) := by
  have hm : Measurable V := by
    unfold V F
    fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  apply (intF.mul_prod intF).mono' (hm.pow_const 2).aestronglyMeasurable
  rw [μ, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  have ht : 0 < p.1 := hp.1.1
  have hx : 0 < p.2 := hp.2.1
  have hs : 0 < p.1 + p.2 := add_pos ht hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold V F
  rw [← Real.rpow_mul_natCast hs.le, show (-(1/2:ℝ)) * (2:ℕ) = -1 by norm_num,
    ← Real.mul_rpow ht.le hx.le, Real.rpow_neg (mul_nonneg ht.le hx.le),
    Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
  apply inv_anti₀ (Real.sqrt_pos.2 (mul_pos ht hx))
  have hs' := Real.sq_sqrt (mul_nonneg ht.le hx.le)
  nlinarith [sq_nonneg p.1, sq_nonneg p.2, Real.sqrt_nonneg (p.1*p.2)]

lemma memU : MemLp U 2 (volume.restrict (OMA.S_mo_382589.cylinder 1 D 1)) := by
  convert memV.comp_measurePreserving PMP' using 1
  funext p
  rfl
noncomputable def L : (ℝ × ℝ) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (axis.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

noncomputable def pt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := deriv (fun s => f (s, p.2)) p.1
noncomputable def px (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := deriv (fun s => f (p.1, s)) p.2

lemma pt_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    pt f p = fderiv ℝ f p (1, 0) := by
  have hh : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hh).deriv

lemma px_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    px f p = fderiv ℝ f p (0, 1) := by
  have hh : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hh).deriv

lemma cdpt {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pt f) := by
  rw [show pt f = _ from funext (pt_eq hf)]
  exact (hf.fderiv_right (by exact le_rfl)).clm_apply contDiff_const

lemma cdpx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (px f) := by
  rw [show px f = _ from funext (px_eq hf)]
  exact (hf.fderiv_right (by exact le_rfl)).clm_apply contDiff_const

lemma pull_space {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ ∞ (φ ∘ L)) :
    spacePartial 0 φ ∘ L = px (φ ∘ L) := by
  funext p
  have hd : HasDerivAt (fun s : ℝ => φ (p.1, axis.symm s)) (px (φ ∘ L) p) p.2 := by
    have hc : ContDiff ℝ ∞ (fun s : ℝ => (φ ∘ L) (p.1, s)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    exact (hc.differentiable (by simp) _).hasDerivAt
  have hcomp := hd.hasFDerivAt.comp (axis.symm p.2) axis.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have he : (fun s : E => (fun r : ℝ => φ (p.1, axis.symm r)) (axis s)) =
      (fun s : E => φ (p.1, s)) := by
    funext y
    change φ (p.1, axis.symm (axis y)) = φ (p.1, y)
    rw [axis.symm_apply_apply]
  change HasFDerivAt (fun s : E => (fun r : ℝ => φ (p.1, axis.symm r)) (axis s)) _ _ at hcomp
  rw [he] at hcomp
  change fderiv ℝ (fun s : E => φ (p.1, s)) (axis.symm p.2) (EuclideanSpace.single 0 1) = _
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]

lemma pull_time (φ : ℝ × E → ℝ) : timeDeriv φ ∘ L = pt (φ ∘ L) := rfl

lemma pull_wave {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ ∞ (φ ∘ L)) (p : ℝ × ℝ) :
    waveOp φ (L p) = pt (pt (φ ∘ L)) p - px (px (φ ∘ L)) p := by
  unfold waveOp
  rw [Fin.sum_univ_one]
  rw [← pull_time φ, ← pull_time (timeDeriv φ)]
  have hs := pull_space hφ
  have hs' := pull_space (φ := spacePartial 0 φ) (by rw [hs]; exact cdpx hφ)
  rw [hs] at hs'
  exact congrArg (fun z : ℝ => timeDeriv (timeDeriv φ) (L p) - z) (congrFun hs' p)

lemma compact_mul {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun p => V p * g p) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn hg.continuousOn
  apply (memV.integrable (by norm_num)).mul_bdd hg.aestronglyMeasurable
  rw [μ, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

lemma ibp (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∫ s in J, F (s+a) * deriv (deriv g) s =
    (F (1+a) * deriv g 1 - deriv F (1+a) * g 1) -
    (F a * deriv g 0 - deriv F a * g 0) +
    ∫ s in J, deriv (deriv F) (s+a) * g s := by
  have hF : ContDiffOn ℝ ∞ F (Ioi 0) := by
    intro x hx
    exact ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt)
  have hF1 : ContDiffOn ℝ ∞ (deriv F) (Ioi 0) :=
    hF.deriv_of_isOpen isOpen_Ioi (by simp)
  have hF2 : ContDiffOn ℝ ∞ (deriv (deriv F)) (Ioi 0) :=
    hF1.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg1 : ContDiff ℝ ∞ (deriv g) := hg.deriv'
  have hg2 : ContDiff ℝ ∞ (deriv (deriv g)) := hg1.deriv'
  have hpos : MapsTo (fun s : ℝ => s+a) (Icc 0 1) (Ioi 0) :=
    fun s hs => add_pos_of_nonneg_of_pos hs.1 ha
  have h₁ : ContinuousOn (fun s => F (s+a) * deriv (deriv g) s) (Icc 0 1) :=
    (hF.continuousOn.comp (continuous_id.add continuous_const).continuousOn hpos).mul hg2.continuous.continuousOn
  have h₂ : ContinuousOn (fun s => deriv (deriv F) (s+a) * g s) (Icc 0 1) :=
    (hF2.continuousOn.comp (continuous_id.add continuous_const).continuousOn hpos).mul hg.continuous.continuousOn
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => F (s+a) * deriv g s - deriv F (s+a) * g s)
        (F (s+a) * deriv (deriv g) s - deriv (deriv F) (s+a) * g s) s := by
    have hfa := ((hF.differentiableOn (by simp) (s+a) (hpos hs)).differentiableAt
      (isOpen_Ioi.mem_nhds (hpos hs))).hasDerivAt
    have hfb := ((hF1.differentiableOn (by simp) (s+a) (hpos hs)).differentiableAt
      (isOpen_Ioi.mem_nhds (hpos hs))).hasDerivAt
    have ht := (hasDerivAt_id s).add_const a
    have he := ((hfa.comp s ht).mul (hg1.differentiable (by simp) s).hasDerivAt).sub
      ((hfb.comp s ht).mul (hg.differentiable (by simp) s).hasDerivAt)
    convert he using 1 <;> first | rfl | (simp only [Function.comp_apply, id_eq, mul_one]; ring)
  rw [← uIcc_of_le zero_le_one] at h₁ h₂
  have hi₁ := h₁.intervalIntegrable (μ := volume)
  have hi₂ := h₂.intervalIntegrable (μ := volume)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun s hs => hd s (by simpa [uIcc_of_le zero_le_one] using hs))
    (hi₁.sub hi₂)
  rw [intervalIntegral.integral_sub hi₁ hi₂] at hi
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, zero_add] at hi
  dsimp [J]
  linarith

lemma zero_near {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) :
    f =ᶠ[𝓝 p] 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with q hq
  exact Function.notMem_support.mp (fun h => hq (subset_closure h))

lemma zero_pt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) : pt f p = 0 := by
  have hh := (zero_near h).comp_tendsto
    ((continuous_id.prodMk continuous_const : Continuous (fun s : ℝ => (s, p.2))).tendsto p.1)
  simpa [pt, Function.comp_def] using hh.deriv_eq

lemma zero_px {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : p ∉ tsupport f) : px f p = 0 := by
  have hh := (zero_near h).comp_tendsto
    ((continuous_const.prodMk continuous_id : Continuous (fun s : ℝ => (p.1, s))).tendsto p.2)
  simpa [px, Function.comp_def] using hh.deriv_eq

lemma green {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Iio 1 ×ˢ J) (h0 : ∀ x ∈ J, f (0,x) = 0) :
    ∫ p, V p * (pt (pt f) p - px (px f) p) ∂(μ.prod μ) =
    - ∫ x in J, F x * pt f (0,x) := by
  let G := fun p : ℝ × ℝ => deriv (deriv F) (p.1+p.2) * f p
  have hF : ContDiffOn ℝ ∞ F (Ioi 0) := by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hF1 : ContDiffOn ℝ ∞ (deriv F) (Ioi 0) := hF.deriv_of_isOpen isOpen_Ioi (by simp)
  have hF2 : ContDiffOn ℝ ∞ (deriv (deriv F)) (Ioi 0) := hF1.deriv_of_isOpen isOpen_Ioi (by simp)
  have hc : ContinuousOn G (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    intro p hp
    by_cases h : 0 < p.1+p.2
    · have hcont := (hF2.continuousOn (p.1+p.2) h).continuousAt (isOpen_Ioi.mem_nhds h)
      have hs' : ContinuousAt (fun q : ℝ × ℝ => q.1 + q.2) p :=
        (continuous_fst.add continuous_snd).continuousAt
      have hcd : ContinuousAt (fun q : ℝ × ℝ => deriv (deriv F) (q.1+q.2)) p := ContinuousAt.comp (f := fun q : ℝ × ℝ => q.1 + q.2) hcont hs'
      exact (hcd.mul hf.continuous.continuousAt).continuousWithinAt
    · have hp' : p ∉ tsupport f := by
        intro hn
        exact h (add_pos_of_nonneg_of_pos hp.1.1 (hs hn).2.1)
      have hz := zero_near hp'
      have hG : G =ᶠ[𝓝 p] 0 := by
        filter_upwards [hz] with q hq
        simp [G, hq]
      exact (continuousAt_const.congr hG.symm).continuousWithinAt
  have iG : Integrable G (μ.prod μ) := by
    rw [μ, Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have it := compact_mul (cdpt (cdpt hf)).continuous
  have ix := compact_mul (cdpx (cdpx hf)).continuous
  simp only [mul_sub]
  rw [integral_sub it ix, integral_prod_symm _ it, integral_prod _ ix]
  have ht (x : ℝ) (hx : x ∈ J) :
      ∫ t in J, V (t,x) * pt (pt f) (t,x) =
        -(F x * pt f (0,x)) + ∫ t in J, G (t,x) := by
    have hh := ibp x hx.1 (fun t => f (t,x)) (hf.comp (contDiff_id.prodMk contDiff_const))
    have hz : (1,x) ∉ tsupport f := fun hn => (lt_irrefl (1:ℝ)) (hs hn).1
    change (∫ t in J, F (t+x) * pt (pt f) (t,x)) = _
    change (∫ t in J, F (t+x) * pt (pt f) (t,x)) =
      (F (1+x) * pt f (1,x) - deriv F (1+x) * f (1,x)) -
      (F x * pt f (0,x) - deriv F x * f (0,x)) + ∫ t in J, G (t,x) at hh
    simpa [zero_pt hz, (zero_near hz).eq_of_nhds, h0 x hx] using hh
  have hx (t : ℝ) (ht : t ∈ J) :
      ∫ x in J, V (t,x) * px (px f) (t,x) = ∫ x in J, G (t,x) := by
    have hh := ibp t ht.1 (fun x => f (t,x)) (hf.comp (contDiff_const.prodMk contDiff_id))
    have hz0 : (t,0) ∉ tsupport f := fun hn => (lt_irrefl (0:ℝ)) (hs hn).2.1
    have hz1 : (t,1) ∉ tsupport f := fun hn => (lt_irrefl (1:ℝ)) (hs hn).2.2
    change (∫ x in J, F (x+t) * px (px f) (t,x)) =
      (F (1+t) * px f (t,1) - deriv F (1+t) * f (t,1)) -
      (F t * px f (t,0) - deriv F t * f (t,0)) +
      ∫ x in J, deriv (deriv F) (x+t) * f (t,x) at hh
    simpa [G, V, add_comm, zero_px hz0, zero_px hz1, (zero_near hz0).eq_of_nhds,
      (zero_near hz1).eq_of_nhds] using hh
  have hte : (∫ x in J, ∫ t in J, V (t,x) * pt (pt f) (t,x)) =
      ∫ x in J, (-(F x * pt f (0,x)) + ∫ t in J, G (t,x)) :=
    integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo ht)
  have hxe : (∫ t in J, ∫ x in J, V (t,x) * px (px f) (t,x)) =
      ∫ t in J, ∫ x in J, G (t,x) :=
    integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hx)
  change (∫ x in J, ∫ t in J, V (t,x) * pt (pt f) (t,x)) -
    (∫ t in J, ∫ x in J, V (t,x) * px (px f) (t,x)) = _
  rw [hte, hxe]
  have hcon := (cdpt hf).continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun x : ℝ => ((0:ℝ), x)))
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hcon.continuousOn
  have hB : Integrable (fun x => F x * pt f (0,x)) μ :=
    intF.mul_bdd hcon.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun x hx => hC x (Ioo_subset_Icc_self hx)))
  have hsum : (∫ x in J, -(F x * pt f (0,x)) + ∫ t in J, G (t,x)) =
      (∫ x in J, -(F x * pt f (0,x))) + ∫ x in J, ∫ t in J, G (t,x) :=
    integral_add (f := fun x => -(F x * pt f (0,x))) (g := fun x => ∫ t in J, G (t,x))
      hB.neg iG.integral_prod_right
  rw [hsum, integral_neg]
  have hswap : (∫ x in J, ∫ t in J, G (t,x)) = ∫ t in J, ∫ x in J, G (t,x) :=
    (integral_prod_symm G iG).symm.trans (integral_prod G iG)
  rw [hswap]
  ring

lemma greenE {φ : ℝ × E → ℝ} (hc : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Iio 1 ×ˢ D) (h0 : ∀ x ∈ D, φ (0,x) = 0) :
    ∫ p in OMA.S_mo_382589.cylinder 1 D 1, U p * waveOp φ p =
      -∫ x in J, F x * timeDeriv φ (0,axis.symm x) := by
  have hp : tsupport (φ ∘ L) ⊆ Iio 1 ×ˢ J := by
    intro p h
    have hh := hs (tsupport_comp_subset_preimage _ L.continuous h)
    exact ⟨hh.1, by
      have hh' : axis (axis.symm p.2) ∈ J := hh.2
      simpa only [axis.apply_symm_apply] using hh'⟩
  have hcd := hc.comp L.contDiff
  have hw := green hcd hp (fun x hx => h0 (axis.symm x) (by
    change axis (axis.symm x) ∈ J
    simpa only [axis.apply_symm_apply] using hx))
  rw [← PMP.integral_comp P.measurableEmbedding]
  change (∫ p, V p * waveOp φ (L p) ∂(μ.prod μ)) = _
  simp_rw [pull_wave hcd]
  exact hw

lemma dist : IsDistributionalWaveSolution D 1 U := by
  refine ⟨memU, ?_⟩
  intro φ hφ
  have hs : tsupport φ ⊆ Iio 1 ×ˢ D := fun p hp =>
    ⟨(hφ.2.2 hp).1.2, (hφ.2.2 hp).2⟩
  have hz (x : E) : (0,x) ∉ tsupport φ := fun h => (lt_irrefl (0:ℝ)) (hφ.2.2 h).1.1
  rw [greenE hφ.1 hs (fun x _ => Function.notMem_support.mp (fun h => hz x (subset_closure h)))]
  have he (x : ℝ) : timeDeriv φ (0,axis.symm x) = 0 := by
    apply zero_pt (f := φ ∘ L) (p := (0,x))
    exact fun h => hz _ (tsupport_comp_subset_preimage _ L.continuous h)
  simp_rw [he, mul_zero, integral_zero, neg_zero]
noncomputable def bt : ContDiffBump (0 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

lemma testIdentity (g : E → ℝ) (hg : ∀ φ : ℝ × E → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Iio 1 ×ˢ D →
      (∀ x ∈ D, φ (0,x) = 0) →
      ∫ p in OMA.S_mo_382589.cylinder 1 D 1, U p * waveOp φ p =
        -∫ x in D, g x * timeDeriv φ (0,x))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ J) :
    ∫ x in J, g (axis.symm x) * ψ x = ∫ x in J, F x * ψ x := by
  let φ : ℝ × E → ℝ := fun p => (p.1 * bt p.1) * ψ (axis p.2)
  have hc : ContDiff ℝ ∞ φ :=
    ((contDiff_fst.mul (bt.contDiff.comp contDiff_fst))).mul
      (hψ.comp (axis.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  have hs : tsupport φ ⊆ tsupport (bt : ℝ → ℝ) ×ˢ (axis ⁻¹' tsupport ψ) := by
    apply closure_minimal _ (isClosed_closure.prod (isClosed_closure.preimage axis.continuous))
    intro p hp
    change φ p ≠ 0 at hp
    constructor
    · exact subset_closure (show bt p.1 ≠ 0 from fun h => hp (by simp [φ,h]))
    · exact subset_closure (show ψ (axis p.2) ≠ 0 from fun h => hp (by change p.1 * bt p.1 * ψ (axis p.2) = 0; rw [h, mul_zero]))
  have hsc : HasCompactSupport φ := by
    apply ((bt.hasCompactSupport).prod (axis.toHomeomorph.isCompact_preimage.mpr hcψ)).of_isClosed_subset
      isClosed_closure hs
  have hs' : tsupport φ ⊆ Iio 1 ×ˢ D := by
    intro p hp
    obtain ⟨ht,hx⟩ := hs hp
    rw [bt.tsupport_eq] at ht
    change |p.1 - 0| ≤ 1/2 at ht
    refine ⟨?_, hsψ hx⟩
    change p.1 < 1
    linarith [(abs_le.mp ht).2]
  have hh (x : E) : timeDeriv φ (0,x) = ψ (axis x) := by
    have hh : (fun t : ℝ => φ (t,x)) =ᶠ[𝓝 0] fun t => t * ψ (axis x) := by
      filter_upwards [bt.eventuallyEq_one] with t ht
      simp [φ,ht]
    exact hh.deriv_eq.trans (by simp)
  have hz : ∀ x ∈ D, φ (0,x) = 0 := fun x _ => by simp [φ]
  have he := (hg φ hc hsc hs' hz).symm.trans (greenE hc hs' hz)
  simp_rw [hh] at he
  rw [← axisMP'.integral_comp axis.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x => g x * ψ (axis x))] at he
  simpa only [axis.apply_symm_apply, neg_inj] using he

noncomputable def bx (k : ℕ) : ContDiffBump (1/2 : ℝ) where
  rIn := 1/2 - 1/((k:ℝ)+3)
  rOut := 1/2 - 1/(2*((k:ℝ)+3))
  rIn_pos := by
    have hp : (0:ℝ) ≤ k := Nat.cast_nonneg _
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by linarith : 0 < (k:ℝ)+3)).2
    linarith
  rIn_lt_rOut := by
    have hp : (0:ℝ) ≤ k := Nat.cast_nonneg _
    apply sub_lt_sub_left
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

lemma bxsub (k : ℕ) : tsupport (bx k : ℝ → ℝ) ⊆ J := by
  rw [(bx k).tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  have hp : (0:ℝ) < 1 / (2*((k:ℝ)+3)) := by positivity
  change x ∈ Ioo (0:ℝ) 1
  dsimp [bx] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma bxcover (x : ℝ) (hx : x ∈ J) : ∃ k : ℕ, bx k x = 1 := by
  have hp : 0 < (1/2:ℝ) - |x-1/2| := by
    apply sub_pos.mpr
    apply abs_lt.mpr
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / ((1/2:ℝ) - |x-1/2|))
  refine ⟨k, (bx k).one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x-1/2| ≤ 1/2 - 1/((k:ℝ)+3)
  have hq : (0:ℝ) < (k:ℝ)+3 := by positivity
  have hk' := (div_lt_iff₀ hp).mp hk
  have hq' := (div_lt_iff₀ hq).mpr (show 1 < ((1/2:ℝ) - |x-1/2|)*((k:ℝ)+3) by nlinarith)
  linarith

lemma noInitial : ¬ HasInitialL2Trace D 1 U := by
  rintro ⟨g, hg, hid⟩
  let g' : ℝ → ℝ := g ∘ axis.symm
  have hg' : MemLp g' 2 μ := hg.comp_measurePreserving axisMP'
  have hgI := hg'.integrable (by norm_num)
  have he (k : ℕ) : ∀ᵐ x ∂μ, g' x * bx k x = F x * bx k x := by
    have hb (x : ℝ) : ‖bx k x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (bx k).nonneg]
      exact (bx k).le_one
    have hib : Integrable (fun x => g' x * bx k x) μ :=
      hgI.mul_bdd (bx k).continuous.aestronglyMeasurable (Eventually.of_forall hb)
    have hif : Integrable (fun x => F x * bx k x) μ :=
      intF.mul_bdd (bx k).continuous.aestronglyMeasurable (Eventually.of_forall hb)
    apply ae_eq_of_integral_contDiff_smul_eq hib.locallyIntegrable hif.locallyIntegrable
    intro ψ hψ hψc
    have hh := testIdentity g hid (fun x => bx k x * ψ x)
      ((bx k).contDiff.mul hψ) ((bx k).hasCompactSupport.mul_right)
      (tsupport_mul_subset_left.trans (bxsub k))
    change (∫ x, g' x * (bx k x * ψ x) ∂μ) = ∫ x, F x * (bx k x * ψ x) ∂μ at hh
    simpa only [smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using hh
  have heq : g' =ᵐ[μ] F := by
    filter_upwards [ae_all_iff.mpr he, ae_restrict_mem measurableSet_Ioo] with x hx hx'
    obtain ⟨k,hk⟩ := bxcover x hx'
    simpa [hk] using hx k
  have hFF : MemLp F 2 μ := hg'.ae_eq heq
  have hsq := (memLp_two_iff_integrable_sq hFF.aestronglyMeasurable).mp hFF
  have hi : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) J := by
    apply hsq.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp [F]
    rw [← Real.rpow_mul_natCast (le_of_lt hx.1)]
    norm_num
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) zero_lt_one).mp hi
  linarith

end MO382589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382589.main) := by
  intro h
  have hh := h 1 (by norm_num) MO382589.D MO382589.N MO382589.smoothDomain
    1 zero_lt_one MO382589.U MO382589.dist
  exact MO382589.noInitial hh.2.1
