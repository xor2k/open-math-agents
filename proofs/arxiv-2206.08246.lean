import OMAStatements.S_arxiv_2206_08246

open OMA.S_arxiv_2206_08246
open Set MeasureTheory
open scoped InnerProductSpace Interval

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_08246.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ E G hE T hT u v hu hv hg
    let g : ℝ → H := fun t => G (u t)
    let q : ℝ → ℝ := fun t => ‖v t + g t‖ ^ 2
    have hq : ContinuousOn q (Icc 0 T) := (hv.add hg).norm.pow 2
    have hic : ContinuousOn (fun t => ⟪g t, v t⟫_ℝ) (Icc 0 T) := hg.inner hv
    have hi := hic.intervalIntegrable_of_Icc (μ := volume) hT.le
    have hv2 : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 T :=
      (hv.norm.pow 2).intervalIntegrable_of_Icc hT.le
    have hg2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 T :=
      (hg.norm.pow 2).intervalIntegrable_of_Icc hT.le
    have henergy : (∫ t in 0..T, ⟪g t, v t⟫_ℝ) = E (u T) - E (u 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      exact (hE (u t)).comp_hasDerivAt t (hu t ht)
    have hsum : (∫ t in 0..T, q t) =
        (∫ t in 0..T, ‖v t‖ ^ 2) + 2 * (∫ t in 0..T, ⟪g t, v t⟫_ℝ) +
          (∫ t in 0..T, ‖g t‖ ^ 2) := by
      calc
        _ = ∫ t in 0..T, ‖v t‖ ^ 2 + 2 * ⟪g t, v t⟫_ℝ + ‖g t‖ ^ 2 := by
          apply intervalIntegral.integral_congr
          intro t _
          rw [show q t = ‖v t + g t‖ ^ 2 from rfl, norm_add_sq_real, real_inner_comm]
        _ = _ := by
          rw [intervalIntegral.integral_add (hv2.add (hi.const_mul 2)) hg2,
            intervalIntegral.integral_add hv2 (hi.const_mul 2),
            intervalIntegral.integral_const_mul]
    have hgap : deGiorgiDissipation E G u v T =
        E (u 0) + (1 / 2 : ℝ) * (∫ t in 0..T, q t) := by
      rw [hsum, henergy]
      change E (u T) + (1 / 2 : ℝ) * (∫ t in 0..T, ‖v t‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ t in 0..T, ‖g t‖ ^ 2) = _
      ring
    have hn : 0 ≤ ∫ t in 0..T, q t :=
      intervalIntegral.integral_nonneg_of_forall hT.le (fun t => sq_nonneg _)
    constructor
    · linarith
    · constructor
      · intro hd t ht
        have hz : (∫ t in 0..T, q t) = 0 := by linarith
        have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
          (Filter.Eventually.of_forall (fun t => sq_nonneg ‖v t + g t‖))
          (hq.intervalIntegrable_of_Icc (μ := volume) hT.le)).mp hz
        rw [restrict_Ioc_eq_restrict_Icc] at hae
        have hzero := Measure.eqOn_Icc_of_ae_eq volume hT.ne hae hq continuousOn_const ht
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (by
          change ‖v t + g t‖ ^ 2 = 0 at hzero
          simpa using hzero))
      · intro hd
        have hz : (∫ t in 0..T, q t) = 0 := by
          refine Eq.trans (intervalIntegral.integral_congr ?_) intervalIntegral.integral_zero
          intro t ht
          rw [uIcc_of_le hT.le] at ht
          simp [q, g, hd t ht]
        linarith
  · intro H _ _ E G hE τ hτ x₀ x₁ hm
    let d := x₁ - x₀
    let c : ℝ := 1 / (2 * τ)
    let P : H → ℝ := fun x => E x + c * ‖x - x₀‖ ^ 2
    have hmin : IsMinOn P univ x₁ := isMinOn_univ_iff.mpr hm
    have hp : HasFDerivAt P (innerSL ℝ (G x₁ + (1 / τ : ℝ) • d)) x₁ := by
      have hh := ((hasFDerivAt_id x₁).sub_const x₀).norm_sq.const_mul c
      refine ((hE x₁).add hh).congr_fderiv ?_
      ext y
      simp [d, c, innerSL_apply_apply, inner_add_left, real_inner_smul_left, mul_inv_rev] <;> ring
    have hzero := (isLocalMinOn_univ_iff.mp hmin.localize).hasFDerivAt_eq_zero hp
    have hvzero : G x₁ + (1 / τ : ℝ) • d = 0 := by
      have hh := DFunLike.congr_fun hzero (G x₁ + (1 / τ : ℝ) • d)
      rw [innerSL_apply_apply, ContinuousLinearMap.zero_apply] at hh
      exact inner_self_eq_zero.mp hh
    have heuler : (1 / τ : ℝ) • d = -G x₁ := eq_neg_of_add_eq_zero_right hvzero
    refine ⟨heuler, ?_⟩
    intro hc
    have hpath : HasDerivAt (AffineMap.lineMap x₁ x₀) (x₀ - x₁) (0 : ℝ) := by
      rw [show (AffineMap.lineMap x₁ x₀ : ℝ → H) = (fun t => t • (x₀ - x₁) + x₁) from
        funext (AffineMap.lineMap_apply_module' x₁ x₀)]
      simpa only [one_smul, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (x₀ - x₁)).add_const x₁)
    have hdir : HasDerivAt (E ∘ AffineMap.lineMap x₁ x₀)
        (⟪G x₁, x₀ - x₁⟫_ℝ) (0 : ℝ) := by
      have hFx : HasFDerivAt E (innerSL ℝ (G x₁)) (AffineMap.lineMap x₁ x₀ (0 : ℝ)) := by
        simpa using hE x₁
      exact hFx.comp_hasDerivAt 0 hpath
    have hconv : ConvexOn ℝ (univ : Set ℝ) (E ∘ AffineMap.lineMap x₁ x₀) := by
      simpa using hc.comp_affineMap (AffineMap.lineMap x₁ x₀)
    have hsec := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hdir
    have hbound : ⟪G x₁, x₀ - x₁⟫_ℝ ≤ E x₀ - E x₁ := by
      simpa [slope, Function.comp_def] using hsec
    have hG : G x₁ = -((1 / τ : ℝ) • d) := eq_neg_of_add_eq_zero_left hvzero
    have hin : ⟪G x₁, x₀ - x₁⟫_ℝ = (1 / τ) * ‖d‖ ^ 2 := by
      rw [hG, show x₀ - x₁ = -d by simp [d], inner_neg_neg,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnG : ‖G x₁‖ = (1 / τ) * ‖d‖ := by
      rw [hG, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hτ)]
    change E x₁ + (1 / (2 * τ)) * ‖d‖ ^ 2 + (τ / 2) * ‖G x₁‖ ^ 2 ≤ E x₀
    rw [hnG]
    rw [hin] at hbound
    have hs : (1 / (2 * τ)) * ‖d‖ ^ 2 + (τ / 2) * ((1 / τ) * ‖d‖) ^ 2 =
        (1 / τ) * ‖d‖ ^ 2 := by
      field_simp
      <;> ring
    linarith [hs]
  · intro a b θ hab h κ hh hk
    let s : ℝ → ℝ := fun t => capillarySlope (h t)
    have hparts (φ φ' : ℝ → ℝ)
        (hf : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hf' : ContinuousOn φ' (Icc a b)) :
        (∫ x in a..b, s x * φ' x) =
          s b * φ b - s a * φ a + ∫ x in a..b, κ x * φ x := by
      have hs : ContinuousOn s (Icc a b) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
      have hp : ContinuousOn φ (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
      rw [← sub_neg_eq_add, ← intervalIntegral.integral_neg]
      simp only [← neg_mul]
      apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      · rwa [uIcc_of_le hab.le]
      · rwa [uIcc_of_le hab.le]
      · simpa [min_eq_left hab.le, max_eq_right hab.le] using
          (fun x hx => hh x (Ioo_subset_Icc_self hx) :
            ∀ x ∈ Ioo a b, HasDerivAt s (-κ x) x)
      · simpa [min_eq_left hab.le, max_eq_right hab.le] using
          (fun x hx => hf x (Ioo_subset_Icc_self hx) :
            ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
      · exact hk.neg.intervalIntegrable_of_Icc hab.le
      · exact hf'.intervalIntegrable_of_Icc hab.le
    change _ ↔ -s a = Real.cos θ ∧ s b = Real.cos θ
    constructor
    · intro H
      have htest (c : ℝ) : s b * (b - c) - s a * (a - c) =
          Real.cos θ * ((a - c) + (b - c)) := by
        have hf (x : ℝ) (_ : x ∈ Icc a b) :
            HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
        have h := H (fun t => t - c) (fun _ => 1) hf continuousOn_const
        rw [hparts _ _ hf continuousOn_const] at h
        linarith
      constructor
      · have ha := htest b
        simp only [sub_self, mul_zero, zero_sub, add_zero] at ha
        exact (mul_right_cancel₀ (sub_ne_zero.mpr hab.ne) (by simpa [neg_mul] using ha))
      · have hb := htest a
        simp only [sub_self, mul_zero, sub_zero, zero_add] at hb
        exact mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') hb
    · rintro ⟨ha, hb⟩ φ φ' hf hf'
      change (∫ x in a..b, s x * φ' x) - _ = _
      rw [hparts _ _ hf hf', hb, neg_eq_iff_eq_neg.mp ha]
      ring
