import OMAStatements.S_mo_418004

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_418004

noncomputable section

private abbrev Line := Fin 1 → ℝ

private def scalar (t : ℝ) : ℝ := if 0 < t then 1 else -1

private def coefficient (x : Line) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => scalar (x 0)

private def coordinates : Line ≃ᵐ ℝ :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)

/-- adapted from `ali_base_case` in proofs/mo-243687.lean. -/
private lemma coordinates_preserving : MeasurePreserving coordinates volume volume :=
  measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure ℝ))

private def lineEquiv : Line ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

/-- The sign jump has total variation at most two. -/
private lemma scalar_bv : HasBoundedVariation 1 (fun x : Line => scalar (x 0)) := by
  refine ⟨?_, 2, ?_⟩
  · have hm : Measurable (fun x : Line => scalar (x 0)) := by
      unfold scalar
      exact measurable_const.ite
        (measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin 1))) measurable_const
    apply (locallyIntegrable_const (μ := (volume : Measure Line)) (1 : ℝ)).mono
      hm.aestronglyMeasurable
    filter_upwards [] with x
    by_cases hx : 0 < x 0 <;> simp [scalar, hx]
  · intro φ hφ hcompact hunit
    let g : ℝ → ℝ := fun t => φ (lineEquiv.symm t) 0
    have hg : ContDiff ℝ 1 g :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp
        (hφ.comp lineEquiv.symm.contDiff)
    have hgc : HasCompactSupport g :=
      (hcompact.comp_homeomorph lineEquiv.symm.toHomeomorph).comp_left (g := fun x : Line => x 0)
        rfl
    have hsingle : (Pi.single (0 : Fin 1) (1 : ℝ) : Line) = lineEquiv.symm 1 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [lineEquiv]
    have hd (t : ℝ) : deriv g t = fderiv ℝ φ (lineEquiv.symm t) (Pi.single 0 1) 0 := by
      rw [hsingle]
      change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ∘
        (φ ∘ lineEquiv.symm)) t 1 = _
      rw [fderiv_comp, fderiv_comp]
      · have hlin : fderiv ℝ (⇑lineEquiv.symm) t = lineEquiv.symm.toContinuousLinearMap :=
          lineEquiv.symm.toContinuousLinearMap.fderiv
        rw [hlin, ContinuousLinearMap.fderiv]
        rfl
      · exact hφ.differentiable one_ne_zero _
      · exact lineEquiv.symm.differentiableAt
      · exact ContinuousLinearMap.differentiableAt _
      · exact (hφ.differentiable one_ne_zero _).comp t lineEquiv.symm.differentiableAt
    have hi : Integrable (deriv g) := (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport
      hgc.deriv
    have hsplit : (fun t => scalar t * deriv g t) =
        (Ioi (0 : ℝ)).indicator (deriv g) - (Iic (0 : ℝ)).indicator (deriv g) := by
      funext t
      by_cases ht : 0 < t
      · simp [scalar, ht, not_le.mpr ht]
      · simp [scalar, ht, le_of_not_gt ht]
    have hcalc : (∫ t, scalar t * deriv g t) = -g 0 - g 0 := by
      rw [hsplit]
      change (∫ t, (Ioi (0 : ℝ)).indicator (deriv g) t -
        (Iic (0 : ℝ)).indicator (deriv g) t) = _
      rw [integral_sub (hi.indicator measurableSet_Ioi) (hi.indicator measurableSet_Iic),
        integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
        HasCompactSupport.integral_Ioi_deriv_eq hg hgc,
        HasCompactSupport.integral_Iic_deriv_eq hg hgc]
    have hchange :
        (∫ x : Line, scalar (x 0) * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i 1) i) =
          ∫ t, scalar t * deriv g t := by
      rw [← coordinates_preserving.symm.integral_comp'
        (fun x : Line => scalar (x 0) * ∑ i : Fin 1, fderiv ℝ φ x (Pi.single i 1) i)]
      simp only [Fin.sum_univ_one]
      congr 1
      funext t
      rw [hd]
      rfl
    rw [hchange, hcalc]
    have hsq : (g 0) ^ 2 ≤ 1 := by
      simpa only [Fin.sum_univ_one, g] using hunit (lineEquiv.symm 0)
    have habs : |g 0| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    calc
      |-g 0 - g 0| = |-(2 : ℝ) * g 0| := by ring_nf
      _ ≤ 2 := by rw [abs_mul]; norm_num; linarith

private lemma coefficient_elliptic : UniformlyElliptic 1 1 coefficient := by
  refine ⟨zero_lt_one, ?_⟩
  intro x ξ
  by_cases hx : 0 < x 0 <;>
    simp [coefficient, scalar, hx, dotProduct, Matrix.mul_apply, Matrix.mulVec]

private lemma disagreement_volume (σ : Line → Matrix (Fin 1) (Fin 1) ℝ)
    (hL : IsLocallyLipschitz 1 σ) {c : ℝ} (hell : UniformlyElliptic 1 c σ) :
    volume {x | σ x ≠ coefficient x} = ∞ := by
  let g : ℝ → ℝ := fun t => σ (lineEquiv.symm t) 0 0
  have hentry : Continuous (fun x => σ x 0 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, K, hK⟩ := hL 0 0 x
    exact (hK.continuousOn x (mem_of_mem_nhds hU)).continuousAt hU
  have hg : Continuous g := hentry.comp lineEquiv.symm.continuous
  have hn (t : ℝ) : g t ≠ 0 := by
    intro hzero
    have h := hell.2 (lineEquiv.symm t) (fun _ => 1)
    change σ (lineEquiv.symm t) 0 0 = 0 at hzero
    simp [dotProduct, Matrix.mul_apply, Matrix.mulVec, hzero] at h
    exact hell.1.not_ge h
  have hagree (x : Line) (hx : σ x = coefficient x) :
      g (coordinates x) = scalar (coordinates x) := by
    change g (lineEquiv x) = scalar (x 0)
    simp [g, hx, coefficient]
  refine le_antisymm le_top ?_
  by_cases h : ∃ x : Line, coordinates x ≤ 0 ∧ σ x = coefficient x
  · obtain ⟨x, hx, hxe⟩ := h
    have hgx : g (coordinates x) = -1 := by
      simpa [scalar, not_lt.mpr hx] using hagree x hxe
    calc
      ∞ = volume (coordinates ⁻¹' Ioi (0 : ℝ)) := by
        rw [coordinates_preserving.measure_preimage_equiv, Real.volume_Ioi]
      _ ≤ volume {y | σ y ≠ coefficient y} := by
        apply measure_mono
        intro y hy hye
        have hgy : g (coordinates y) = 1 := by
          simpa [scalar, show 0 < coordinates y from hy] using hagree y hye
        obtain ⟨z, hz⟩ := intermediate_value_univ _ _ hg
          (show (0 : ℝ) ∈ Icc (g (coordinates x)) (g (coordinates y)) by
            rw [hgx, hgy]
            norm_num)
        exact hn z hz
  · calc
      ∞ = volume (coordinates ⁻¹' Iic (0 : ℝ)) := by
        rw [coordinates_preserving.measure_preimage_equiv, Real.volume_Iic]
      _ ≤ volume {x | σ x ≠ coefficient x} :=
        measure_mono (fun x hx hxe => h ⟨x, hx, hxe⟩)

end

end OMA.S_mo_418004

open OMA.S_mo_418004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418004.main) := by
  intro h
  obtain ⟨c, σn, hL, hell, hlim⟩ :=
    h 1 le_rfl coefficient (fun _ _ => scalar_bv) ⟨1, coefficient_elliptic⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 1 zero_lt_one).exists
  rw [disagreement_volume (σn n) (hL n) (hell n)] at hn
  exact (not_lt_of_ge le_top) hn
