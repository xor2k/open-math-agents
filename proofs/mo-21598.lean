import OMAStatements.S_mo_21598

open OMA.S_mo_21598

namespace HornTorusProof

private theorem circle_eq (z : UnitCircle) : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
  have h := Complex.sq_norm z.1
  rw [z.property, Complex.normSq_apply] at h
  nlinarith

private theorem radius_nonneg (z : UnitCircle) : 0 ≤ 1 + z.1.re := by
  have h := Complex.abs_re_le_norm z.1
  rw [z.property] at h
  linarith [(abs_le.mp h).1]

/-- Rotating the translated unit circle about the real coordinate axis. -/
private def rotate (p : UnitCircle × UnitCircle) : Horn :=
  ⟨(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im), by
    change (‖((1 + p.1.1.re : ℝ) : ℂ) * p.2.1‖ - 1) ^ 2 + p.1.1.im ^ 2 = 1
    rw [norm_mul, Complex.norm_of_nonneg (radius_nonneg p.1), p.2.property, mul_one]
    linarith only [circle_eq p.1]⟩

private theorem rotate_continuous : Continuous rotate := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp
    (continuous_const.add (Complex.continuous_re.comp (continuous_subtype_val.comp
      continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd) |>.prodMk
    (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst))

private theorem rotate_norm (p : UnitCircle × UnitCircle) :
    ‖(rotate p).1.1‖ = 1 + p.1.1.re := by
  change ‖((1 + p.1.1.re : ℝ) : ℂ) * p.2.1‖ = _
  rw [norm_mul, Complex.norm_of_nonneg (radius_nonneg p.1), p.2.property, mul_one]

private theorem rotate_fiber (p q : UnitCircle × UnitCircle) :
    rotate p = rotate q ↔ collapse.r p q := by
  constructor
  · intro h
    have hre : p.1.1.re = q.1.1.re := by
      have hn := congrArg (fun t : Horn => ‖t.1.1‖) h
      rw [rotate_norm, rotate_norm] at hn
      exact add_left_cancel hn
    have him : p.1.1.im = q.1.1.im := congrArg (fun t : Horn => t.1.2) h
    refine ⟨Subtype.ext (Complex.ext hre him), ?_⟩
    by_cases hp : p.1.1.re = -1
    · exact Or.inl hp
    · refine Or.inr (Subtype.ext ?_)
      have he := congrArg (fun t : Horn => t.1.1) h
      change ((1 + p.1.1.re : ℝ) : ℂ) * p.2.1 =
        ((1 + q.1.1.re : ℝ) : ℂ) * q.2.1 at he
      rw [← hre] at he
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by
        intro hr
        apply hp
        linarith)) he
  · rintro ⟨h, hp | hq⟩
    · apply Subtype.ext
      change (((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im) =
        (((1 + q.1.1.re : ℝ) : ℂ) * q.2.1, q.1.1.im)
      rw [← h, hp]
      simp
    · exact congrArg rotate (Prod.ext h hq)

private theorem rotate_surjective : Function.Surjective rotate := by
  intro t
  let z : UnitCircle := ⟨⟨‖t.1.1‖ - 1, t.1.2⟩, by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [← sq, one_pow] using t.property⟩
  have hr : 1 + z.1.re = ‖t.1.1‖ := by
    change 1 + (‖t.1.1‖ - 1) = ‖t.1.1‖
    ring
  suffices h : ∃ w : UnitCircle, (‖t.1.1‖ : ℂ) * w.1 = t.1.1 by
    obtain ⟨w, hw⟩ := h
    refine ⟨(z, w), Subtype.ext (Prod.ext ?_ rfl)⟩
    change ((1 + z.1.re : ℝ) : ℂ) * w.1 = t.1.1
    rw [hr, hw]
  by_cases ht : t.1.1 = 0
  · exact ⟨⟨1, norm_one⟩, by simp [ht]⟩
  · have hn : ‖t.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    refine ⟨⟨t.1.1 / (‖t.1.1‖ : ℂ), ?_⟩, ?_⟩
    · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)

private theorem unitCircle_compact : CompactSpace UnitCircle := by
  have hs : IsCompact {z : ℂ | ‖z‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  exact isCompact_iff_compactSpace.mp hs

-- adapted from `quotientHomeomorphOfSameFibers` in PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R1.H4.R2.H2.lean
private theorem quotient_homeomorph : Nonempty (Quotient collapse ≃ₜ Horn) := by
  let := unitCircle_compact
  have hq := Topology.IsQuotientMap.of_surjective_continuous rotate_surjective rotate_continuous
  have hf : ∀ p q, collapse.r p q ↔ (Setoid.ker rotate).r p q :=
    fun p q => (rotate_fiber p q).symm
  exact ⟨(Homeomorph.Quotient.congrRight hf).trans
    (hq.homeomorph (f := ⟨rotate, rotate_continuous⟩))⟩

end HornTorusProof

open HornTorusProof in
theorem OMA.solution : type_of% @OMA.S_mo_21598.main :=
  quotient_homeomorph
