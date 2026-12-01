import OMAStatements.S_mo_231729

open MeasureTheory TopologicalSpace OMA.S_mo_231729
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  intro X E _ _ _ _ _ _ _ sectionAt hspan K hK hmeas ⟨M, hbound⟩
  have measurablePairing (v : E) (hv : v ∈ Submodule.span ℝ (Set.range sectionAt)) :
      Measurable (fun x => ⟪sectionAt x, v⟫) := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y, rfl⟩ := hv
      simp_rw [← hK]
      exact hmeas.comp (measurable_prodMk_right (y := y))
    | zero => simp only [inner_zero_right, measurable_const]
    | add v w _ _ hv hw =>
      simp_rw [inner_add_right]
      exact hv.add hw
    | smul a v _ hv =>
      simp_rw [real_inner_smul_right]
      exact (measurable_const (a := a)).mul hv
  have measurableSection : Measurable sectionAt := by
    let balls : Set (Set E) :=
      {s | ∃ v ∈ Submodule.span ℝ (Set.range sectionAt), ∃ r : ℝ, s = Metric.ball v r}
    have basis : IsTopologicalBasis balls := by
      apply isTopologicalBasis_of_isOpen_of_nhds
      · rintro _ ⟨v, _, r, rfl⟩
        exact Metric.isOpen_ball
      · intro w s hw hs
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs w hw
        obtain ⟨v, hv, hvspan⟩ := Metric.dense_iff.mp hspan w (r / 2) (by positivity)
        have hdist : dist v w < r / 2 := hv
        refine ⟨Metric.ball v (r / 2), ⟨v, hvspan, r / 2, rfl⟩, ?_, ?_⟩
        · exact Metric.mem_ball.mpr (by rwa [dist_comm])
        · exact (Metric.ball_subset (by linarith)).trans hsub
    rw [BorelSpace.measurable_eq (α := E), basis.borel_eq_generateFrom]
    refine measurable_generateFrom ?_
    rintro _ ⟨v, hv, r, rfl⟩
    have diagonal : Measurable (fun x => K (x, x)) := hmeas.comp measurable_diag
    have squareDistance : Measurable
        (fun x => K (x, x) - 2 * ⟪sectionAt x, v⟫ + ‖v‖ ^ 2) :=
      (diagonal.sub (measurable_const.mul (measurablePairing v hv))).add measurable_const
    have distance : Measurable (fun x => dist (sectionAt x) v) := by
      convert Real.continuous_sqrt.measurable.comp squareDistance using 1
      funext x
      rw [Function.comp_apply, hK, real_inner_self_eq_norm_sq, ← norm_sub_sq_real,
        Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
    exact distance measurableSet_Iio
  have sectionIntegrable (a : Measure X) [IsFiniteMeasure a] : Integrable sectionAt a := by
    refine Integrable.of_bound measurableSection.aestronglyMeasurable (Real.sqrt M)
      (Filter.Eventually.of_forall fun x => Real.le_sqrt_of_sq_le ?_)
    rw [← real_inner_self_eq_norm_sq, ← hK]
    exact (le_abs_self _).trans (hbound (x, x))
  have kernelIntegrable (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      Integrable K (a.prod b) :=
    Integrable.of_bound hmeas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hbound p)
  have pairingIntegral (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      (∫ x, ∫ y, K (x, y) ∂b ∂a) =
        ⟪∫ x, sectionAt x ∂a, ∫ y, sectionAt y ∂b⟫ := by
    simp_rw [hK, integral_inner (sectionIntegrable b)]
    let v := ∫ y, sectionAt y ∂b
    calc
      _ = ∫ x, ⟪v, sectionAt x⟫ ∂a :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_comm _ _)
      _ = ⟪v, ∫ x, sectionAt x ∂a⟫ := integral_inner (sectionIntegrable a) v
      _ = _ := real_inner_comm _ _
  have productIntegral (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      (∫ x, ∫ y, K (x, y) ∂b ∂a) = ∫ p, K p ∂(a.prod b) :=
    (integral_prod K (kernelIntegrable a b)).symm
  constructor
  · intro μ
    exact ⟨sectionIntegrable _, sectionIntegrable _⟩
  · intro μ ν
    have splitInner (a : Measure X) [IsFiniteMeasure a] :
        (∫ x, signedIntegral ν (fun y => K (x, y)) ∂a) =
          (∫ x, ∫ y, K (x, y) ∂ν.toJordanDecomposition.posPart ∂a) -
          (∫ x, ∫ y, K (x, y) ∂ν.toJordanDecomposition.negPart ∂a) :=
      integral_sub (kernelIntegrable a _).integral_prod_left
        (kernelIntegrable a _).integral_prod_left
    have splitSigned :
        signedIntegral μ (fun x => signedIntegral ν (fun y => K (x, y))) =
          ((∫ x, ∫ y, K (x, y) ∂ν.toJordanDecomposition.posPart ∂μ.toJordanDecomposition.posPart) -
            (∫ x, ∫ y, K (x, y) ∂ν.toJordanDecomposition.negPart ∂μ.toJordanDecomposition.posPart)) -
          ((∫ x, ∫ y, K (x, y) ∂ν.toJordanDecomposition.posPart ∂μ.toJordanDecomposition.negPart) -
            (∫ x, ∫ y, K (x, y) ∂ν.toJordanDecomposition.negPart ∂μ.toJordanDecomposition.negPart)) := by
      rw [signedIntegral, splitInner, splitInner]
    constructor
    · rw [splitSigned]
      simp only [pairingIntegral, signedIntegral, inner_sub_left]
      simp only [inner_sub_right]
    · rw [splitSigned]
      simp only [productIntegral, signedProductIntegral]
