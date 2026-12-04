import OMAStatements.S_mo_471236
open OMA.S_mo_471236
open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z tX mX bX dY mY bY tZ mZ bZ ν ρ pν pρ F hF g hg hc hFg
  dsimp only
  have hs (y : Y) : Measurable (fun z : Z => g (y,z)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map hF hg]
    have hcomp : F ∘ g = (Prod.fst : Y × Z → Y) := by
      funext p
      exact hFg p.1 p.2
    rw [hcomp]
    ext A hA
    rw [Measure.map_apply measurable_fst hA]
    have hpre : (Prod.fst : Y × Z → Y) ⁻¹' A = A ×ˢ (Set.univ : Set Z) := by
      ext p
      simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  · intro A hA
    have hsection (y : Y) : (ρ.map (fun z => g (y,z))) A =
        ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) :=
      Measure.map_apply (hs y) hA
    simp only [hsection]
    constructor
    · first
      | exact Measure.measurable_measure_prodMk_left (hg hA)
      | exact measurable_measure_prodMk_left (hg hA)
      | exact?
    · rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
  · intro y
    rw [Measure.map_apply (hs y) (hF (measurableSet_singleton y))]
    have hpre : (fun z : Z => g (y,z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z
      simp [hFg]
    rw [hpre, measure_univ]
  · intro f
    have hfm : Measurable (f : X → ℝ) := f.continuous.measurable
    have hmap (y : Y) : (∫ x, f x ∂ρ.map (fun z => g (y,z))) =
        ∫ z, f (g (y,z)) ∂ρ :=
      integral_map (hs y).aemeasurable hfm.aestronglyMeasurable
    simp only [hmap]
    apply continuous_iff_seqContinuous.mpr
    intro u y hu
    apply tendsto_integral_of_dominated_convergence (fun _ : Z => ‖f‖)
    · intro n
      exact (hfm.comp (hs (u n))).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun z => f.norm_coe_le_norm (g (u n,z))
    · exact Eventually.of_forall fun z =>
        ((f.continuous.comp (hc z)).tendsto y).comp hu
