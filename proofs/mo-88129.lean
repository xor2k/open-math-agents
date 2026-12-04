import OMAStatements.S_mo_88129

open OMA.S_mo_88129
open MeasureTheory Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  let : MeasurableSpace (OnePoint E) := borel _
  let : BorelSpace (OnePoint E) := ⟨rfl⟩
  constructor
  · intro μ
    constructor
    · intro h f _
      exact ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp h f
    · intro h
      rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
      intro f
      let g : BoundedContinuousFunction (OnePoint E) ℝ :=
        f - BoundedContinuousFunction.const (OnePoint E) (f OnePoint.infty)
      have hg : g OnePoint.infty = 0 := by simp [g]
      have heq (x : E) :
          (∫ y, f y ∂(μ x : Measure (OnePoint E))) =
          (∫ y, g y ∂(μ x : Measure (OnePoint E))) + f OnePoint.infty := by
        have hfun : (fun y => f y) = fun y => g y + f OnePoint.infty := by
          funext y
          simp [g]
        have hgi : Integrable (⇑g) (μ x : Measure (OnePoint E)) := by
          first
          | exact g.integrable (μ := (μ x : Measure (OnePoint E)))
          | exact g.integrable (μ x : Measure (OnePoint E))
          | exact?
        have hci : Integrable (fun _ : OnePoint E => f OnePoint.infty)
            (μ x : Measure (OnePoint E)) := integrable_const _
        rw [hfun, integral_add hgi hci]
        simp
      simp only [heq]
      exact (h g hg).add continuous_const
  · intro Ω _ P _ X hX hcont f _
    rw [continuous_iff_continuousAt]
    intro p
    have : FirstCountableTopology E := inferInstance
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => ‖f‖)
    · exact Eventually.of_forall fun q => (f.continuous.measurable.comp (hX q.1 q.2)).aestronglyMeasurable
    · exact Eventually.of_forall fun q => Eventually.of_forall fun ω => f.norm_coe_le_norm (X q.1 q.2 ω)
    · exact integrable_const _
    · filter_upwards [hcont] with ω hω
      exact (f.continuous.comp hω).continuousAt
