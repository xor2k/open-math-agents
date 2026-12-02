import OMAStatements.S_mo_345362

open MeasureTheory
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd
  dsimp only
  let E := Fin d → ℝ
  let : MeasurableSpace C(E, E) := borel C(E, E)
  let : BorelSpace C(E, E) := ⟨rfl⟩
  let embed : I → C(E, E) := fun t => ContinuousMap.const E (fun _ => (t : ℝ))
  have hembed : Measurable embed :=
    (ContinuousMap.continuous_const'.comp
      (continuous_pi fun _ => continuous_subtype_val)).measurable
  have hinj : Function.Injective embed := by
    intro x y h
    let i : Fin d := ⟨0, hd⟩
    exact Subtype.ext (congrArg (fun f : C(E, E) => f (0 : E) i) h)
  refine ⟨(volume : Measure I).map embed, Measure.isProbabilityMeasure_map hembed.aemeasurable,
    ?_, ?_⟩
  · constructor
    intro f
    rw [Measure.map_apply hembed (measurableSet_singleton f)]
    exact ((Set.subsingleton_singleton (a := f)).preimage hinj).measure_zero _
  · intro g
    have hg : Measurable (fun f : C(E, E) => f.comp g) :=
      (continuous_id.compCM continuous_const).measurable
    have hcomp : (fun f : C(E, E) => f.comp g) ∘ embed = embed :=
      funext fun _ => ContinuousMap.const_comp _ _
    rw [Measure.map_map hg hembed, hcomp]
