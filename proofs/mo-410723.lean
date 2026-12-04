import OMAStatements.S_mo_410723

open OMA.S_mo_410723
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_410723.main := by
  intro M _ _ _ μ _ F hF
  letI : MeasurableSpace F := MeasurableSpace.generateFrom (openHits F)
  let f : M → F := fun x => ⟨{x}, hF x⟩
  have hpre (U : Set M) : f ⁻¹' hit F U = U := by
    ext x
    change (({x} : Set M) ∩ U).Nonempty ↔ x ∈ U
    constructor
    · rintro ⟨y, hy, hyU⟩
      rw [Set.mem_singleton_iff.mp hy] at hyU
      exact hyU
    · intro hx
      exact ⟨x, by simp, hx⟩
  have hf : Measurable f := by
    apply measurable_generateFrom
    rintro s ⟨U, hU, rfl⟩
    rw [hpre]
    exact hU.measurableSet
  refine ⟨Measure.map f μ, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  · intro U hU
    have hh : MeasurableSet (hit F U) := by
      change MeasurableSpace.GenerateMeasurable (openHits F) (hit F U)
      exact .basic _ ⟨U, hU, rfl⟩
    rw [Measure.map_apply hf hh, hpre]
