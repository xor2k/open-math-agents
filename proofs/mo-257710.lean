import OMAStatements.S_mo_257710

open MeasureTheory OMA.S_mo_257710

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf
  let : MeasurableSpace Y := m
  let : MeasurableSpace X := m.comap f
  let q : X → Quotient (fiberRelation f) := Quotient.mk _
  let : MeasurableSpace (Quotient (fiberRelation f)) := (m.comap f).map q
  have hf_meas : Measurable f := comap_measurable f
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have hfg : f ∘ g = id := hg.comp_eq_id
  have hg_meas : Measurable g := by
    rw [measurable_comap_iff, hfg]
    exact measurable_id
  refine ⟨?_, ?_, ?_⟩
  · have hq : Measurable q := Measurable.of_le_map le_rfl
    have hmap : Measurable (fiberMap f) := by
      intro s hs
      change MeasurableSet (f ⁻¹' s)
      exact hf_meas hs
    let e : Quotient (fiberRelation f) ≃ Y :=
      { toFun := fiberMap f
        invFun := q ∘ g
        left_inv := fun z => Quotient.inductionOn z fun x =>
          Quotient.sound (show f (g (f x)) = f x from hg (f x))
        right_inv := hg }
    exact ⟨⟨e, hmap, hq.comp hg_meas⟩, rfl⟩
  · intro μ ν
    constructor
    · intro h s hs
      rw [← Measure.map_apply hf_meas hs, h]
    · intro h
      exact Measure.ext fun s hs => (Measure.map_apply hf_meas hs).trans (h s hs)
  · intro ν
    have hν : Measure.map f (Measure.map g ν) = ν := by
      rw [Measure.map_map hf_meas hg_meas, hfg, Measure.map_id]
    refine ⟨Measure.map g ν, hν, ?_⟩
    intro μ hμ
    refine Measure.ext fun s hs => ?_
    -- In Cardona's pullback formula, a measurable s = f ⁻¹' t has f '' s = t,
    -- so any lift of ν takes the value ν t on s.
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    simpa only [Measure.map_apply hf_meas ht] using
      congrArg (fun ρ : Measure Y => ρ t) (hμ.trans hν.symm)
