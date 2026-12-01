import OMAStatements.S_arxiv_2302_03539

open MeasureTheory OMA.S_arxiv_2302_03539

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03539.main := by
  intro X Y _ _ G H _ _ _ _ E _ _ ρ f hf heq hact ψ β _
  let e : X ≃ᵐ Graph f :=
    { toFun := graphMap f
      invFun := first
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property)
      measurable_toFun := (measurable_id.prodMk hf).subtype_mk
      measurable_invFun := measurable_fst.comp measurable_subtype_coe }
  have action_comm (g : G) : graphAction ρ f heq g ∘ e = e ∘ (fun x : X => g • x) := by
    funext x
    apply e.symm.injective
    change g • x = e.symm (e (g • x))
    rw [e.symm_apply_apply]
  have action_measurable (g : G) : Measurable (graphAction ρ f heq g) := by
    have h : graphAction ρ f heq g = (e ∘ (fun x : X => g • x)) ∘ e.symm := by
      funext p
      simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using
        congrFun (action_comm g) (e.symm p)
    rw [h]
    exact (e.measurable.comp (hact g)).comp e.symm.measurable
  have map_action (μ : Measure X) (g : G) :
      (μ.map e).map (graphAction ρ f heq g) = (μ.map (fun x : X => g • x)).map e := by
    rw [Measure.map_map (action_measurable g) e.measurable,
      Measure.map_map e.measurable (hact g), action_comm g]
  have map_density (μ : Measure X) (g : G) :
      (μ.withDensity (weight ψ β g)).map e =
        (μ.map e).withDensity (fun p => weight ψ β g (first p)) := by
    ext s hs
    rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
      e.measurableEmbedding.restrict_map, lintegral_map_equiv]
    rfl
  have transport (μ : Measure X) :
      Conformal (graphAction ρ f heq) (fun g p => weight ψ β g (first p)) (μ.map e) ↔
        Conformal (fun g x => g • x) (weight ψ β) μ := by
    unfold Conformal
    simp only [Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable,
      map_action, ← map_density, (MeasurableEquiv.map_measurableEquiv_injective e).eq_iff]
  constructor
  · intro μ hμ
    exact (transport μ).2 hμ
  · intro ν hν
    have hmap : (ν.map e.symm).map e = ν := e.map_map_symm
    refine ⟨ν.map e.symm, (transport _).1 ?_, hmap⟩
    rwa [hmap]
