import OMAStatements.S_mo_432449

open OMA.S_mo_432449
open MeasureTheory ProbabilityTheory Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _
  change ∃ ν : Kernel X Z, _
  letI : Nonempty Z := nonempty_of_isProbabilityMeasure γ
  let p : Z → X × Z := fun z => (π z, z)
  have hp : Measurable p := hπ.prodMk measurable_id
  let ρ := Measure.map p γ
  letI : IsProbabilityMeasure ρ := by
    constructor
    change Measure.map p γ univ = 1
    rw [Measure.map_apply hp MeasurableSet.univ]
    simp
  let ν := ρ.condKernel
  have hfst : ρ.fst = Measure.map π γ := by
    change Measure.map Prod.fst (Measure.map p γ) = _
    rw [Measure.map_map measurable_fst hp]
    rfl
  have hsnd : Measure.map Prod.snd ρ = γ := by
    change Measure.map Prod.snd (Measure.map p γ) = γ
    rw [Measure.map_map measurable_snd hp]
    exact Measure.map_id
  have hdecomp : (Measure.map π γ) ⊗ₘ ν = ρ := by
    rw [← hfst]
    exact ρ.disintegrate ν
  let s : Set (X × Z) := {q | π q.2 = q.1}ᶜ
  have hs : MeasurableSet s := (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).compl
  have hzero : ρ s = 0 := by
    change Measure.map p γ s = 0
    rw [Measure.map_apply hp hs]
    have he : p ⁻¹' s = ∅ := by
      ext z
      simp [p, s]
    rw [he, measure_empty]
  have hae : ∀ᵐ x ∂Measure.map π γ, ν x (π ⁻¹' {x})ᶜ = 0 := by
    rw [← hdecomp, Measure.compProd_apply hs] at hzero
    have hm := Kernel.measurable_kernel_prodMk_left (κ := ν) hs
    have h := (lintegral_eq_zero_iff hm).mp hzero
    filter_upwards [h] with x hx
    exact hx
  refine ⟨ν, inferInstance, hae, ?_, ?_⟩
  · intro C hC
    exact ((Kernel.measurable_coe ν hC).comp hπ).ennreal_toReal
  · intro f hf
    have hf' : Integrable f (Measure.map Prod.snd ρ) := by
      rw [hsnd]
      exact hf
    have hfi : Integrable (fun q : X × Z => f q.2) ρ := hf'.comp_measurable measurable_snd
    calc
      ∫ z, f z ∂γ = ∫ q : X × Z, f q.2 ∂ρ := by
        rw [← hsnd]
        exact integral_map measurable_snd.aemeasurable hf'.aestronglyMeasurable
      _ = ∫ x, (∫ y, f y ∂ν x) ∂Measure.map π γ := by
        rw [← hdecomp] at hfi ⊢
        exact Measure.integral_compProd hfi
      _ = ∫ x, (∫ y in π ⁻¹' {x}, f y ∂ν x) ∂Measure.map π γ := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        have hmem : ∀ᵐ y ∂ν x, y ∈ π ⁻¹' {x} := ae_iff.mpr hx
        rw [Measure.restrict_eq_self_of_ae_mem hmem]
