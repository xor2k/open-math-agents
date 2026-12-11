import OMAStatements.S_mo_450169

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450169.main) := by
  intro h
  let μ : Measure ℝ := Measure.dirac 0
  let F : Filtration ℝ (inferInstance : MeasurableSpace ℝ) := ⊥
  let X : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let P : ℝ → ℝ → Kernel ℝ ℝ := fun _ _ ↦ Kernel.id
  let Q : ℝ → Kernel ℝ ℝ := fun _ ↦ Kernel.id
  have hP : OMA.S_mo_450169.IsTransitionFamily P := by
    refine ⟨fun _ _ _ ↦ inferInstance, fun _ ↦ rfl, ?_⟩
    intro s t u hst htu
    exact Kernel.id_comp Kernel.id
  have hX : ∀ t, Measurable[F t] (X t) := fun _ ↦ measurable_const
  have hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω) :=
    Filter.Eventually.of_forall fun _ ↦ continuous_const
  have hmarkov : ∀ s t, 0 ≤ s → s ≤ t → ∀ f : BoundedContinuousFunction ℝ ℝ,
      μ[fun ω ↦ f (X t ω) | F s] =ᵐ[μ]
        fun ω ↦ ∫ y, f y ∂(P s t (X s ω)) := by
    intro s t hs hst f
    change μ[fun _ ↦ f 1 | F s] =ᵐ[μ] fun _ ↦ ∫ y, f y ∂(Kernel.id (1 : ℝ))
    rw [condExp_const (F.le s)]
    simp [Kernel.id_apply, integral_dirac]
  have hgen : OMA.S_mo_450169.HasGenerator P (fun _ _ _ ↦ 0) := by
    intro t ht f hf x
    simp [P, Kernel.id_apply, integral_dirac]
  have hinv : ∀ t, 0 ≤ t → (Q t).Invariant (Measure.dirac 0) := by
    intro t ht
    exact Measure.id_comp
  have hlim := h μ F X P Q (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) 0 hP hP hX hcont
    hmarkov hgen hgen (fun _ _ _ ↦ tendsto_const_nhds) hinv
  have hfalse : ∀ᵐ ω ∂μ, False := hlim.mono fun ω hω ↦ by
    have hone : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hone hω)
  simpa [μ] using hfalse
