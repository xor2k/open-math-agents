import OMAStatements.S_mo_422596

open Filter MeasureTheory OMA.S_mo_422596

theorem OMA.solution : type_of% @OMA.S_mo_422596.main := by
  letI : TopologicalSpace (Fin 2) := ⊥
  letI : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
  letI : DiscreteTopology (Fin 2) := ⟨rfl⟩
  letI : BorelSpace (ℤ → Fin 2) := ⟨rfl⟩
  let x₀ : ℤ → Fin 2 := fun _ => 0
  have hfix : shift x₀ = x₀ := rfl
  have hiter : ∀ n : ℕ, shift^[n] x₀ = x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hcont : Continuous shift := continuous_pi fun k => continuous_apply (k + 1)
  have hmeas : Measurable shift := hcont.measurable
  refine ⟨{x₀}, ?_, ?_, ?_, Measure.dirac x₀, inferInstance, ?_, ?_, ?_⟩
  · exact ⟨⟨x₀, rfl⟩, isClosed_singleton, by rw [Set.image_singleton, hfix]⟩
  · intro Y hYX hYne _ _
    obtain ⟨y, hy⟩ := hYne
    have hyx : y = x₀ := hYX hy
    exact Set.Subset.antisymm hYX (Set.singleton_subset_iff.mpr (hyx ▸ hy))
  · have hwords : ∀ n : ℕ, words {x₀} n = {fun _ => 0} := by
      intro n
      ext w
      simp [words, x₀]
      constructor
      · intro hw
        exact funext fun i => (hw i).symm
      · intro hw i
        simp [hw]
    have hcomp : ∀ n : ℕ, wordComplexity {x₀} n = 1 := by
      intro n
      simp [wordComplexity, hwords n]
    simp [hcomp]
  · simp [Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
  · exact ⟨hmeas, Measure.map_dirac' hmeas x₀⟩
  · intro A B hA hB
    have hconst : ∀ n : ℕ,
        Measure.dirac x₀ (A ∩ (shift^[n] ⁻¹' B)) =
          Measure.dirac x₀ A * Measure.dirac x₀ B := by
      intro n
      have hAB : MeasurableSet (A ∩ (shift^[n] ⁻¹' B)) :=
        hA.inter (hB.preimage (hmeas.iterate n))
      rw [Measure.dirac_apply' _ hAB, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB]
      by_cases hxA : x₀ ∈ A <;> by_cases hxB : x₀ ∈ B <;>
        simp [hxA, hxB, hiter n]
    simp_rw [hconst]
    exact tendsto_const_nhds
