import OMAStatements.S_mo_371845

open MeasureTheory
open OMA.S_mo_371845 (P2 Weights response sigmoid)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371845.main) := by
  intro injectiveForAll
  let sample : ℝ × Weights 1 := (0, 0)
  have responseAtSample (ρ : P2 1) : response ρ sample = (1 / 2 : ℝ) := by
    have : IsProbabilityMeasure ρ.val := ρ.property.1
    norm_num [response, sigmoid, sample]
  have memResponse (ρ : P2 1) : MemLp (response ρ) 2 (Measure.dirac sample) :=
    (memLp_congr_ae (ae_eq_dirac (response ρ))).mpr (memLp_const _)
  let weightLaw (w : Weights 1) : P2 1 :=
    ⟨Measure.dirac w, inferInstance,
      (memLp_congr_ae (ae_eq_dirac id)).mpr (memLp_const w)⟩
  let w : Weights 1 := EuclideanSpace.single (0 : Fin 1) 1
  have hw : w ≠ 0 := by simp [w]
  have sameResponse : response (weightLaw w) =ᵐ[Measure.dirac sample] response (weightLaw 0) := by
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
    rw [responseAtSample, responseAtSample]
  have equalLaws : weightLaw w = weightLaw 0 :=
    injectiveForAll 1 (by decide) (Measure.dirac sample) inferInstance memResponse
      (MemLp.toLp_congr (memResponse _) (memResponse _) sameResponse)
  exact hw (injective_dirac (congrArg Subtype.val equalLaws))
