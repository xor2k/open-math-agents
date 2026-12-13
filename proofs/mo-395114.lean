import OMAStatements.S_mo_395114
import Mathlib.Topology.Baire.BaireMeasurable

open Set Filter

namespace OMA.BairePropertyAux

private theorem agrees_iff {X : Type} [TopologicalSpace X] (A U : Set X) :
    (symmDiff A U)ᶜ ∈ residual X ↔ A =ᶠ[residual X] U := by
  rw [Filter.eventuallyEq_set]
  change (symmDiff A U)ᶜ ∈ residual X ↔ {x | x ∈ A ↔ x ∈ U} ∈ residual X
  have h : (symmDiff A U)ᶜ = {x | x ∈ A ↔ x ∈ U} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_symmDiff, Set.mem_setOf_eq]
    tauto
  rw [h]

private theorem baire_iff {X : Type} [TopologicalSpace X] (A : Set X) :
    OMA.S_mo_395114.HasBaireProperty A ↔ BaireMeasurableSet A := by
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  unfold OMA.S_mo_395114.HasBaireProperty
  simp only [agrees_iff]

end OMA.BairePropertyAux

theorem OMA.solution : type_of% @OMA.S_mo_395114.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact (BairePropertyAux.baire_iff U).mpr hU.baireMeasurableSet
  · intro A hA
    exact (BairePropertyAux.baire_iff Aᶜ).mpr
      ((BairePropertyAux.baire_iff A).mp hA).compl
  · intro A hA
    exact (BairePropertyAux.baire_iff (⋃ n, A n)).mpr
      (BaireMeasurableSet.iUnion fun n => (BairePropertyAux.baire_iff (A n)).mp (hA n))
