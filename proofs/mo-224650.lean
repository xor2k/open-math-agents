import OMAStatements.S_mo_224650

namespace BanachTopology

private theorem discrete (X : Type*) :
    OMA.S_mo_224650.HasBanachManifoldTopology X := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  let E := Fin 0 → ℝ
  exact ⟨⊥, E, inferInstance, ⟨inferInstance⟩, inferInstance, inferInstance,
    ⟨ChartedSpace.ofDiscreteTopology (M := X) (H := E)⟩⟩

end BanachTopology

theorem OMA.solution : type_of% @OMA.S_mo_224650.main := by
  intro d k H _ I M _ _ _ _ _
  exact BanachTopology.discrete _
