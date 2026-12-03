import OMAStatements.S_mo_364779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT]
    refine ⟨fun U hU => ?_⟩
    exact hf U fun g hg => ((hT g).mp hg).isOpen_preimage U hU
  · intro h
    let T : TopologicalSpace S :=
      { IsOpen := fun U => ∀ g ∈ F, IsOpen (g ⁻¹' U)
        isOpen_univ := fun g _ => isOpen_univ
        isOpen_inter := fun U V hU hV g hg => (hU g hg).inter (hV g hg)
        isOpen_sUnion := fun s hs g hg => by
          rw [Set.preimage_sUnion]
          exact isOpen_biUnion fun U hU => hs U hU g hg }
    refine ⟨T, fun f => ⟨fun hf => ⟨fun U hU => hU f hf⟩, fun hf => h f hf.isOpen_preimage⟩⟩
