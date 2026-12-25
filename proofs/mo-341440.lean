import OMAStatements.S_mo_341440

open OMA.S_mo_341440

theorem OMA.solution : type_of% @OMA.S_mo_341440.main := by
  intro C D _ _ F _ _ G _ X ρ h
  let σ := fun g => F.preimage (ρ g)
  have he : ∀ g, F.map (σ g) = ρ g := fun g => F.map_preimage _
  refine ⟨σ, ⟨⟨?_, ?_⟩, he⟩, ?_⟩
  · apply F.map_injective
    rw [he, h.1, F.map_id]
  · intro g k
    apply F.map_injective
    rw [he, h.2, F.map_comp, he, he]
  · rintro τ ⟨_, ht⟩
    funext g
    apply F.map_injective
    rw [ht, he]
