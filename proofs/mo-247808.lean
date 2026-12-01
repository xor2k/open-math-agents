import OMAStatements.S_mo_247808

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_247808.main := by
  intro C D _ _ Fₐ Fₓ R B iₐ iₓ s hs γ hγ
  -- The base conjugation in Alex Saad's MathOverflow answer is the identity here.
  have restrict_transport (a : Fₐ ≅ Fₐ) :
      iₓ.symm ≪≫ R.mapIso (γ.symm ≪≫ a ≪≫ γ) ≪≫ iₓ =
        iₐ.symm ≪≫ R.mapIso a ≪≫ iₐ := by
    simp [hγ]
  have transport_comp (a : Fₐ ≅ Fₐ) (k : Fₓ ≅ Fₓ) :
      (γ ≪≫ k).symm ≪≫ a ≪≫ (γ ≪≫ k) =
        k.symm ≪≫ (γ.symm ≪≫ a ≪≫ γ) ≪≫ k := by
    simp
  constructor
  · intro g
    exact (restrict_transport (s g)).trans (hs g)
  · intro t
    constructor
    · rintro ⟨δ, hδ, ht⟩
      refine ⟨γ.symm ≪≫ δ, ?_, ?_⟩
      · simp [hγ, hδ]
      · intro g
        have hcomp : (γ ≪≫ γ.symm ≪≫ δ) = δ := by simp
        have hconj := transport_comp (s g) (γ.symm ≪≫ δ)
        rw [hcomp] at hconj
        exact (ht g).trans hconj
    · rintro ⟨k, hk, ht⟩
      change Fₓ ≅ Fₓ at k
      refine ⟨γ ≪≫ k, ?_, ?_⟩
      · simp [hγ, hk]
      · intro g
        exact (ht g).trans (transport_comp (s g) k).symm
