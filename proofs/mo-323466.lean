import OMAStatements.S_mo_323466

open OMA.S_mo_323466
open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323466.main) := by
  intro h
  let X := Spec (CommRingCat.of ℚ)
  have hs : Smooth (𝟙 X) := inferInstance
  have hi : IsIntegral X := inferInstance
  have hp : ProjectiveOver ℚ (𝟙 X) := Or.inl (inferInstance : IsIso (𝟙 X))
  obtain ⟨C, hC, _⟩ :=
    h ℚ X (𝟙 X) hs hi hp Set.univ isOpen_univ dense_univ 0
  obtain ⟨D, _, hD, hDC⟩ := hC.2.2.1
  obtain ⟨d, hd⟩ := hD.nonempty
  have hsub : Subsingleton X := by
    change Subsingleton (PrimeSpectrum ℚ)
    infer_instance
  apply hDC.2
  intro x _
  rw [hsub.elim x d]
  exact hd
