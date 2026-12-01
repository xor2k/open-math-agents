import OMAStatements.S_mo_264316

open OMA.S_mo_264316

theorem OMA.solution : type_of% @OMA.S_mo_264316.main := by
  classical
  intro F _ _ _
  dsimp only
  intro D hD hconfig
  let K := AlgebraicClosure F
  have hpoint : ∃ w : Fin 5 × Fin 6 → F, MvPolynomial.eval w D ≠ 0 := by
    by_contra! h
    apply hD
    exact MvPolynomial.funext fun w => by simpa using h w
  obtain ⟨w, hw⟩ := hpoint
  let v : Fin 5 → C F := fun j i => w (j, i)
  have hv : MvPolynomial.eval₂ (algebraMap F K)
      (fun z => algebraMap F K (v z.1 z.2)) D ≠ 0 := by
    change MvPolynomial.eval₂ (algebraMap F K) (algebraMap F K ∘ w) D ≠ 0
    rw [← MvPolynomial.eval₂_comp (algebraMap F K) w D]
    simpa only [map_zero] using (algebraMap F K).injective.ne hw
  obtain ⟨s, p, h⟩ := hconfig (fun j i => algebraMap F K (v j i)) hv
  let sCoord : Fin 3264 × Fin 6 → K := fun z => s z.1 z.2
  let pCoord : Fin 3264 × Fin 5 × Fin 3 → K := fun z => p z.1 z.2.1 z.2.2
  let S : Set K := Set.range sCoord ∪ Set.range pCoord
  let hS : Finite S := ((Set.finite_range sCoord).union (Set.finite_range pCoord)).to_subtype
  let L : IntermediateField F K := IntermediateField.adjoin F S
  have hL : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let sL : Fin 3264 → C L := fun i j =>
    ⟨s i j, IntermediateField.subset_adjoin F S (Or.inl ⟨(i, j), rfl⟩)⟩
  let pL : Fin 3264 → Fin 5 → P L := fun i j t =>
    ⟨p i j t, IntermediateField.subset_adjoin F S (Or.inr ⟨(i, j, t), rfl⟩)⟩
  exact ⟨v, L, hL, sL, pL, h⟩
