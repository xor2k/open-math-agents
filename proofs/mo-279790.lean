import OMAStatements.S_mo_279790

open scoped IntermediateField.algebraAdjoinAdjoin

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have basis_iff (t : K) (ht : Transcendental k t) :
      Algebra.trdeg k K = 1 ↔
        Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    let x : Unit → K := fun _ => t
    let A := Algebra.adjoin k (Set.range x)
    let F := IntermediateField.adjoin k (Set.range x)
    change Algebra.trdeg k K = 1 ↔ Algebra.IsAlgebraic F K
    have hind : AlgebraicIndependent k x :=
      (algebraicIndependent_singleton_iff ()).mpr ht
    constructor
    · intro h
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])
      have : Algebra.IsAlgebraic A K := hb.isAlgebraic
      exact Algebra.IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective A F)
    · intro h
      have halg : Algebra.IsAlgebraic A K := Algebra.IsAlgebraic.trans A F K
      have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
      simpa using hb.cardinalMk_eq_trdeg.symm
  refine ⟨⟨?_, ?_⟩, fun h t ht => (basis_iff t ht).mp h⟩
  · intro h
    have hne : Algebra.trdeg k K ≠ 0 := by simp [h]
    have : Algebra.Transcendental k K := trdeg_ne_zero_iff.mp hne
    obtain ⟨t, ht⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
    exact ⟨t, ht, (basis_iff t ht).mp h⟩
  · rintro ⟨t, ht, h⟩
    exact (basis_iff t ht).mpr h
