import OMAStatements.S_mo_75529

open scoped TensorProduct

open OMA.S_mo_75529

/-- Going down forces a minimal prime to contract to the generic point of the domain. -/
private theorem under_minimal_prime_eq_bot
    {R T : Type*} [CommRing R] [IsDomain R] [CommRing T] [Algebra R T] [Module.Flat R T]
    (p : PrimeSpectrum T) (hp : p.asIdeal ∈ minimalPrimes T) :
    p.asIdeal.under R = ⊥ := by
  obtain ⟨P, hP, hprime, hover⟩ :=
    p.asIdeal.exists_ideal_le_liesOver_of_le
      (p := (⊥ : Ideal R)) (q := p.asIdeal.under R) bot_le
  have heq : P = p.asIdeal := le_antisymm hP (hp.2 ⟨hprime, bot_le⟩ hP)
  exact heq ▸ (P.over_def (⊥ : Ideal R)).symm

-- adapted from `DivisorG3.actual_length` in proofs/Gerstenhaber.finrank_adjoin_triple_le.lean
private theorem length_local_factor
    (A U : Type*) [CommRing A] [IsLocalRing A] [Ring.KrullDimLE 0 A]
    [CommRing U] [IsLocalRing U] [Algebra A U] :
    Module.length A U = Module.length U U * residueDegree A U := by
  have : IsLocalHom (algebraMap A U) := by
    constructor
    intro a ha
    by_contra hn
    have hnil : IsNilpotent a := Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr hn
    exact (hnil.map (algebraMap A U)).not_isUnit ha
  unfold residueDegree
  rw [Module.length_eq_of_surjective (M := IsLocalRing.ResidueField U)
    (IsLocalRing.residue_surjective (R := A))]
  exact IsLocalRing.length_restrictScalars A U U

/-- The length of a finite product of local factors is the sum of their lengths. -/
private theorem length_sum_local_factors
    (A B : Type*) [CommRing A] [IsLocalRing A] [Ring.KrullDimLE 0 A]
    [CommRing B] [Algebra A B] [IsArtinianRing B] :
    Module.length A B =
      ∑ᶠ q : PrimeSpectrum B,
        let U := Localization.AtPrime q.asIdeal
        Module.length U U * residueDegree A U := by
  classical
  let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars A
  rw [e.toLinearEquiv.length_eq, finsum_eq_sum_of_fintype]
  change Module.length A (∀ q : PrimeSpectrum B, Localization.AtPrime q.asIdeal) = _
  rw [Module.length_pi_of_fintype]
  exact Finset.sum_congr rfl fun q _ => length_local_factor A (Localization.AtPrime q.asIdeal)

theorem OMA.solution : type_of% @OMA.S_mo_75529.main := by
  classical
  intro R S T _ _ _ _ _ _ _ _ _ _ p hp
  let A := Localization.AtPrime p.asIdeal
  let B := A ⊗[R] S
  let K := FractionRing R
  change (∃ e : K →ₐ[R] A,
        letI := e.toRingHom.toAlgebra
        Nonempty (A ⊗[T] (T ⊗[R] S) ≃ₐ[A] A ⊗[K] (K ⊗[R] S))) ∧
      (Module.finrank K (K ⊗[R] S) : ℕ∞) * Module.length A A =
        ∑ᶠ q : PrimeSpectrum B,
          let U := Localization.AtPrime q.asIdeal
          Module.length U U * residueDegree A U
  have hbot := under_minimal_prime_eq_bot (R := R) p hp
  have hunits (x : nonZeroDivisors R) : IsUnit (Algebra.ofId R A x) := by
    have hx : (x : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp x.property
    change IsUnit (algebraMap R A (x : R))
    rw [IsScalarTower.algebraMap_apply R T A, IsLocalization.AtPrime.isUnit_to_map_iff A p.asIdeal]
    change (x : R) ∉ p.asIdeal.under R
    simp [hbot, hx]
  let e : K →ₐ[R] A := IsLocalization.liftAlgHom hunits
  let : Algebra K A := e.toRingHom.toAlgebra
  have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  let eK : A ⊗[K] (K ⊗[R] S) ≃ₐ[A] B :=
    Algebra.TensorProduct.cancelBaseChange R K A A S
  refine ⟨⟨e, ⟨(Algebra.TensorProduct.cancelBaseChange R T A A S).trans eK.symm⟩⟩, ?_⟩
  have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.of_isLocalization p.asIdeal hp A
  have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  have : Module.Finite A B := Module.Finite.of_surjective eK.toLinearEquiv.toLinearMap eK.surjective
  have : IsArtinianRing B := IsArtinianRing.of_finite A B
  let b := (Module.finBasis K (K ⊗[R] S)).baseChange A
  rw [← length_sum_local_factors A B, ← eK.toLinearEquiv.length_eq, b.repr.length_eq,
    Module.length_finsupp, ENat.card_eq_coe_natCard, Nat.card_fin]
