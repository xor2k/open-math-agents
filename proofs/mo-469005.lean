import OMAStatements.S_mo_469005

open scoped TensorProduct

/-- Integrality over a fixed base ring is coordinatewise in a finite product. -/
private theorem isIntegral_pi_iff {R ι : Type*} [CommRing R] [Finite ι]
    {E : ι → Type*} [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)]
    {x : ∀ i, E i} : IsIntegral R x ↔ ∀ i, IsIntegral R (x i) := by
  constructor
  · intro hx i
    exact hx.map (Pi.evalAlgHom R E i)
  · intro hx
    classical
    let := Fintype.ofFinite ι
    choose f hmonic hroot using hx
    refine ⟨∏ i, f i, Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hmonic i), ?_⟩
    rw [← Polynomial.aeval_def]
    funext i
    change Pi.evalAlgHom R E i (Polynomial.aeval x (∏ j, f j)) = 0
    rw [← Polynomial.aeval_algHom_apply, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hroot i)

open OMA.S_mo_469005 in
theorem OMA.solution : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e
  let R := ℤ_[p]
  let T := integralClosure R K ⊗[R] integralClosure R L
  let S := K ⊗[ℚ_[p]] L
  let : Algebra T S := (integerTensorMap p K L).toRingHom.toAlgebra
  change ∀ z : S, IsIntegral T z ↔ ∀ i, IsIntegral R (e z i)
  intro z
  have : IsScalarTower R T S :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((integerTensorMap p K L).commutes r).symm
  have : Algebra.IsIntegral R T := Algebra.IsIntegral.trans (integralClosure R K)
  calc
    IsIntegral T z ↔ IsIntegral R z := ⟨isIntegral_trans z, IsIntegral.tower_top⟩
    _ ↔ IsIntegral R (e z) := (isIntegral_algEquiv (e.restrictScalars R)).symm
    _ ↔ ∀ i, IsIntegral R (e z i) := isIntegral_pi_iff
