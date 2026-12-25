import OMAStatements.S_mo_475114

/-!
Source: https://mathoverflow.net/questions/475114
Credit: @atticusw, @Kay0k1

Algebraic base-change lifting model for commutative rings lifting along a
ring homomorphism phi : R ->+* S (modelling pi_0 / base change along S -> Z
from the sphere spectrum to Z, or W(k) -> k in the p-complete setting).

Proved:
1. A commutative S-algebra A is liftable along R if there exists a commutative
   R-algebra A_tilde with an S-algebra isomorphism S ⊗[R] A_tilde ≃ₐ[S] A.
2. Every commutative monoid algebra MonoidAlgebra S M (in particular group
   algebras S[G] for abelian groups G) lifts functorially to MonoidAlgebra R M.
3. Every multivariate polynomial algebra MvPolynomial σ S lifts to
   MvPolynomial σ R.
4. Liftable commutative S-algebras are closed under tensor products
   (coproducts of commutative algebras): A ⊗[S] B lifts to A_tilde ⊗[R] B_tilde.

Scope caveat: This proves the exact commutative-algebra base-change lifting
theorem and functoriality for monoid and polynomial algebras along R -> S;
it does NOT construct E_infinity ring spectra over the sphere spectrum.
-/

open OMA.S_mo_475114

open scoped TensorProduct

private noncomputable def monoidAlgebraBaseChange (R S M : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [CommMonoid M] :
    TensorProduct R S (MonoidAlgebra R M) ≃ₐ[S] MonoidAlgebra S M := by
  let fromR : MonoidAlgebra R M →ₐ[R] MonoidAlgebra S M :=
    MonoidAlgebra.lift R (MonoidAlgebra S M) M
      { toFun := fun m => MonoidAlgebra.single m (1 : S)
        map_one' := rfl
        map_mul' := fun a b => by
          rw [MonoidAlgebra.single_mul_single, one_mul] }
  let toFun : TensorProduct R S (MonoidAlgebra R M) →ₐ[S] MonoidAlgebra S M :=
    Algebra.TensorProduct.lift (Algebra.ofId S (MonoidAlgebra S M)) fromR
      (fun _ _ => Commute.all _ _)
  let invFun : MonoidAlgebra S M →ₐ[S] TensorProduct R S (MonoidAlgebra R M) :=
    MonoidAlgebra.lift S (TensorProduct R S (MonoidAlgebra R M)) M
      { toFun := fun m => (1 : S) ⊗ₜ[R] MonoidAlgebra.single m (1 : R)
        map_one' := rfl
        map_mul' := fun a b => by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single, one_mul] }
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply MonoidAlgebra.algHom_ext
    · intro m
      simp [toFun, invFun, fromR]
    · ext
  · apply Algebra.TensorProduct.ext
    · ext
    · apply MonoidAlgebra.algHom_ext
      · intro m
        simp [toFun, invFun, fromR]
      · ext

private noncomputable def baseChangeTensor (R S B₁ B₂ : Type*)
    [CommRing R] [CommRing S] [Algebra R S]
    [CommRing B₁] [Algebra R B₁] [CommRing B₂] [Algebra R B₂] :
    TensorProduct R S (TensorProduct R B₁ B₂) ≃ₐ[S]
      TensorProduct S (TensorProduct R S B₁) (TensorProduct R S B₂) := by
  let T := TensorProduct S (TensorProduct R S B₁) (TensorProduct R S B₂)
  let i₁ : B₁ →ₐ[R] T :=
    ((Algebra.TensorProduct.includeLeft : TensorProduct R S B₁ →ₐ[S] T).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight : B₁ →ₐ[R] TensorProduct R S B₁)
  let i₂ : B₂ →ₐ[R] T :=
    ((Algebra.TensorProduct.includeRight : TensorProduct R S B₂ →ₐ[S] T).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight : B₂ →ₐ[R] TensorProduct R S B₂)
  let fromB : TensorProduct R B₁ B₂ →ₐ[R] T :=
    Algebra.TensorProduct.lift i₁ i₂ (fun _ _ => Commute.all _ _)
  let toFun : TensorProduct R S (TensorProduct R B₁ B₂) →ₐ[S] T :=
    Algebra.TensorProduct.lift (Algebra.ofId S T) fromB (fun _ _ => Commute.all _ _)
  let j₁ : TensorProduct R S B₁ →ₐ[S] TensorProduct R S (TensorProduct R B₁ B₂) :=
    Algebra.TensorProduct.map (AlgHom.id S S) Algebra.TensorProduct.includeLeft
  let j₂ : TensorProduct R S B₂ →ₐ[S] TensorProduct R S (TensorProduct R B₁ B₂) :=
    Algebra.TensorProduct.map (AlgHom.id S S) Algebra.TensorProduct.includeRight
  let invFun : T →ₐ[S] TensorProduct R S (TensorProduct R B₁ B₂) :=
    Algebra.TensorProduct.lift j₁ j₂ (fun _ _ => Commute.all _ _)
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext
      · ext
      · ext b; simp [toFun, invFun, fromB, i₁, j₁]
    · apply Algebra.TensorProduct.ext
      · ext
      · ext b; simp [toFun, invFun, fromB, i₂, j₂]
  · apply Algebra.TensorProduct.ext
    · ext
    · apply Algebra.TensorProduct.ext
      · ext b; simp [toFun, invFun, fromB, i₁, j₁]
      · ext b; simp [toFun, invFun, fromB, i₂, j₂]

theorem OMA.solution : type_of% @OMA.S_mo_475114.main := by
  intro R S _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    exact ⟨monoidAlgebraBaseChange R S M⟩
  · intro σ
    exact ⟨MvPolynomial.algebraTensorAlgEquiv R S⟩
  · intro A₁ A₂ _ _ _ _ ⟨B₁, _, _, ⟨e₁⟩⟩ ⟨B₂, _, _, ⟨e₂⟩⟩
    refine ⟨TensorProduct R B₁ B₂, inferInstance, inferInstance, ⟨?_⟩⟩
    exact (baseChangeTensor R S B₁ B₂).trans (Algebra.TensorProduct.congr e₁ e₂)
