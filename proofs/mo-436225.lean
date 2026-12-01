import OMAStatements.S_mo_436225

open MvPolynomial OMA.S_mo_436225
open scoped BigOperators

namespace OMA

variable {k : Type*} [Field k] {n : ℕ}

/-- The values on the variables give polynomial-linear coordinates for derivations.
adapted from `fromValues` in proofs/mo-368939.lean. -/
private noncomputable def derivationCoordinates :
    Derivations k n ≃ₗ[MvPolynomial (Fin n) k] (Fin n → MvPolynomial (Fin n) k) where
  toFun D i := D (X i)
  invFun := mkDerivation k
  left_inv _ := derivation_ext (mkDerivation_X k _)
  right_inv f := funext (mkDerivation_X k f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem euler_apply (w : Fin n → ℕ) (p : MvPolynomial (Fin n) k) :
    euler w p = ∑ i, (w i • X i) * pderiv i p := by
  unfold euler
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

private theorem euler_constantCoeff (w : Fin n → ℕ) (p : MvPolynomial (Fin n) k) :
    constantCoeff (euler w p) = 0 := by
  simp [euler_apply, map_sum]

private theorem euler_monomial (w : Fin n → ℕ) (m : Fin n →₀ ℕ) (r : k) :
    euler w (monomial m r) = (∑ i, w i * m i) • monomial m r := by
  rw [euler_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, X_mul_pderiv_monomial, smul_smul]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_436225.main := by
  intro k _ _ n w _ _
  let b := Module.Basis.ofEquivFun (derivationCoordinates (k := k) (n := n))
  have hb (i : Fin n) : b i = pderiv i := by
    rw [Module.Basis.coe_ofEquivFun, pderiv_def]
    rfl
  refine ⟨b, hb, ?_, euler_monomial w⟩
  rintro ⟨i, hi⟩
  rw [hb] at hi
  have h := congrArg (fun D : Derivations k n => constantCoeff (D (X i))) hi
  simp only [pderiv_X_self, map_one, euler_constantCoeff] at h
  exact one_ne_zero h
