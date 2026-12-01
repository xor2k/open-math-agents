import OMAStatements.S_mo_446713

open OMA.S_mo_446713
open scoped TensorProduct

private theorem matrixUnit_ext {R : Type*} [CommRing R] {n : ℕ}
    {P : Type*} [AddCommGroup P] [Module R P]
    {f g : Module.End R (Fin n → R) →ₗ[R] P}
    (h : ∀ i j, f (elem R n i j) = g (elem R n i j)) : f = g := by
  apply ((Matrix.stdBasis R (Fin n) (Fin n)).map LinearMap.toMatrix'.symm).ext
  rintro ⟨i, j⟩
  have he : LinearMap.toMatrix'.symm (Matrix.single i j (1 : R)) = elem R n i j := by
    apply LinearMap.toMatrix'.injective
    simp only [LinearEquiv.apply_symm_apply]
    ext k l
    simp [LinearMap.toMatrix'_apply, elem, Matrix.single_apply, Pi.single_apply, eq_comm, ite_and]
  simpa only [Module.Basis.map_apply, Matrix.stdBasis_eq_single, he] using h i j

private theorem theta_tensor {R : Type*} [CommRing R] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (φ : (Fin n → M) ≃ₗ[R] (Fin n → R))
    (θ : Module.End R (Fin n → R) ≃ₐ[R] Module.End R (Fin n → R))
    (hθ : IsTheta R n M φ θ) :
    θ.toLinearMap =
      ((TensorProduct.piScalarRight R R M (Fin n)).trans φ).conj.toLinearMap.comp
        (LinearMap.lTensorHom M) := by
  let e := TensorProduct.piScalarRight R R M (Fin n)
  apply matrixUnit_ext
  intro i j
  have h : e.conj ((elem R n i j).lTensor M) = elemOn R n M i j := by
    apply (LinearMap.cancel_right (g := e.toLinearMap) e.surjective).mp
    apply TensorProduct.ext'
    intro m x
    change e.conj ((elem R n i j).lTensor M) (e (m ⊗ₜ[R] x)) =
      elemOn R n M i j (e (m ⊗ₜ[R] x))
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul]
    simp only [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    funext k
    by_cases h : k = i <;> simp [elem, elemOn, h]
  change θ (elem R n i j) = (e.trans φ).conj ((elem R n i j).lTensor M)
  rw [← LinearEquiv.conj_trans]
  change θ (elem R n i j) = φ.conj (e.conj ((elem R n i j).lTensor M))
  rw [h]
  exact hθ i j

theorem OMA.solution : type_of% @OMA.S_mo_446713.main := by
  intro R _ n _ M _ _ N _ _ φ ψ χ θM θN θMN hM hN hMN
  let L := (TensorProduct.piScalarRight R R M (Fin n)).trans φ
  -- The finite product equivalence acts coordinatewise on pure tensors
  -- as in Erdos174.erdos_174.
  let S := TensorProduct.piRight R R M (fun _ : Fin n => N)
  let g := S.symm.trans ((ψ.lTensor M).trans L)
  let u := g.symm.trans χ
  have hTensor (a : Module.End R (Fin n → R)) (z : M ⊗[R] (Fin n → R)) :
      θM a (L z) = L (a.lTensor M z) := by
    have h := LinearMap.congr_fun (theta_tensor φ θM hM) a
    change θM a = L.conj (a.lTensor M) at h
    rw [h, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  have hProduct (i j : Fin n) :
      (θM (θN (elem R n i j))).comp g.toLinearMap =
        g.toLinearMap.comp (elemOn R n (M ⊗[R] N) i j) := by
    apply (LinearMap.cancel_right (g := S.toLinearMap) S.surjective).mp
    apply TensorProduct.ext'
    intro m x
    change θM (θN (elem R n i j)) (g (S (m ⊗ₜ[R] x))) =
      g (elemOn R n (M ⊗[R] N) i j (S (m ⊗ₜ[R] x)))
    have hS : elemOn R n (M ⊗[R] N) i j (S (m ⊗ₜ[R] x)) =
        S (m ⊗ₜ[R] elemOn R n N i j x) := by
      funext k
      simp [S, elemOn, TensorProduct.tmul_single]
    rw [hS]
    simp only [g, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.lTensor_tmul, hTensor, LinearMap.lTensor_tmul]
    rw [hN i j]
    simp
  have hConj : θMN.toLinearMap =
      u.conj.toLinearMap.comp (θM.toLinearMap.comp θN.toLinearMap) := by
    apply matrixUnit_ext
    intro i j
    change θMN (elem R n i j) = u.conj (θM (θN (elem R n i j)))
    apply LinearMap.ext
    intro x
    rw [hMN i j]
    have h := LinearMap.congr_fun (hProduct i j) (χ.symm x)
    change θM (θN (elem R n i j)) (g (χ.symm x)) =
      g (elemOn R n (M ⊗[R] N) i j (χ.symm x)) at h
    simp [u, h]
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv u, fun a => ?_⟩
  exact LinearMap.congr_fun hConj a
