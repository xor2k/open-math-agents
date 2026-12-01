import OMAStatements.S_mo_474198

private theorem linearMap_equivalent_of_finrank_range_eq
    {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f g : V →ₗ[F] W) (h : Module.finrank F f.range = Module.finrank F g.range) :
    ∃ (L : W ≃ₗ[F] W) (R : V ≃ₗ[F] V), ∀ x, g x = L (f (R x)) := by
  obtain ⟨imageEquiv⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h
  have kernelDim : Module.finrank F g.ker = Module.finrank F f.ker := by
    apply Nat.add_left_cancel (n := Module.finrank F g.range)
    rw [g.finrank_range_add_finrank_ker, ← h, f.finrank_range_add_finrank_ker]
  obtain ⟨kernelEquiv⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq kernelDim
  obtain ⟨L, hL⟩ := Submodule.exists_linearEquiv_restrict_eq imageEquiv
  -- A complement to the kernel gives coordinates consisting of the image and the kernel component.
  let split (a : V →ₗ[F] W) (C : Submodule F V) (hc : IsCompl a.ker C) :
      V ≃ₗ[F] a.range × a.ker :=
    a.rangeRestrict.equivProdOfSurjectiveOfIsCompl (a.ker.projectionOnto C hc)
      a.range_rangeRestrict (Submodule.range_projectionOnto hc) (by
        rwa [LinearMap.ker_rangeRestrict, Submodule.ker_projectionOnto])
  obtain ⟨Cf, hf⟩ := f.ker.exists_isCompl
  obtain ⟨Cg, hg⟩ := g.ker.exists_isCompl
  let changeCoords := imageEquiv.symm.prodCongr kernelEquiv
  let R := (split g Cg hg).trans (changeCoords.trans (split f Cf hf).symm)
  refine ⟨L, R, fun x => ?_⟩
  have hsplit : split f Cf hf (R x) = changeCoords (split g Cg hg x) :=
    (split f Cf hf).apply_symm_apply _
  have himage : f.rangeRestrict (R x) = imageEquiv.symm (g.rangeRestrict x) :=
    congrArg Prod.fst hsplit
  have he : imageEquiv (f.rangeRestrict (R x)) = g.rangeRestrict x := by
    rw [himage, imageEquiv.apply_symm_apply]
  calc
    g x = (imageEquiv (f.rangeRestrict (R x)) : W) :=
      (congrArg Subtype.val he).symm
    _ = L (f (R x)) := hL _

theorem OMA.solution : type_of% @OMA.S_mo_474198.main := by
  intro F _ m n A B
  constructor
  · rintro ⟨P, Q, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp (P⁻¹).isUnit)]
  · intro h
    obtain ⟨L, R, he⟩ := linearMap_equivalent_of_finrank_range_eq
      (Matrix.toLin' A) (Matrix.toLin' B) h
    let P : Matrix.GeneralLinearGroup (Fin m) F :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv L)
    let Q : Matrix.GeneralLinearGroup (Fin n) F :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv R)
    refine ⟨P⁻¹, Q, ?_⟩
    rw [inv_inv]
    apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul]
    apply LinearMap.ext
    intro x
    change Matrix.toLin' B x =
      Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap)
        (Matrix.toLin' A (Matrix.toLin' (LinearMap.toMatrix' R.toLinearMap) x))
    simp only [Matrix.toLin'_toMatrix']
    exact he x
