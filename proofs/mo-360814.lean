import OMAStatements.S_mo_360814

open OMA.S_mo_360814

lemma embeddingAut_apply (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [IsGalois ℚ L] (x : L →ₐ[ℚ] AlgebraicClosure ℚ) (a : L) :
    (((x.restrictNormal' L) a : L) : AlgebraicClosure ℚ) = x a := by
  change algebraMap L (AlgebraicClosure ℚ) ((x.restrictNormal L) a) = x a
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using x.restrictNormal_commutes L a

theorem OMA.solution : type_of% @OMA.S_mo_360814.main := by
  intro p hp L hfin hgal η r χ hχ
  refine ⟨fun x => (↑(η ((x.restrictNormal' L)⁻¹)) : ℚ_[p]), ?_, ?_⟩
  · intro h
    let x := IsScalarTower.toAlgHom ℚ L (AlgebraicClosure ℚ)
    exact (η ((x.restrictNormal' L)⁻¹)).ne_zero (congrFun h x)
  · intro g x
    have hcomp : (g.symm.toAlgHom.comp x).restrictNormal' L =
        g.symm.restrictNormal L * x.restrictNormal' L := by
      apply AlgEquiv.ext
      intro a
      apply Subtype.ext
      rw [embeddingAut_apply L, AlgEquiv.mul_apply]
      calc
        (g.symm.toAlgHom.comp x) a = g.symm (x a) := rfl
        _ = g.symm ↑((x.restrictNormal' L) a) :=
          congrArg g.symm (embeddingAut_apply L x a).symm
        _ = _ :=
          (AlgEquiv.restrictNormal_commutes g.symm L ((x.restrictNormal' L) a)).symm
    have hinv : g.symm.restrictNormal L = (g.restrictNormal L)⁻¹ :=
      map_inv (AlgEquiv.restrictNormalHom L) g
    dsimp only
    rw [hcomp, hinv, mul_inv_rev, inv_inv, map_mul, hχ, Units.val_mul, Units.val_mul]
    ring
