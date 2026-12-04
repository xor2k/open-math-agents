import OMAStatements.S_mo_140365

open OMA.S_mo_140365

theorem OMA.solution : type_of% @OMA.S_mo_140365.main := by
  constructor
  · intro K A _ _ alg d e
    constructor
    · intro laws
      unfold ComonoidLaws at laws
      rcases laws with ⟨hAssoc, hLeft, hRight⟩
      let c : Coalgebra K A :=
        { comul := d.toLinearMap
          counit := e.toLinearMap
          coassoc := hAssoc
          rTensor_counit_comp_comul := hLeft
          lTensor_counit_comp_comul := hRight }
      let b : Bialgebra K A :=
        @Bialgebra.mk' K A _ _ alg c
          (map_one e) (fun {x y} => map_mul e x y)
          (map_one d) (fun {x y} => map_mul d x y)
      exact ⟨b, rfl, HEq.rfl, HEq.rfl⟩
    · rintro ⟨b, hAlg, hd, he⟩
      subst alg
      have hd' : b.toCoalgebra.toCoalgebraStruct.comul = d.toLinearMap := eq_of_heq hd
      have he' : b.toCoalgebra.toCoalgebraStruct.counit = e.toLinearMap := eq_of_heq he
      simpa only [ComonoidLaws, hd', he'] using
        And.intro b.toCoalgebra.coassoc
          (And.intro b.toCoalgebra.rTensor_counit_comp_comul
            b.toCoalgebra.lTensor_counit_comp_comul)
  · intro K A _ _ b
    constructor
    · rintro ⟨h, hh⟩
      subst b
      letI : HopfAlgebra K A := h
      let s : A →ₐ[K] Aᵐᵒᵖ := HopfAlgebra.antipodeAlgHomOp K A
      have hs :
          (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ
            s.toLinearMap = HopfAlgebra.antipode K := by
        apply LinearMap.ext
        intro a
        change MulOpposite.unop (s a) = HopfAlgebra.antipode K a
        exact congrArg MulOpposite.unop (HopfAlgebra.antipodeAlgHomOp_apply K A a)
      refine ⟨s, ?_⟩
      rw [hs]
      intro a
      exact ⟨HopfAlgebra.mul_antipode_rTensor_comul_apply (R := K) a,
        HopfAlgebra.mul_antipode_lTensor_comul_apply (R := K) a⟩
    · rintro ⟨s, hs⟩
      unfold InverseLaws at hs
      let f : A →ₗ[K] A :=
        (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ s.toLinearMap
      let h : HopfAlgebra K A :=
        { toHopfAlgebraStruct :=
            { toBialgebra := b
              antipode := f }
          mul_antipode_rTensor_comul := by
            apply LinearMap.ext
            intro a
            exact (hs a).1
          mul_antipode_lTensor_comul := by
            apply LinearMap.ext
            intro a
            exact (hs a).2 }
      exact ⟨h, rfl⟩
