import OMAStatements.S_mo_36450

namespace OMA.S_mo_36450_aux

open CategoryTheory CategoryTheory.MonoidalCategory Representation

private lemma indVMk_comp_mul {k G H A : Type} [CommRing k] [Group G] [Group H]
    [AddCommGroup A] [Module k A] (φ : G →* H)
    (ρ : Representation k G A) (g : G) (h : H) (a : A) :
    IndV.mk φ ρ (φ g * h) (ρ g a) = IndV.mk φ ρ h a := by
  have h1 : (Representation.tprod ((leftRegular k H).comp φ) ρ) g
      (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a) =
      MonoidAlgebra.single (φ g * h) (1 : k) ⊗ₜ[k] ρ g a := by
    simp [tprod_apply, leftRegular, ofMulAction_single]
  calc IndV.mk φ ρ (φ g * h) (ρ g a)
      = Coinvariants.mk _ (MonoidAlgebra.single (φ g * h) (1 : k) ⊗ₜ[k] ρ g a) := rfl
    _ = Coinvariants.mk _ ((Representation.tprod ((leftRegular k H).comp φ) ρ) g
          (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a)) := by rw [h1]
    _ = Coinvariants.mk _ (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a) :=
          Coinvariants.mk_self_apply _ g _
    _ = IndV.mk φ ρ h a := rfl

private noncomputable def fwdAuxFun {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) (h : H) :
    W →ₗ[k] (U →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ) where
  toFun w :=
    { toFun := fun u => IndV.mk φ (Rep.res φ U ⊗ W).ρ h (U.ρ h u ⊗ₜ[k] w)
      map_add' := fun x y => by rw [map_add, TensorProduct.add_tmul, map_add]
      map_smul' := fun r x => by rw [map_smul, ← TensorProduct.smul_tmul', map_smul]; rfl }
  map_add' w₁ w₂ := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [TensorProduct.tmul_add, map_add]
  map_smul' r w := by
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
    rw [TensorProduct.tmul_smul, map_smul]
    rfl

private noncomputable def fwdAux {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) :
    IndV φ W.ρ →ₗ[k] (U →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ) :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k H (fwdAuxFun φ U W)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
    refine TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
    ext w u
    simp [fwdAuxFun]
    have hact : (U.ρ (φ g)) ((U.ρ h) u) ⊗ₜ[k] (W.ρ g) w =
        (Rep.res φ U ⊗ W).ρ g (U.ρ h u ⊗ₜ[k] w) := by
      simp [Rep.tensor_ρ, tprod_apply]
    rw [hact]
    exact indVMk_comp_mul φ (Rep.res φ U ⊗ W).ρ g h (U.ρ h u ⊗ₜ[k] w)

private noncomputable def fwdLin {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) :
    TensorProduct k U (IndV φ W.ρ) →ₗ[k] IndV φ (Rep.res φ U ⊗ W).ρ :=
  TensorProduct.lift (LinearMap.flip (fwdAux φ U W))

private lemma fwdLin_tmul {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) (u : U) (h : H) (w : W) :
    fwdLin φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h w) =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h ((U.ρ h u) ⊗ₜ[k] w) := by
  simp [fwdLin, fwdAux, IndV.mk, fwdAuxFun]

private noncomputable def bwdAuxFun {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) (h : H) :
    TensorProduct k U W →ₗ[k] TensorProduct k U (IndV φ W.ρ) :=
  TensorProduct.map (U.ρ h⁻¹) (IndV.mk φ W.ρ h)

private noncomputable def bwdLin {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) :
    IndV φ (Rep.res φ U ⊗ W).ρ →ₗ[k] TensorProduct k U (IndV φ W.ρ) :=
  Coinvariants.lift _ (TensorProduct.lift <|
    (Finsupp.lift _ k H (bwdAuxFun φ U W)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g => by
    refine TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring ?_
    refine TensorProduct.ext' fun u w => ?_
    simp [bwdAuxFun]
    congr 1
    exact indVMk_comp_mul φ W.ρ g h w

private lemma bwdLin_mk {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) (h : H) (u : U) (w : W) :
    bwdLin φ U W (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (u ⊗ₜ[k] w)) =
      (U.ρ h⁻¹ u) ⊗ₜ[k] IndV.mk φ W.ρ h w := by
  simp [bwdLin, IndV.mk, bwdAuxFun]

private noncomputable def projIso {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U : Rep k H) (W : Rep k G) :
    (U ⊗ Rep.ind φ W) ≅ Rep.ind φ (Rep.res φ U ⊗ W) where
  hom := Rep.ofHom ⟨fwdLin φ U W, fun h₁ => by
    refine TensorProduct.ext' fun u x => ?_
    have hfun : fwdLin φ U W ∘ₗ (U ⊗ Rep.ind φ W).ρ h₁ ∘ₗ
          TensorProduct.mk k U (IndV φ W.ρ) u =
        (Rep.ind φ (Rep.res φ U ⊗ W)).ρ h₁ ∘ₗ fwdLin φ U W ∘ₗ
          TensorProduct.mk k U (IndV φ W.ρ) u := by
      refine IndV.hom_ext _ _ fun h₂ => LinearMap.ext fun w => ?_
      change fwdLin φ U W ((U.ρ h₁ u) ⊗ₜ[k] (ind φ W.ρ h₁ (IndV.mk φ W.ρ h₂ w))) =
        ind φ (Rep.res φ U ⊗ W).ρ h₁ (fwdLin φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h₂ w))
      rw [ind_mk, fwdLin_tmul, fwdLin_tmul, ind_mk]
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
    exact LinearMap.ext_iff.mp hfun x⟩
  inv := Rep.ofHom ⟨bwdLin φ U W, fun h₁ => by
    refine IndV.hom_ext _ _ fun h₂ => TensorProduct.ext' fun u w => ?_
    change bwdLin φ U W (ind φ (Rep.res φ U ⊗ W).ρ h₁
        (IndV.mk φ (Rep.res φ U ⊗ W).ρ h₂ (u ⊗ₜ[k] w))) =
      (U ⊗ Rep.ind φ W).ρ h₁ (bwdLin φ U W (IndV.mk φ (Rep.res φ U ⊗ W).ρ h₂ (u ⊗ₜ[k] w)))
    rw [ind_mk, bwdLin_mk, bwdLin_mk]
    change (U.ρ (h₂ * h₁⁻¹)⁻¹ u) ⊗ₜ[k] IndV.mk φ W.ρ (h₂ * h₁⁻¹) w =
      (U.ρ h₁ (U.ρ h₂⁻¹ u)) ⊗ₜ[k] ind φ W.ρ h₁ (IndV.mk φ W.ρ h₂ w)
    rw [ind_mk, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]⟩
  hom_inv_id := by
    refine Rep.hom_ext <| IntertwiningMap.ext <| TensorProduct.ext' fun u x => ?_
    have hfun : (bwdLin φ U W ∘ₗ fwdLin φ U W) ∘ₗ TensorProduct.mk k U (IndV φ W.ρ) u =
        LinearMap.id ∘ₗ TensorProduct.mk k U (IndV φ W.ρ) u := by
      refine IndV.hom_ext _ _ fun h => LinearMap.ext fun w => ?_
      change bwdLin φ U W (fwdLin φ U W (u ⊗ₜ[k] IndV.mk φ W.ρ h w)) = u ⊗ₜ[k] IndV.mk φ W.ρ h w
      rw [fwdLin_tmul, bwdLin_mk, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply]
    exact LinearMap.ext_iff.mp hfun x
  inv_hom_id := by
    refine Rep.hom_ext <| IntertwiningMap.ext <| IndV.hom_ext _ _ fun h =>
      TensorProduct.ext' fun u w => ?_
    change fwdLin φ U W (bwdLin φ U W (IndV.mk φ (Rep.res φ U ⊗ W).ρ h (u ⊗ₜ[k] w))) =
      IndV.mk φ (Rep.res φ U ⊗ W).ρ h (u ⊗ₜ[k] w)
    rw [bwdLin_mk, fwdLin_tmul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]

private noncomputable def resTensorIso {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (U W : Rep k H) :
    Rep.res φ U ⊗ Rep.res φ W ≅ Rep.res φ (U ⊗ W) where
  hom := Rep.ofHom ⟨LinearMap.id, fun g => by
    refine TensorProduct.ext' fun u w => ?_
    simp [Rep.tensor_ρ, tprod_apply]⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun g => by
    refine TensorProduct.ext' fun u w => ?_
    simp [Rep.tensor_ρ, tprod_apply]⟩
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

private lemma indResAdjunction_counit_mk {k G H : Type} [CommRing k] [Group G] [Group H]
    (φ : G →* H) (M : Rep k H) (h : H) (m : M) :
    ((Rep.indResAdjunction k φ).counit.app M).hom
      (IndV.mk φ (Rep.res φ M).ρ h m) = M.ρ h⁻¹ m := by
  simp [Rep.indResAdjunction, Adjunction.mkOfHomEquiv, Rep.indResHomEquiv, IndV.mk]

end OMA.S_mo_36450_aux

theorem OMA.solution : type_of% @OMA.S_mo_36450.main := by
  open CategoryTheory CategoryTheory.MonoidalCategory Representation OMA.S_mo_36450_aux in
  refine ⟨?_, ?_, ?_⟩
  · intro k G H _ _ _ φ U W
    exact ⟨projIso φ U W, fun u h w => fwdLin_tmul φ U W u h w⟩
  · intro k H _ _ S _ _ U W
    let tr (M : Rep k H) : Rep.ind S.subtype (Rep.res S.subtype M) ⟶ M :=
      (Rep.indCoindIso (Rep.res S.subtype M)).hom ≫
        (Rep.coindResAdjunction k S).counit.app M
    have htr_eq : ∀ M : Rep k H, tr M = (Rep.indResAdjunction k S.subtype).counit.app M := by
      intro M
      dsimp only [tr]
      simp
    let e : (U ⊗ Rep.ind S.subtype (Rep.res S.subtype W)) ≅
        Rep.ind S.subtype (Rep.res S.subtype (U ⊗ W)) :=
      projIso S.subtype U (Rep.res S.subtype W) ≪≫
        (Rep.indFunctor k S.subtype).mapIso (resTensorIso S.subtype U W)
    have htri : U ◁ tr W = e.hom ≫ tr (U ⊗ W) := by
      rw [htr_eq W, htr_eq (U ⊗ W)]
      refine Rep.hom_ext <| IntertwiningMap.ext <| TensorProduct.ext' fun u x => ?_
      have hfun : ((U ◁ (Rep.indResAdjunction k S.subtype).counit.app W).hom.toLinearMap) ∘ₗ
            TensorProduct.mk k U (IndV S.subtype (Rep.res S.subtype W).ρ) u =
          ((e.hom ≫ (Rep.indResAdjunction k S.subtype).counit.app (U ⊗ W)).hom.toLinearMap) ∘ₗ
            TensorProduct.mk k U (IndV S.subtype (Rep.res S.subtype W).ρ) u := by
        refine IndV.hom_ext _ _ fun h => LinearMap.ext fun w => ?_
        have hlhs : (U ◁ (Rep.indResAdjunction k S.subtype).counit.app W).hom
            (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w) =
            u ⊗ₜ[k] W.ρ h⁻¹ w := by
          change u ⊗ₜ[k] ((Rep.indResAdjunction k S.subtype).counit.app W).hom
            (IndV.mk S.subtype (Rep.res S.subtype W).ρ h w) = u ⊗ₜ[k] W.ρ h⁻¹ w
          rw [indResAdjunction_counit_mk]
        have hmap : ((Rep.indFunctor k S.subtype).map (resTensorIso S.subtype U W).hom).hom
            (IndV.mk S.subtype (Rep.res S.subtype U ⊗ Rep.res S.subtype W).ρ h
              ((U.ρ h u) ⊗ₜ[k] w)) =
            IndV.mk S.subtype (Rep.res S.subtype (U ⊗ W)).ρ h ((U.ρ h u) ⊗ₜ[k] w) := by
          simp [Rep.indFunctor, Rep.indMap, resTensorIso, IndV.mk]
        have hrhs : (e.hom ≫ (Rep.indResAdjunction k S.subtype).counit.app (U ⊗ W)).hom
            (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w) =
            u ⊗ₜ[k] W.ρ h⁻¹ w := by
          change ((Rep.indResAdjunction k S.subtype).counit.app (U ⊗ W)).hom
            (((Rep.indFunctor k S.subtype).map (resTensorIso S.subtype U W).hom).hom
              (fwdLin S.subtype U (Rep.res S.subtype W)
                (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w))) =
            u ⊗ₜ[k] W.ρ h⁻¹ w
          rw [fwdLin_tmul, hmap, indResAdjunction_counit_mk]
          simp [Rep.tensor_ρ, tprod_apply]
        change (U ◁ (Rep.indResAdjunction k S.subtype).counit.app W).hom
            (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w) =
          (e.hom ≫ (Rep.indResAdjunction k S.subtype).counit.app (U ⊗ W)).hom
            (u ⊗ₜ[k] IndV.mk S.subtype (Rep.res S.subtype W).ρ h w)
        rw [hlhs, hrhs]
      exact LinearMap.ext_iff.mp hfun x
    refine ⟨e, htri, fun n => ?_⟩
    rw [htri, Functor.map_comp]
  · intro k H _ _ S _ s hs U W u hu v hv
    rw [Representation.mem_invariants] at hu hv
    have hv_all : ∀ h : H, U.ρ h v = v := hv
    have hu_S : ∀ g : S, W.ρ g.1 u = u := fun g => hu g
    have h1 : TensorProduct.tmul k (∑ q : H ⧸ S, W.ρ (s q) u) v =
        ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (TensorProduct.tmul k u v) := by
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [Rep.tensor_ρ, tprod_apply, hv_all (s q)]
    refine ⟨h1, ?_⟩
    rw [Representation.mem_invariants]
    intro h
    rw [map_sum]
    have hterm : ∀ q : H ⧸ S,
        (W ⊗ U).ρ h ((W ⊗ U).ρ (s q) (u ⊗ₜ[k] v)) =
          (W ⊗ U).ρ (s (h • q)) (u ⊗ₜ[k] v) := by
      intro q
      have hq : (QuotientGroup.mk (s (h • q)) : H ⧸ S) = QuotientGroup.mk (h * s q) := by
        calc (QuotientGroup.mk (s (h • q)) : H ⧸ S) = h • q := hs (h • q)
          _ = h • (QuotientGroup.mk (s q) : H ⧸ S) := by rw [hs q]
          _ = QuotientGroup.mk (h * s q) := rfl
      have hmem : (s (h • q))⁻¹ * (h * s q) ∈ S := (QuotientGroup.eq).mp hq
      let g : S := ⟨(s (h • q))⁻¹ * (h * s q), hmem⟩
      have hmul : h * s q = s (h • q) * g.1 := by simp [g]
      rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply]
      congr 1
      simp [Rep.tensor_ρ, tprod_apply, hu_S g, hv_all g.1]
    calc ∑ q : H ⧸ S, (W ⊗ U).ρ h ((W ⊗ U).ρ (s q) (u ⊗ₜ[k] v))
        = ∑ q : H ⧸ S, (W ⊗ U).ρ (s (h • q)) (u ⊗ₜ[k] v) :=
            Finset.sum_congr rfl fun q _ => hterm q
      _ = ∑ q : H ⧸ S, (W ⊗ U).ρ (s q) (u ⊗ₜ[k] v) :=
            Equiv.sum_comp (MulAction.toPerm h) (fun q => (W ⊗ U).ρ (s q) (u ⊗ₜ[k] v))
