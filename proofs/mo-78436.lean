import OMAStatements.S_mo_78436

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial OMA.S_mo_78436

namespace Counterexample

abbrev K := ZMod 2
abbrev R := Polynomial K
abbrev T := Localization.Away (X : R)
noncomputable abbrev A := Spec (.of R)
noncomputable abbrev B := Spec (.of T)
noncomputable abbrev s : A ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K R))
noncomputable abbrev j : B ⟶ A :=
  Spec.map (CommRingCat.ofHom (algebraMap R T))

lemma inj : Function.Injective (algebraMap R T) :=
  IsLocalization.injective T
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero))

instance : IsDomain T :=
  IsLocalization.isDomain_localization (M := Submonoid.powers (X : R))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero))

instance : IsOpenImmersion j := by
  unfold j
  infer_instance

instance : Smooth s := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change RingHom.Smooth (algebraMap K R)
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

lemma va : IsVariety s :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

lemma vb : IsVariety (j ≫ s) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

lemma res {Y S : Scheme.{0}} (f : Y ⟶ S) (h : IsVariety f) [Smooth f] :
    HasResolution f := by
  haveI := h.1
  refine ⟨Y, f, 𝟙 _, h, inferInstance, Category.id_comp _, inferInstance,
    genericPoint Y, genericPoint_spec Y, ?_, ?_⟩
  · simpa using genericPoint_spec Y
  · infer_instance

lemma bir : Scheme.BirationalOver s (j ≫ s) := by
  refine ⟨{
    source := j.opensRange
    target := ⊤
    dense_source := j.opensRange.isOpen.dense (Set.range_nonempty j)
    dense_target := dense_univ
    iso := j.isoOpensRange.symm ≪≫ (Scheme.topIso B).symm
  }, ?_⟩
  simp [Scheme.PartialIso.IsOver]

lemma bij {V Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral V]
    [AlgebraicGeometry.IsIntegral Y] [IsAffine Y]
    [IsIntegrallyClosed Γ(Y, ⊤)] (f : V ⟶ Y) (hf : ProperBirational f) :
    Function.Bijective f.appTop := by
  haveI := hf.1
  obtain ⟨v, _, hy, hi⟩ := hf.2
  haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨f v, trivial⟩⟩
  let e : Y.presheaf.stalk (f v) ≅ Y.functionField :=
    eqToIso (congrArg Y.presheaf.stalk (hy.eq (genericPoint_spec Y)))
  let g : Γ(V, ⊤) ⟶ Y.functionField :=
    V.presheaf.germ ⊤ v trivial ≫ inv (f.stalkMap v) ≫ e.hom
  have hg : Function.Injective g :=
    (ConcreteCategory.bijective_of_isIso e.hom).1.comp
      ((ConcreteCategory.bijective_of_isIso (inv (f.stalkMap v))).1.comp
        (germ_injective_of_isIntegral V (U := ⊤) v trivial))
  have he : Y.presheaf.germ ⊤ (f v) trivial ≫ e.hom = Y.germToFunctionField ⊤ := by
    suffices ∀ (y : Y) (h : y = genericPoint Y),
        Y.presheaf.germ ⊤ y trivial ≫ (eqToIso (congrArg Y.presheaf.stalk h)).hom =
          Y.germToFunctionField ⊤ from this _ (hy.eq (genericPoint_spec Y))
    rintro _ rfl
    simp [Scheme.germToFunctionField]
  have hc : f.appTop ≫ g = Y.germToFunctionField ⊤ := by
    have h : f.appTop ≫ V.presheaf.germ ⊤ v trivial =
        Y.presheaf.germ ⊤ (f v) trivial ≫ f.stalkMap v :=
      (f.germ_stalkMap ⊤ v trivial).symm
    unfold g
    rw [← Category.assoc, h, Category.assoc, IsIso.hom_inv_id_assoc, he]
  have hc' : g.hom.comp f.appTop.hom = algebraMap Γ(Y, ⊤) Y.functionField :=
    congrArg CommRingCat.Hom.hom hc
  haveI := functionField_isFractionRing_of_isAffineOpen Y ⊤ (isAffineOpen_top Y)
  constructor
  · have hin := IsFractionRing.injective Γ(Y, ⊤) Y.functionField
    rw [← hc'] at hin
    exact fun _ _ h => hin (congrArg g h)
  · intro z
    have hz := (isIntegral_appTop_of_universallyClosed f z).map g.hom
    rw [hc'] at hz
    obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff Y.functionField).mp inferInstance hz
    exact ⟨r, hg ((ConcreteCategory.congr_hom hc r).trans hr)⟩

lemma injective {V Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (f : V ⟶ Y) (hf : ProperBirational f) : Function.Injective f.appTop := by
  obtain ⟨v, _, _, hi⟩ := hf.2
  have h : f.appTop ≫ V.presheaf.germ ⊤ v trivial =
      Y.presheaf.germ ⊤ (f v) trivial ≫ f.stalkMap v :=
    (f.germ_stalkMap ⊤ v trivial).symm
  have hin : Function.Injective (f.appTop ≫ V.presheaf.germ ⊤ v trivial) := by
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso (f.stalkMap v)).1.comp
      (germ_injective_of_isIntegral Y (U := ⊤) (f v) trivial)
  exact fun _ _ he => hin (congrArg (V.presheaf.germ ⊤ v trivial) he)

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78436.main) := by
  intro h
  obtain ⟨V, t, f, g, ht, _, _, _, hf, hg⟩ :=
    h K 2 Nat.prime_two A B s (j ≫ s) va vb bir (res s va) (res _ vb)
  haveI := ht.1
  let e : R ≃+* Γ(A, ⊤) := RingEquiv.ofBijective
    (Scheme.ΓSpecIso (.of R)).inv.hom (ConcreteCategory.bijective_of_isIso _)
  haveI : IsIntegrallyClosed Γ(A, ⊤) := IsIntegrallyClosed.of_equiv e
  let d : Γ(A, ⊤) ≃+* Γ(V, ⊤) := RingEquiv.ofBijective f.appTop.hom (bij f hf)
  let ψ : T →+* R := (d.symm.trans e.symm).toRingHom.comp
    ((Scheme.ΓSpecIso (.of T)).inv ≫ g.appTop).hom
  have hi : Function.Injective ψ :=
    (d.symm.trans e.symm).injective.comp ((Counterexample.injective g hg).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of T)).inv).1)
  have hu : IsUnit (algebraMap R T X) := IsLocalization.Away.algebraMap_isUnit (X : R)
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp (hu.map ψ)
  have hc1 : c = 1 := by
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) c hc.ne_zero
  have hx : (X : R) = 1 := by
    apply inj
    apply hi
    simpa [hc1] using he.symm
  have hh := congrArg (fun p : R => p.coeff 1) hx
  simp [Polynomial.coeff_one] at hh
