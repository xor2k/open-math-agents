import OMAStatements.S_mo_324164

open AlgebraicGeometry CategoryTheory Limits TensorProduct
open scoped AlgebraicGeometry

namespace OMA_Helpers

universe u

private theorem scalars_of_closed_field {K B : Type u} [Field K] [IsAlgClosed K]
    [CommRing B] [IsReduced B] [Algebra K B] [Algebra.IsIntegral K B]
    [ConnectedSpace (PrimeSpectrum B)] : Function.Surjective (algebraMap K B) := by
  classical
  intro b
  let Z (a : K) := PrimeSpectrum.zeroLocus ({b - algebraMap K B a} : Set B)
  have hz (a : K) (p : PrimeSpectrum B) :
      p ∈ Z a ↔ (Ideal.Quotient.mkₐ K p.asIdeal) b = algebraMap K (B ⧸ p.asIdeal) a := by
    change ({b - algebraMap K B a} : Set B) ⊆ p.asIdeal ↔ _
    rw [Set.singleton_subset_iff]
    change b - algebraMap K B a ∈ p.asIdeal ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ K p.asIdeal) (b - algebraMap K B a) = 0 ↔ _
    simp only [map_sub, AlgHom.commutes, sub_eq_zero]
  obtain ⟨g, hg, hgb⟩ := Algebra.IsIntegral.isIntegral (R := K) b
  let roots := g.roots.toFinset
  have covers (p : PrimeSpectrum B) : ∃ a ∈ roots, p ∈ Z a := by
    have := p.isPrime
    obtain ⟨a, ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := K) (K := B ⧸ p.asIdeal) |>.2 ((Ideal.Quotient.mkₐ K p.asIdeal) b)
    refine ⟨a, ?_, (hz a p).2 ha.symm⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg.ne_zero]
    change Polynomial.aeval a g = 0
    change Polynomial.aeval b g = 0 at hgb
    apply (algebraMap K (B ⧸ p.asIdeal)).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ha, Polynomial.aeval_algHom_apply,
      hgb, map_zero]
  let p₀ : PrimeSpectrum B := Classical.choice inferInstance
  obtain ⟨a, ha, hp₀⟩ := covers p₀
  have hcompl : (Z a)ᶜ = ⋃ c ∈ (↑(roots.erase a) : Set K), Z c := by
    ext p
    have := p.isPrime
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro hp
      obtain ⟨c, hc, hpc⟩ := covers p
      refine ⟨c, ⟨?_, hc⟩, hpc⟩
      rintro rfl
      exact hp hpc
    · rintro ⟨c, ⟨hca, _⟩, hc⟩ hp
      exact hca ((algebraMap K (B ⧸ p.asIdeal)).injective
        (((hz c p).1 hc).symm.trans ((hz a p).1 hp)))
  have hopen : IsOpen (Z a) := by
    apply isClosed_compl_iff.mp
    rw [hcompl]
    exact (roots.erase a).finite_toSet.isClosed_biUnion fun c _ ↦
      PrimeSpectrum.isClosed_zeroLocus _
  have hall : Z a = Set.univ := IsClopen.eq_univ ⟨PrimeSpectrum.isClosed_zeroLocus _, hopen⟩ ⟨p₀, hp₀⟩
  refine ⟨a, (sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp ?_)).symm⟩
  rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Submodule.mem_iInf]
  intro p
  have hp : p ∈ Z a := hall.symm ▸ Set.mem_univ p
  exact hp (Set.mem_singleton _)

private noncomputable abbrev scalars {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) :
    A ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ f.appTop

private theorem field_sections (K : Type u) [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [IsProper f] [GeometricallyConnected f]
    [GeometricallyReduced f] : Function.Surjective (scalars f).hom := by
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : AlgebraicGeometry.IsReduced X :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := universallyClosed_respectsIso
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality,
      MorphismProperty.cancel_right_of_respectsIso (P := @UniversallyClosed)]
    infer_instance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have : ConnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    (X.toSpecΓ.surjective).connectedSpace X.toSpecΓ.continuous
  let F := (scalars f).hom
  have hF : F.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  let : Algebra K Γ(X, ⊤) := F.toAlgebra
  have : Algebra.IsIntegral K Γ(X, ⊤) := ⟨hF⟩
  exact scalars_of_closed_field

section Algebra

variable {R B C : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup C] [Module R C]

private def TensorScalars (d : B →ₗ[R] C) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ b : M ⊗[R] B, d.lTensor M b = 0 → ∃ m : M, m ⊗ₜ[R] (1 : B) = b

private theorem tensor_natural {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (d : B →ₗ[R] C) (j : M →ₗ[R] N) (b : M ⊗[R] B) :
    d.lTensor N (j.rTensor B b) = j.rTensor C (d.lTensor M b) := by
  simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

private theorem tensor_scalars_injective [Module.FaithfullyFlat R B]
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Injective (fun m : M ↦ m ⊗ₜ[R] (1 : B)) := by
  intro m n h
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B) M
  simpa only [TensorProduct.mk_apply, TensorProduct.comm_tmul] using
    congrArg (TensorProduct.comm R M B) h

private theorem TensorScalars.of_injective [Module.FaithfullyFlat R B]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {d : B →ₗ[R] C} (j : M →ₗ[R] N) (hj : Function.Injective j)
    (hN : TensorScalars d N) : TensorScalars d M := by
  intro b hb
  obtain ⟨n, hn⟩ := hN (j.rTensor B b) (by rw [tensor_natural, hb, map_zero])
  have hn₀ : n ∈ LinearMap.range j := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply tensor_scalars_injective (R := R) (B := B)
    change (LinearMap.range j).mkQ n ⊗ₜ[R] (1 : B) = 0 ⊗ₜ[R] (1 : B)
    rw [zero_tmul, ← LinearMap.rTensor_tmul, hn, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp]
    have hcomp : (LinearMap.range j).mkQ ∘ₗ j = 0 :=
      (LinearMap.exact_map_mkQ_range j).linearMap_comp_eq_zero
    rw [hcomp, LinearMap.rTensor_zero, LinearMap.zero_apply]
  obtain ⟨m, rfl⟩ := hn₀
  refine ⟨m, Module.Flat.rTensor_preserves_injective_linearMap j hj ?_⟩
  rw [LinearMap.rTensor_tmul, hn]

private theorem TensorScalars.of_exact [Module.Flat R B] [Module.Flat R C]
    {L M N : Type u} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module R L] [Module R M] [Module R N]
    {d : B →ₗ[R] C} (hd : d 1 = 0) (i : L →ₗ[R] M) (j : M →ₗ[R] N)
    (hi : Function.Injective i) (hj : Function.Surjective j) (hij : Function.Exact i j)
    (hL : TensorScalars d L) (hN : TensorScalars d N) : TensorScalars d M := by
  intro b hb
  obtain ⟨n, hn⟩ := hN (j.rTensor B b) (by rw [tensor_natural, hb, map_zero])
  obtain ⟨m, rfl⟩ := hj n
  have hm : j.rTensor B (b - m ⊗ₜ[R] (1 : B)) = 0 := by
    rw [map_sub, LinearMap.rTensor_tmul, hn, sub_self]
  obtain ⟨b', hb'⟩ := (Module.Flat.rTensor_exact B hij _).mp hm
  have hd' : d.lTensor L b' = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := C) i hi
    rw [map_zero, ← tensor_natural, hb', map_sub, LinearMap.lTensor_tmul,
      hb, hd, tmul_zero, sub_zero]
  obtain ⟨l, rfl⟩ := hL b' hd'
  rw [LinearMap.rTensor_tmul] at hb'
  exact ⟨i l + m, by rw [add_tmul, hb', sub_add_cancel]⟩

private theorem scalars_of_field_tests [IsNoetherianRing R]
    [Module.FaithfullyFlat R B] [Module.Flat R C]
    (d : B →ₗ[R] C) (hd : d 1 = 0)
    (hfield : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], TensorScalars d K) :
    ∀ b : B, d b = 0 → ∃ r : R, algebraMap R B r = b := by
  have hprime (P : Ideal R) [P.IsPrime] : TensorScalars d (R ⧸ P) := by
    let F := FractionRing (R ⧸ P)
    let K := AlgebraicClosure F
    let e : (R ⧸ P) →+* K := (algebraMap F K).comp (algebraMap (R ⧸ P) F)
    let : Algebra R K := (e.comp (Ideal.Quotient.mk P)).toAlgebra
    let j : (R ⧸ P) →ₗ[R] K :=
      { toFun := e
        map_add' := e.map_add
        map_smul' := fun r x ↦ e.map_mul (Ideal.Quotient.mk P r) x }
    exact TensorScalars.of_injective j
      ((algebraMap F K).injective.comp (IsFractionRing.injective (R ⧸ P) F))
      (hfield K)
  have hquot (I : Submodule R R) : TensorScalars d (R ⧸ I) := by
    induction I using IsNoetherian.induction with
    | hgt I ih =>
      by_cases hI : I = ⊤
      · subst I
        intro b _
        exact ⟨0, Subsingleton.elim _ _⟩
      obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hI)
      have hx' : I.mkQ x ≠ 0 := fun h ↦ hx ((Submodule.Quotient.mk_eq_zero I).mp h)
      obtain ⟨P, hP, _⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hx'
      obtain ⟨hp, y, he⟩ := isAssociatedPrime_iff.mp hP
      let g := LinearMap.toSpanSingleton R (R ⧸ I) y
      have hg : P = LinearMap.ker g := by
        ext r
        simp [he, Submodule.mem_colon_singleton, g, LinearMap.toSpanSingleton_apply]
      let i : (R ⧸ P) →ₗ[R] R ⧸ I := P.liftQ g hg.le
      have hi : Function.Injective i := LinearMap.ker_eq_bot.mp
        (P.ker_liftQ_eq_bot' g hg)
      let J := Submodule.comap I.mkQ i.range
      have hIJ : I ≤ J := by
        intro r hr
        change I.mkQ r ∈ i.range
        have hz : I.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero I).2 hr
        rw [hz]
        exact i.range.zero_mem
      have ht : I < J := by
        refine lt_of_le_of_ne hIJ ?_
        intro h
        have hy : y ∈ i.range := ⟨P.mkQ 1, by change g 1 = y; simp [g]⟩
        obtain ⟨z, rfl⟩ := I.mkQ_surjective y
        have hz : z ∈ I := h.symm ▸ (show z ∈ J from hy)
        have hz' : I.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero I).2 hz
        exact hp.ne_top (top_unique fun r _ ↦ by
          rw [he, Submodule.mem_colon_singleton, hz', smul_zero]
          exact Submodule.zero_mem _)
      let j := Submodule.factor hIJ
      have he' : Function.Exact i j := by
        rw [LinearMap.exact_iff, Submodule.ker_mapQ, Submodule.comap_id,
          Submodule.map_comap_eq_of_surjective I.mkQ_surjective]
      exact TensorScalars.of_exact hd i j hi (Submodule.factor_surjective hIJ) he'
        (hprime P) (ih J ht)
  have hR : TensorScalars d R := TensorScalars.of_injective (⊥ : Submodule R R).mkQ
    (by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]) (hquot ⊥)
  intro b hb
  obtain ⟨r, hr⟩ := hR (1 ⊗ₜ[R] b) (by rw [LinearMap.lTensor_tmul, hb, tmul_zero])
  exact ⟨r, by simpa [Algebra.smul_def] using congrArg (TensorProduct.lid R B) hr⟩

end Algebra

private theorem sections_descent {X Y Z : Scheme.{u}} (p : Y ⟶ X)
    [EffectiveEpi p] {l r : Z ⟶ Y} (h : IsKernelPair p l r)
    (b : Γ(Y, ⊤)) (hb : l.appTop b = r.appTop b) : ∃ a : Γ(X, ⊤), p.appTop a = b := by
  let G := Scheme.Γ.rightOp
  have : G.IsLeftAdjoint := ΓSpec.adjunction.isLeftAdjoint
  let hc := isColimitCoforkMapOfIsColimit G h.w h.toCoequalizer'
  have w : p.appTop ≫ l.appTop = p.appTop ≫ r.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h.w]
  let hl : IsLimit (Fork.ofι p.appTop w) :=
    (Cofork.isColimitOfπEquivIsLimitUnop _ _ _ w rfl) hc
  let ht := isLimitForkMapOfIsLimit (forget CommRingCat) w hl
  obtain ⟨a, ha, _⟩ := Types.unique_of_type_equalizer _ _ ht b hb
  exact ⟨a, ha⟩

private theorem sections_injective {X Y : Scheme.{u}} (p : Y ⟶ X) [Epi p] :
    Function.Injective p.appTop := by
  have : Scheme.Γ.rightOp.IsLeftAdjoint := ΓSpec.adjunction.isLeftAdjoint
  have : Epi (Scheme.Γ.rightOp.map p) := inferInstance
  have : Mono p.appTop := inferInstanceAs (Mono (Scheme.Γ.rightOp.map p).unop)
  exact ConcreteCategory.injective_of_mono_of_preservesPullback _

open Algebra.TensorProduct

private noncomputable abbrev specMap {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom g)

private noncomputable abbrev readSections {B : Type u} [CommRing B] {X : Scheme.{u}}
    (p : Spec (CommRingCat.of B) ⟶ X) : Γ(X, ⊤) ⟶ CommRingCat.of B :=
  p.appTop ≫ (Scheme.ΓSpecIso _).hom

private theorem read_comp {B D : Type u} [CommRing B] [CommRing D]
    {X : Scheme.{u}} (p : Spec (CommRingCat.of B) ⟶ X) (g : B →+* D) :
    readSections (specMap g ≫ p) = readSections p ≫ CommRingCat.ofHom g := by
  simp only [readSections, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]

private theorem read_spec {B D : Type u} [CommRing B] [CommRing D] (g : B →+* D) :
    (Scheme.ΓSpecIso _).inv ≫ readSections (specMap g) = CommRingCat.ofHom g := by
  simp only [readSections, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

private theorem tensor_square (R K B : Type u) [CommRing R] [CommRing K] [CommRing B]
    [Algebra R K] [Algebra R B] :
    IsPullback (specMap (algebraMap K (K ⊗[R] B)))
      (specMap (includeRight : B →ₐ[R] K ⊗[R] B).toRingHom)
      (specMap (algebraMap R K)) (specMap (algebraMap R B)) := by
  refine (IsPullback.of_hasPullback _ _).of_iso' (pullbackSpecIso R K B).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, specMap] using pullbackSpecIso_inv_fst' R K B
  · simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, specMap, AlgHom.toRingHom_eq_coe] using pullbackSpecIso_inv_snd R K B
  · simp
  · simp

private theorem tensor_comp_left {R K B C : Type u} [CommRing R] [CommRing K]
    [CommRing B] [CommRing C] [Algebra R K] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) :
    specMap (Algebra.TensorProduct.map (AlgHom.id R K) g).toRingHom ≫
      specMap (algebraMap K (K ⊗[R] B)) = specMap (algebraMap K (K ⊗[R] C)) := by
  rw [← Spec.map_comp]
  congr 1
  ext k
  change (Algebra.TensorProduct.map (AlgHom.id R K) g) (k ⊗ₜ[R] 1) = k ⊗ₜ[R] 1
  simp

private theorem tensor_comp_right {R K B C : Type u} [CommRing R] [CommRing K]
    [CommRing B] [CommRing C] [Algebra R K] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) :
    specMap (Algebra.TensorProduct.map (AlgHom.id R K) g).toRingHom ≫
      specMap (includeRight : B →ₐ[R] K ⊗[R] B).toRingHom =
      specMap (includeRight : C →ₐ[R] K ⊗[R] C).toRingHom ≫ specMap g.toRingHom := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

private theorem tensor_field_sections {R B C K : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Field K] [IsAlgClosed K] [Algebra R B] [Algebra R C] [Algebra R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsProper f] [GeometricallyConnected f] [GeometricallyReduced f]
    (p : Spec (CommRingCat.of B) ⟶ X) [Surjective p] [Flat p] [QuasiCompact p]
    (l r : B →ₐ[R] C) (h : IsKernelPair p (specMap l.toRingHom) (specMap r.toRingHom))
    (hf : p ≫ f = specMap (algebraMap R B)) :
    TensorScalars (l.toLinearMap - r.toLinearMap) K := by
  let k := specMap (algebraMap R K)
  let Xk := pullback k f
  let q : Xk ⟶ Spec (CommRingCat.of K) := pullback.fst k f
  let t : Xk ⟶ X := pullback.snd k f
  let Bk := K ⊗[R] B
  let Ck := K ⊗[R] C
  let iB := specMap (includeRight : B →ₐ[R] Bk).toRingHom
  let iC := specMap (includeRight : C →ₐ[R] Ck).toRingHom
  let jB := specMap (algebraMap K Bk)
  let jC := specMap (algebraMap K Ck)
  have hB : IsPullback jB iB k (p ≫ f) := hf.symm ▸ tensor_square R K B
  let pk : Spec (CommRingCat.of Bk) ⟶ Xk := pullback.lift jB (iB ≫ p)
    (by simpa only [Category.assoc] using hB.w)
  have pkq : pk ≫ q = jB := pullback.lift_fst _ _ _
  have pkt : pk ≫ t = iB ≫ p := pullback.lift_snd _ _ _
  have hp : IsPullback pk iB t p := by
    refine IsPullback.of_right ?_ pkt (IsPullback.of_hasPullback k f)
    rwa [pkq]
  have : Surjective pk := MorphismProperty.of_isPullback hp.flip inferInstance
  have : Flat pk := MorphismProperty.of_isPullback hp.flip inferInstance
  have : QuasiCompact pk := MorphismProperty.of_isPullback hp.flip inferInstance
  let lk := specMap (Algebra.TensorProduct.map (AlgHom.id R K) l).toRingHom
  let rk := specMap (Algebra.TensorProduct.map (AlgHom.id R K) r).toRingHom
  have ll : lk ≫ iB = iC ≫ specMap l.toRingHom := tensor_comp_right l
  have rr : rk ≫ iB = iC ≫ specMap r.toRingHom := tensor_comp_right r
  have ll' : lk ≫ jB = jC := tensor_comp_left l
  have rr' : rk ≫ jB = jC := tensor_comp_left r
  have hC : IsPullback jC iC k (specMap l.toRingHom ≫ (p ≫ f)) := by
    rw [hf, ← Spec.map_comp]
    convert tensor_square R K C using 1
    congr 1
    ext x
    exact l.commutes x
  have hl : IsPullback lk iC iB (specMap l.toRingHom) := by
    refine IsPullback.of_right ?_ ll hB
    rwa [ll']
  have hk : lk ≫ pk = rk ≫ pk := by
    apply pullback.hom_ext
    · change lk ≫ pk ≫ q = rk ≫ pk ≫ q
      rw [pkq, ll', rr']
    · change lk ≫ pk ≫ t = rk ≫ pk ≫ t
      rw [pkt, ← Category.assoc, ← Category.assoc, ll, rr]
      simp only [Category.assoc, h.w]
  have hker : IsKernelPair pk lk rk := by
    refine IsPullback.of_bot ?_ hk hp
    rw [pkt, rr]
    exact hl.paste_vert h
  intro b hb
  have aux (g : B →ₐ[R] C) (z : K ⊗[R] B) :
      g.toLinearMap.lTensor K z = Algebra.TensorProduct.map (AlgHom.id R K) g z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have he : Algebra.TensorProduct.map (AlgHom.id R K) l b =
      Algebra.TensorProduct.map (AlgHom.id R K) r b := by
    rwa [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero, aux l b, aux r b] at hb
  let b' := (Scheme.ΓSpecIso (CommRingCat.of Bk)).inv b
  have hb' : lk.appTop b' = rk.appTop b' := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Ck)).hom).1
    change ((Scheme.ΓSpecIso _).inv ≫ readSections lk) b =
      ((Scheme.ΓSpecIso _).inv ≫ readSections rk) b
    dsimp only [lk, rk]
    rw [read_spec, read_spec]
    exact he
  obtain ⟨a, ha⟩ := sections_descent pk hker b' hb'
  have : IsProper q := inferInstanceAs (IsProper (pullback.fst k f))
  have : GeometricallyReduced q := inferInstanceAs (GeometricallyReduced (pullback.fst k f))
  have : GeometricallyConnected q := inferInstanceAs (GeometricallyConnected (pullback.fst k f))
  obtain ⟨x, hx⟩ := field_sections K q a
  refine ⟨x, ?_⟩
  have hread : scalars q ≫ readSections pk = CommRingCat.ofHom (algebraMap K Bk) := by
    calc
      _ = (Scheme.ΓSpecIso _).inv ≫ readSections (pk ≫ q) := by
        simp only [scalars, readSections, Scheme.Hom.comp_appTop, Category.assoc]
      _ = _ := by rw [pkq]; exact read_spec _
  have hh := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hread) x
  change readSections pk ((scalars q) x) = algebraMap K Bk x at hh
  rw [hx, readSections, CommRingCat.comp_apply, ha] at hh
  exact hh.symm.trans (Iso.inv_hom_id_apply (C := CommRingCat) _ _)

private theorem affine_cover_sections {R B C : Type u} [CommRing R] [CommRing B]
    [CommRing C] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f]
    (p : Spec (CommRingCat.of B) ⟶ X) [Surjective p] [Flat p] [QuasiCompact p]
    (φ : R →+* B) (hf : p ≫ f = specMap φ) (l r : B →+* C)
    (h : IsKernelPair p (specMap l) (specMap r)) : IsIso (scalars f) := by
  let : Algebra R B := φ.toAlgebra
  let : Algebra R C := (l.comp φ).toAlgebra
  have hcomp : specMap l ≫ specMap φ = specMap r ≫ specMap φ := by
    rw [← hf]
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ f) h.w
  have hr : r.comp φ = l.comp φ := by
    rw [← Spec.map_comp, ← Spec.map_comp] at hcomp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hcomp.symm)
  let L : B →ₐ[R] C := ⟨l, fun _ ↦ rfl⟩
  let P : B →ₐ[R] C := ⟨r, fun x ↦ DFunLike.congr_fun hr x⟩
  have hφ : φ.FaithfullyFlat := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ)).mp
    rw [← show p ≫ f = Spec.map (CommRingCat.ofHom φ) from hf]
    exact ⟨inferInstance, inferInstance⟩
  have : Module.FaithfullyFlat R B := hφ
  have : Flat (specMap l) := MorphismProperty.of_isPullback h.flip inferInstance
  have hflat : (l.comp φ).Flat := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom (l.comp φ))).mp
    change Flat (Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom l))
    rw [Spec.map_comp, ← show p ≫ f = Spec.map (CommRingCat.ofHom φ) from hf]
    exact inferInstance
  have : Module.Flat R C := hflat
  have eqread : scalars f ≫ readSections p = CommRingCat.ofHom φ := by
    calc
      _ = (Scheme.ΓSpecIso _).inv ≫ readSections (p ≫ f) := by
        simp only [scalars, readSections, Scheme.Hom.comp_appTop, Category.assoc]
      _ = _ := by rw [hf]; exact read_spec _
  have hp : Function.Injective (readSections p) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1.comp (sections_injective p)
  apply (ConcreteCategory.isIso_iff_bijective (scalars f)).mpr
  constructor
  · intro x y he
    apply hφ.injective
    change (CommRingCat.ofHom φ) x = (CommRingCat.ofHom φ) y
    rw [← eqread]
    exact congrArg (readSections p) he
  · intro a
    let b := readSections p a
    have ee : readSections p ≫ CommRingCat.ofHom l =
        readSections p ≫ CommRingCat.ofHom r := by
      rw [← read_comp, ← read_comp, h.w]
    have eb : (L.toLinearMap - P.toLinearMap) b = 0 := by
      change l b - r b = 0
      exact sub_eq_zero.mpr (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ee) a)
    obtain ⟨x, hx⟩ := scalars_of_field_tests (L.toLinearMap - P.toLinearMap)
      (by simp) (fun K _ _ _ ↦ tensor_field_sections (K := K) f p L P h hf) b eb
    refine ⟨x, hp ?_⟩
    change (scalars f ≫ readSections p) x = b
    rw [eqread]
    exact hx

private theorem proper_sections {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [GeometricallyConnected f] [GeometricallyReduced f] :
    IsIso (scalars f) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := X.affineCover.finiteSubcover
  let Y := ∐ (fun i : U.I₀ ↦ U.X i)
  have : IsAffine Y := inferInstance
  let g : Y ⟶ X := Sigma.desc (fun i ↦ U.f i)
  have : Flat g := inferInstance
  have : Surjective g := by
    constructor
    intro x
    obtain ⟨i, y, rfl⟩ := U.exists_eq x
    refine ⟨Sigma.ι U.X i y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  let p := Y.isoSpec.inv ≫ g
  have : Surjective p := inferInstanceAs (Surjective (Y.isoSpec.inv ≫ g))
  have : Flat p := inferInstanceAs (Flat (Y.isoSpec.inv ≫ g))
  have : IsAffineHom (p ≫ f) := inferInstance
  have : IsAffineHom p := IsAffineHom.of_comp p f
  have : QuasiCompact p := inferInstance
  let V := pullback p p
  have : IsAffine V := inferInstanceAs (IsAffine (pullback p p))
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (p ≫ f)
  obtain ⟨l, hl⟩ := Spec.map_surjective (V.isoSpec.inv ≫ pullback.fst p p)
  obtain ⟨r, hr⟩ := Spec.map_surjective (V.isoSpec.inv ≫ pullback.snd p p)
  have hk : IsKernelPair p (Spec.map l) (Spec.map r) :=
    (IsPullback.of_hasPullback p p).of_iso' V.isoSpec.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hl.symm)
      (by simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hr.symm)
      (by simp) (by simp)
  exact affine_cover_sections f p φ.hom hφ.symm l.hom r.hom hk

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324164.main := by
  intro A hA X f hp hf hc hr
  exact OMA_Helpers.proper_sections f
