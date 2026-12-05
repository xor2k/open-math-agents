import OMAStatements.S_mo_324164
open OMA.S_mo_324164
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace MO324164
lemma fieldSections (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f]
    [GeometricallyConnected f] [GeometricallyReduced f] :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom := by
  classical
  let B := Γ(X, ⊤)
  let a := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  letI : Algebra K B := a.hom.toAlgebra
  haveI : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  haveI : AlgebraicGeometry.IsReduced X :=
    (GeometricallyReduced.eq_geometrically ▸ (inferInstance : GeometricallyReduced f)) (𝟙 _) (𝟙 X) f
      (IsPullback.of_id_snd (f := f)).flip
  haveI : Nontrivial B := (X.presheaf.Γgerm (Nonempty.some inferInstance)).hom.domain_nontrivial
  haveI : Algebra.IsIntegral K B := by
    constructor
    intro x
    have hi : a.hom.IsIntegral := by
      exact RingHom.isIntegral_respectsIso.2 f.appTop.hom
        (RingEquiv.ofBijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv))
        (isIntegral_appTop_of_universallyClosed f)
    exact hi x
  refine ⟨a.hom.injective, ?_⟩
  intro b
  let D := Algebra.adjoin K ({b} : Set B)
  let t : D := ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩
  haveI : Module.Finite K D :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_singleton b)
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : IsArtinianRing D := IsArtinianRing.of_finite K D
  let g : X ⟶ Spec (CommRingCat.of D) :=
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom D.val.toRingHom)
  have hg : (Set.range g).Subsingleton :=
    (isConnected_range g.continuous).isPreconnected.subsingleton
  let x : X := Nonempty.some inferInstance
  let p : PrimeSpectrum D := g x
  haveI : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  haveI : Algebra.IsIntegral K (D ⧸ p.asIdeal) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ K p.asIdeal) Ideal.Quotient.mk_surjective
  obtain ⟨k, hk⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := K) (K := D ⧸ p.asIdeal)).2 (Ideal.Quotient.mk p.asIdeal t)
  have ht : t - algebraMap K D k ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hk.symm
  refine ⟨k, sub_eq_zero.mp ?_ |>.symm⟩
  apply eq_zero_of_basicOpen_eq_bot
  rw [← X.toSpecΓ_preimage_basicOpen]
  apply bot_unique
  intro y hy
  have he : g y = p := hg ⟨y, rfl⟩ ⟨x, rfl⟩
  have hm : t - algebraMap K D k ∈ (g y : PrimeSpectrum D).asIdeal := he.symm ▸ ht
  change b - a.hom k ∈ (X.toSpecΓ y : PrimeSpectrum B).asIdeal at hm
  exact hy hm
section
variable {R B C : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup C] [Module R C] [Module.FaithfullyFlat R B] [Module.Flat R C]
  (d : B →ₗ[R] C)

lemma pureTensor (N : Type u) [AddCommGroup N] [Module R N] :
    Function.Injective ((Algebra.linearMap R B).rTensor N) := by
  let e := TensorProduct.lid R N
  have he : (Algebra.linearMap R B).rTensor N =
      (TensorProduct.mk R B N 1).comp e.toLinearMap := by
    ext r n
    simp [e, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [he]
  exact (Module.FaithfullyFlat.tensorProduct_mk_injective N).comp e.injective

lemma tensorComm {P Q M N : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : P →ₗ[R] Q) (g : M →ₗ[R] N)
    (x : P ⊗[R] M) :
    (f.rTensor N) (g.lTensor P x) = g.lTensor Q (f.rTensor M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p m => simp
  | add x y hx hy => simp [hx, hy]

lemma exactTensorDesc {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : M →ₗ[R] N) (hi : Function.Injective i)
    (hz : d.comp (Algebra.linearMap R B) = 0)
    (h : Function.Exact ((Algebra.linearMap R B).rTensor N) (d.rTensor N)) :
    Function.Exact ((Algebra.linearMap R B).rTensor M) (d.rTensor M) := by
  let a := Algebra.linearMap R B
  have hzM : (d.rTensor M).comp (a.rTensor M) = 0 := by
    apply TensorProduct.ext
    ext m
    have hr : d (a 1) = 0 := DFunLike.congr_fun hz 1
    simp [hr]
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h (i.lTensor B x)).mp (by rw [tensorComm d i, hx, map_zero])
    have hq : i.range.mkQ.lTensor R y = 0 := by
      apply (pureTensor (B := B) (N ⧸ i.range)).eq_iff.mp
      rw [map_zero, tensorComm a, hy]
      have hq' := (Module.Flat.lTensor_exact B (LinearMap.exact_map_mkQ_range i) (i.lTensor B x)).2
        ⟨x, rfl⟩
      exact hq' 
    obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact R (LinearMap.exact_map_mkQ_range i) y).mp hq
    refine ⟨z, Module.Flat.lTensor_preserves_injective_linearMap (M := B) i hi ?_⟩
    rw [← tensorComm a i, hz, hy]
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun hzM y

lemma exactTensorAsc {L M N : Type u} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : L →ₗ[R] M) (p : M →ₗ[R] N) (hi : Function.Injective i)
    (hp : Function.Surjective p) (e : Function.Exact i p)
    (hz : d.comp (Algebra.linearMap R B) = 0)
    (hL : Function.Exact ((Algebra.linearMap R B).rTensor L) (d.rTensor L))
    (hN : Function.Exact ((Algebra.linearMap R B).rTensor N) (d.rTensor N)) :
    Function.Exact ((Algebra.linearMap R B).rTensor M) (d.rTensor M) := by
  let a := Algebra.linearMap R B
  have hzM : (d.rTensor M).comp (a.rTensor M) = 0 := by
    apply TensorProduct.ext
    ext m
    have hr : d (a 1) = 0 := DFunLike.congr_fun hz 1
    simp [hr]
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hN (p.lTensor B x)).mp (by rw [tensorComm, hx, map_zero])
    obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective R hp y
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact B e (x - a.rTensor M z)).mp (by
      rw [map_sub, ← tensorComm a p, hy, sub_self])
    have hw0 : d.rTensor L w = 0 := by
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := C) i hi
      rw [← tensorComm d i, hw, map_sub, hx]
      have h := DFunLike.congr_fun hzM z
      simpa using congrArg Neg.neg h
    obtain ⟨v, rfl⟩ := (hL _).mp hw0
    refine ⟨i.lTensor R v + z, ?_⟩
    change (a.rTensor M) (i.lTensor R v + z) = x
    rw [map_add, tensorComm a i, hw]
    abel
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun hzM y
end
section
variable {R B C : Type u} [CommRing R] [IsNoetherianRing R] [CommRing B] [Algebra R B]
  [AddCommGroup C] [Module R C] [Module.FaithfullyFlat R B] [Module.Flat R C]

lemma exactFromFields (d : B →ₗ[R] C) (hz : d.comp (Algebra.linearMap R B) = 0)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Exact ((Algebra.linearMap R B).rTensor K) (d.rTensor K)) :
    Function.Exact (Algebra.linearMap R B) d := by
  let a := Algebra.linearMap R B
  have H := IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
    (inferInstance : Module.Finite R R)
    (motive := fun N _ _ _ => Function.Exact (a.rTensor N) (d.rTensor N))
    (fun N _ _ _ _ x => by
      have : x = 0 := Subsingleton.elim _ _
      subst x
      simp only [map_zero, true_iff]
      exact ⟨0, map_zero _⟩)
    (fun N _ _ _ p e => by
      let F := FractionRing (R ⧸ p.asIdeal)
      let K := AlgebraicClosure F
      letI : Algebra R F := ((algebraMap (R ⧸ p.asIdeal) F).comp
        (Ideal.Quotient.mk p.asIdeal)).toAlgebra
      letI : Algebra R K := ((algebraMap F K).comp (algebraMap R F)).toAlgebra
      let j : (R ⧸ p.asIdeal) →ₗ[R] K :=
        { toFun := fun x => algebraMap F K (algebraMap (R ⧸ p.asIdeal) F x)
          map_add' := by simp
          map_smul' := by
            intro r x
            change _ = (algebraMap F K (algebraMap (R ⧸ p.asIdeal) F
              (Ideal.Quotient.mk p.asIdeal r))) * _
            simp [Algebra.smul_def] }
      exact exactTensorDesc d (j.comp e.toLinearMap)
        (((algebraMap F K).injective.comp (IsFractionRing.injective _ F)).comp e.injective)
        hz (h K))
    (fun L M N _ _ _ _ _ _ _ _ _ i p hi hp e hL hN =>
      exactTensorAsc d i p hi hp e hz hL hN)
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (H (x ⊗ₜ[R] (1 : R))).mp (by simp [hx])
    refine ⟨TensorProduct.rid R R y, ?_⟩
    have hc : (TensorProduct.rid R B).toLinearMap.comp (a.rTensor R) =
        a.comp (TensorProduct.rid R R).toLinearMap := by
      apply TensorProduct.ext
      ext r s
      simp
    have hh := DFunLike.congr_fun hc y
    simpa [a, hy] using hh.symm
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun hz y
end
open Opposite
noncomputable def smap {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) :
    A ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso A).inv ≫ f.appTop

lemma smap_comp {A : CommRingCat.{u}} {X Y : Scheme.{u}} (p : X ⟶ Y)
    (f : Y ⟶ Spec A) : smap (p ≫ f) = smap f ≫ p.appTop := by
  simp [smap, Scheme.Hom.comp_appTop, Category.assoc]

lemma smap_spec {A B : CommRingCat.{u}} (a : A ⟶ B) :
    smap (Spec.map a) = a ≫ (Scheme.ΓSpecIso B).inv :=
  (Scheme.ΓSpecIso_inv_naturality a).symm

lemma specFactor {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) :
    X.toSpecΓ ≫ Spec.map (smap f) = f := by
  rw [smap, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp [Category.assoc]

lemma smap_inj {A : CommRingCat.{u}} {X : Scheme.{u}} {f g : X ⟶ Spec A}
    (h : smap f = smap g) : f = g := by
  rw [← specFactor f, ← specFactor g, h]

lemma descSection {U V X : Scheme.{u}} (p : U ⟶ X) [EffectiveEpi p]
    {l r : V ⟶ U} (sq : IsPullback l r p p) (b : Γ(U, ⊤))
    (hb : l.appTop b = r.appTop b) : ∃ s : Γ(X, ⊤), p.appTop s = b := by
  let R := CommRingCat.of (Polynomial (ULift.{u} ℤ))
  let a : R ⟶ Γ(U, ⊤) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _ |>.comp ULift.ringEquiv.toRingHom) b)
  let g := U.toSpecΓ ≫ Spec.map a
  have hg : smap g = a := by
    simp [g, smap_comp, smap_spec, Scheme.toSpecΓ_appTop]
  have e : l ≫ g = r ≫ g := by
    apply smap_inj
    rw [smap_comp l g, smap_comp r g, hg]
    ext
    · simp [a]
    · change l.appTop (a Polynomial.X) = r.appTop (a Polynomial.X)
      have ha : a Polynomial.X = b := by
        change Polynomial.eval₂ _ _ Polynomial.X = _
        simp
      rwa [ha]
  let H : ∀ {Z : Scheme.{u}} (i j : Z ⟶ U), i ≫ p = j ≫ p → i ≫ g = j ≫ g := by
    intro Z i j hij
    let k := sq.lift i j hij
    have h := congrArg (fun m => k ≫ m) e
    simpa [k, ← Category.assoc] using h
  let g' := EffectiveEpi.desc p g H
  refine ⟨(smap g') Polynomial.X, ?_⟩
  have hh := congrArg smap (EffectiveEpi.fac p g H)
  rw [smap_comp, hg] at hh
  have e' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) Polynomial.X
  change p.appTop ((smap g') Polynomial.X) = a Polynomial.X at e'
  refine e'.trans ?_
  change Polynomial.eval₂ _ _ Polynomial.X = _
  simp

lemma affineFlat {S U : Scheme.{u}} [IsAffine S] [IsAffine U] (p : U ⟶ S) [Flat p] :
    p.appTop.hom.Flat := p.flat_appTop

lemma pullbackAffine {A : CommRingCat.{u}} {X U : Scheme.{u}}
    [IsAffine U] (f : X ⟶ Spec A) [IsSeparated f] (p : U ⟶ X) :
    IsAffine (pullback p p) := by
  haveI : IsAffineHom p := IsAffineHom.of_comp p f
  exact isAffine_of_isAffineHom (pullback.fst p p)
noncomputable def tensorLeft (R B K : Type u) [CommRing R] [CommRing B] [CommRing K]
    [Algebra R B] [Algebra R K] : Spec (CommRingCat.of (B ⊗[R] K)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

noncomputable def tensorRight (R B K : Type u) [CommRing R] [CommRing B] [CommRing K]
    [Algebra R B] [Algebra R K] : Spec (CommRingCat.of (B ⊗[R] K)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

lemma tensorSquare {A : CommRingCat.{u}} {U : Scheme.{u}} [IsAffine U]
    (f : U ⟶ Spec A) (K : Type u) [CommRing K] [Algebra A K] :
    letI : Algebra A Γ(U, ⊤) := (smap f).hom.toAlgebra
    IsPullback (tensorLeft A Γ(U, ⊤) K ≫ U.isoSpec.inv)
      (tensorRight A Γ(U, ⊤) K) f (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  letI : Algebra A Γ(U, ⊤) := (smap f).hom.toAlgebra
  have H := ((CommRingCat.isPushout_tensorProduct A Γ(U, ⊤) K).op.map Scheme.Spec).flip
  apply H.of_iso (Iso.refl _) U.isoSpec.symm (Iso.refl _) (Iso.refl _)
  · simp [tensorLeft]
  · simp [tensorRight]
  · change Spec.map (smap f) ≫ 𝟙 _ = U.isoSpec.inv ≫ f
    have e := congrArg (fun h => U.isoSpec.inv ≫ h) (specFactor f)
    simpa [← Category.assoc] using e
  · simp

lemma baseKernel {V U X S TV TU TX T : Scheme.{u}} {p : U ⟶ X}
    {l r : V ⟶ U} (sq : IsPullback l r p p)
    {f : X ⟶ S} {k : T ⟶ S}
    {ix : TX ⟶ X} {sx : TX ⟶ T}
    (hx : IsPullback ix sx f k)
    {iu : TU ⟶ U} {su : TU ⟶ T}
    (hu : IsPullback iu su (p ≫ f) k)
    {iv : TV ⟶ V} {sv : TV ⟶ T}
    (hv : IsPullback iv sv (l ≫ p ≫ f) k) :
    let P := hx.lift (iu ≫ p) su (by simpa using hu.w)
    let L := hu.lift (iv ≫ l) sv (by simpa using hv.w)
    let R := hu.lift (iv ≫ r) sv (by rw [Category.assoc, ← Category.assoc r p f, ← sq.w, Category.assoc, ← Category.assoc]; exact hv.w)
    IsPullback L R P P := by
  dsimp only
  let P := hx.lift (iu ≫ p) su (by simpa using hu.w)
  let L := hu.lift (iv ≫ l) sv (by simpa using hv.w)
  let R := hu.lift (iv ≫ r) sv (by rw [Category.assoc, ← Category.assoc r p f, ← sq.w, Category.assoc, ← Category.assoc]; exact hv.w)
  have he : L ≫ P = R ≫ P := hx.hom_ext
    (by simp [P, L, R, sq.w]) (by simp [P, L, R])
  change IsPullback L R P P
  apply IsPullback.of_isLimit (c := PullbackCone.mk L R he)
  let m (c : PullbackCone P P) := sq.lift (c.fst ≫ iu) (c.snd ≫ iu)
    (by simpa [P] using congrArg (fun h => h ≫ ix) c.condition)
  have hn (c : PullbackCone P P) : c.fst ≫ su = c.snd ≫ su := by
    simpa [P] using congrArg (fun h => h ≫ sx) c.condition
  let n (c : PullbackCone P P) := hv.lift (m c) (c.fst ≫ su)
    (by simp [m, Category.assoc]; exact congrArg (fun h => c.fst ≫ h) hu.w)
  refine PullbackCone.IsLimit.mk he n (fun c => ?_) (fun c => ?_) (fun c j hj hk => ?_)
  · apply hu.hom_ext <;> simp [n, L, m]
  · apply hu.hom_ext <;> simp [n, R, m, hn]
  · apply hv.hom_ext
    · apply sq.hom_ext
      · simpa [L, n, m] using congrArg (fun h => h ≫ iu) hj
      · simpa [R, n, m] using congrArg (fun h => h ≫ iu) hk
    · simpa [L, n] using congrArg (fun h => h ≫ su) hj
lemma tensorLiftMap {A : CommRingCat.{u}} {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    (f : U ⟶ Spec A) (q : V ⟶ U) (K : Type u) [CommRing K] [Algebra A K] :
    letI : Algebra A Γ(U, ⊤) := (smap f).hom.toAlgebra
    letI : Algebra A Γ(V, ⊤) := (smap (q ≫ f)).hom.toAlgebra
    let e : Γ(U, ⊤) →ₐ[A] Γ(V, ⊤) :=
      ⟨q.appTop.hom, fun x => (show (q.appTop.hom.comp (smap f).hom) x =
        (smap (q ≫ f)).hom x by rw [smap_comp]; rfl)⟩
    let h := tensorSquare f K
    let w := tensorSquare (q ≫ f) K
    let m := h.lift ((tensorLeft A Γ(V, ⊤) K ≫ V.isoSpec.inv) ≫ q)
      (tensorRight A Γ(V, ⊤) K) (by simpa using w.w)
    m = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map e (AlgHom.id A K)).toRingHom) := by
  dsimp only
  apply (tensorSquare f K).hom_ext
  · rw [IsPullback.lift_fst]
    rw [← cancel_mono U.isoSpec.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [show q ≫ U.isoSpec.hom = V.isoSpec.hom ≫ Spec.map q.appTop from
      (V.isoSpec_hom_naturality q).symm, Iso.inv_hom_id_assoc]
    simp only [tensorLeft, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    rfl
  · rw [IsPullback.lift_snd]
    simp only [tensorRight, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    simp

lemma tensorLiftMapOfEq {A : CommRingCat.{u}} {U V : Scheme.{u}} [IsAffine U] [IsAffine V]
    (f : U ⟶ Spec A) (q : V ⟶ U) (fv : V ⟶ Spec A) (he : q ≫ f = fv) (K : Type u) [CommRing K] [Algebra A K] :
    letI : Algebra A Γ(U, ⊤) := (smap f).hom.toAlgebra
    letI : Algebra A Γ(V, ⊤) := (smap fv).hom.toAlgebra
    let e : Γ(U, ⊤) →ₐ[A] Γ(V, ⊤) :=
      ⟨q.appTop.hom, fun x => (show (q.appTop.hom.comp (smap f).hom) x =
        (smap fv).hom x by rw [← he, smap_comp]; rfl)⟩
    let h := tensorSquare f K
    let w := tensorSquare fv K
    let m := h.lift ((tensorLeft A Γ(V, ⊤) K ≫ V.isoSpec.inv) ≫ q)
      (tensorRight A Γ(V, ⊤) K) (by simpa [he] using w.w)
    m = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map e (AlgHom.id A K)).toRingHom) := by
  subst fv
  exact tensorLiftMap f q K

lemma chartFlat {A : CommRingCat.{u}} {U : Scheme.{u}} [IsAffine U]
    (f : U ⟶ Spec A) [Flat f] :
    (smap f).hom.Flat :=
  (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv)).comp
    f.flat_appTop

lemma chartFaithful {A : CommRingCat.{u}} {U : Scheme.{u}} [IsAffine U]
    (f : U ⟶ Spec A) [Flat f] [Surjective f] :
    letI : Algebra A Γ(U, ⊤) := (smap f).hom.toAlgebra
    Module.FaithfullyFlat A Γ(U, ⊤) := by
  letI : Algebra A Γ(U, ⊤) := (smap f).hom.toAlgebra
  haveI : Module.Flat A Γ(U, ⊤) := chartFlat f
  apply Module.FaithfullyFlat.of_comap_surjective
  intro x
  obtain ⟨y, hy⟩ := f.surjective x
  refine ⟨U.toSpecΓ y, ?_⟩
  have hh := congrArg (fun m : U ⟶ Spec A => m y) (specFactor f)
  exact hh.trans hy

set_option maxHeartbeats 1000000 in
lemma sectionsWithCover {A : CommRingCat.{u}} [IsNoetherianRing ↑A]
    {X U : Scheme.{u}} (f : X ⟶ Spec A) [IsProper f] [Flat f]
    [GeometricallyConnected f] [GeometricallyReduced f] (p : U ⟶ X)
    [IsAffine U] [Flat p] [Surjective p] [QuasiCompact p] :
    Function.Bijective (smap f).hom := by
  classical
  let V := pullback p p
  let l : V ⟶ U := pullback.fst p p
  let r : V ⟶ U := pullback.snd p p
  have sq : IsPullback l r p p := IsPullback.of_hasPullback p p
  haveI : IsAffine V := pullbackAffine f p
  let B := Γ(U, ⊤)
  let C := Γ(V, ⊤)
  letI : Algebra A B := (smap (p ≫ f)).hom.toAlgebra
  letI : Algebra A C := (smap (l ≫ p ≫ f)).hom.toAlgebra
  have hre : r ≫ p ≫ f = l ≫ p ≫ f := by rw [← Category.assoc, ← sq.w, Category.assoc]
  haveI : Module.FaithfullyFlat A B := chartFaithful (p ≫ f)
  haveI : Module.Flat A C := chartFlat (l ≫ p ≫ f)
  let e (q : V ⟶ U) (hq : q ≫ p ≫ f = l ≫ p ≫ f) : B →ₐ[A] C :=
    ⟨q.appTop.hom, fun x => by
      change ((smap (p ≫ f) ≫ q.appTop).hom x) = (smap (l ≫ p ≫ f)).hom x
      rw [← smap_comp, hq]⟩
  let d : B →ₗ[A] C := (e l rfl).toLinearMap - (e r hre).toLinearMap
  have hz : d.comp (Algebra.linearMap A B) = 0 := by
    apply LinearMap.ext
    intro x
    change e l rfl (algebraMap A B x) - e r hre (algebraMap A B x) = 0
    simp
  have H := exactFromFields d hz (fun K _ _ _ => by
    let g := Spec.map (CommRingCat.ofHom (algebraMap A K))
    let hx := IsPullback.of_hasPullback f g
    let hu := tensorSquare (p ≫ f) K
    let hv := tensorSquare (l ≫ p ≫ f) K
    let P := hx.lift ((tensorLeft A B K ≫ U.isoSpec.inv) ≫ p)
      (tensorRight A B K) (by simpa using hu.w)
    let L := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (e l rfl) (AlgHom.id A K)).toRingHom)
    let R := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (e r hre) (AlgHom.id A K)).toRingHom)
    have hsq : IsPullback L R P P := by
      have h := baseKernel sq hx hu hv
      have hl := tensorLiftMap (p ≫ f) l K
      have hr := tensorLiftMapOfEq (p ≫ f) r (l ≫ p ≫ f) hre K
      dsimp only at h hl hr
      rwa [hl, hr] at h
    have hP : IsPullback P (tensorLeft A B K ≫ U.isoSpec.inv) (pullback.fst f g) p := by
      have hs : P ≫ pullback.snd f g = tensorRight A B K := by simp [P, hx]
      have hu' := hu.flip
      rw [← hs] at hu'
      exact IsPullback.of_right hu' (by simp [P, hx]) hx.flip
    haveI : Flat P := MorphismProperty.of_isPullback hP.flip inferInstance
    haveI : Surjective P := MorphismProperty.of_isPullback hP.flip inferInstance
    haveI : QuasiCompact P := MorphismProperty.of_isPullback hP.flip inferInstance
    intro x
    constructor
    · intro hd
      have eq : L.appTop ((Scheme.ΓSpecIso _).inv x) = R.appTop ((Scheme.ΓSpecIso _).inv x) := by
        have h := sub_eq_zero.mp (by simpa [d, LinearMap.rTensor_sub] using hd)
        change ((smap L).hom x) = ((smap R).hom x)
        rw [smap_spec, smap_spec]
        exact congrArg (fun y => (Scheme.ΓSpecIso _).inv y) h
      obtain ⟨z, hz⟩ := descSection P hsq _ eq
      obtain ⟨k, rfl⟩ := (fieldSections K (pullback.snd f g)).2 z
      refine ⟨1 ⊗ₜ[A] k, ?_⟩
      change P.appTop ((smap (pullback.snd f g)).hom k) = _ at hz
      have hh : P ≫ pullback.snd f g = tensorRight A B K := by simp [P, hx]
      have h : smap (tensorRight A B K) = smap (pullback.snd f g) ≫ P.appTop :=
        hh ▸ smap_comp P (pullback.snd f g)
      rw [tensorRight, smap_spec] at h
      have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) k
      have he := (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (B ⊗[A] K))).inv).1 (hz.symm.trans h'.symm)
      change x = (1 : B) ⊗ₜ[A] k at he
      simpa using he.symm
    · rintro ⟨y, rfl⟩
      have h0 : (d.rTensor K).comp ((Algebra.linearMap A B).rTensor K) = 0 := by
        apply TensorProduct.ext
        ext k
        have hh : d (1 : B) = 0 := by
          simpa using DFunLike.congr_fun hz (1 : A)
        simp [hh]
      exact DFunLike.congr_fun h0 y)
  have hinj : Function.Injective p.appTop.hom := by
    intro x y he
    let a (z : Γ(X, ⊤)) : CommRingCat.of (Polynomial (ULift.{u} ℤ)) ⟶ Γ(X, ⊤) :=
      CommRingCat.ofHom (Polynomial.eval₂RingHom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) z)
    let g (z : Γ(X, ⊤)) := X.toSpecΓ ≫ Spec.map (a z)
    have hg (z : Γ(X, ⊤)) : smap (g z) = a z := by
      simp [g, smap_comp, smap_spec, Scheme.toSpecΓ_appTop]
    have heq : p ≫ g x = p ≫ g y := by
      apply smap_inj
      rw [smap_comp p (g x), smap_comp p (g y), hg, hg]
      ext
      · simp [a]
      · change p.appTop (a x Polynomial.X) = p.appTop (a y Polynomial.X)
        have ha (z : Γ(X, ⊤)) : a z Polynomial.X = z := by
          change Polynomial.eval₂ _ _ Polynomial.X = _
          simp
        simpa only [ha] using he
    have hh := congrArg smap ((cancel_epi p).mp heq)
    rw [hg, hg] at hh
    have he' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) Polynomial.X
    change Polynomial.eval₂ _ x Polynomial.X = Polynomial.eval₂ _ y Polynomial.X at he'
    simpa using he'
  constructor
  · intro x y h
    have hp := pureTensor (R := A) (B := B) A
    have ha : (algebraMap A B) x = algebraMap A B y := by
      change (smap (p ≫ f)).hom x = _
      rw [smap_comp]
      exact congrArg p.appTop.hom h
    have ht := hp (show (Algebra.linearMap A B).rTensor A (x ⊗ₜ[A] 1) =
        (Algebra.linearMap A B).rTensor A (y ⊗ₜ[A] 1) by simp [ha])
    simpa using congrArg (TensorProduct.rid A A) ht
  · intro s
    have hz' : d (p.appTop.hom s) = 0 := by
      change l.appTop.hom (p.appTop.hom s) - r.appTop.hom (p.appTop.hom s) = 0
      rw [sub_eq_zero]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (show p.appTop ≫ l.appTop = p.appTop ≫ r.appTop by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, sq.w])) s
    obtain ⟨a, ha⟩ := (H _).mp hz'
    refine ⟨a, hinj ?_⟩
    change (smap f ≫ p.appTop).hom a = _
    rw [← smap_comp]
    exact ha
end MO324164

open MO324164
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_324164.main := by
  intro A hA X f hf hflat hc hr
  classical
  haveI : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  let cover := X.affineCover.finiteSubcover
  let U := ∐ cover.X
  let p : U ⟶ X := Limits.Sigma.desc cover.f
  haveI : IsAffine U := inferInstance
  haveI : Flat p := inferInstance
  haveI : Surjective p := ⟨fun x => by
    obtain ⟨i, y, hy⟩ := cover.exists_eq x
    refine ⟨Limits.Sigma.ι cover.X i y, ?_⟩
    simpa [p, ← Scheme.Hom.comp_apply] using hy⟩
  haveI : X.IsSeparated := by
    rw [Scheme.isSeparated_iff]
    rw [← terminal.comp_from f]
    infer_instance
  haveI : QuasiCompact p := (quasiCompact_iff_compactSpace p).mpr inferInstance
  let i := (RingEquiv.ofBijective _ (sectionsWithCover f p)).toCommRingCatIso
  exact i.isIso_hom
