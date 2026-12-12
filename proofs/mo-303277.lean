import OMAStatements.S_mo_303277
open CategoryTheory AlgebraicGeometry OMA.S_mo_303277
open scoped nonZeroDivisors TensorProduct
noncomputable section
namespace Curve
lemma pb {X Y Z : Scheme} (f : X ⟶ Y) (g : Z ⟶ Y) [LocallyOfFiniteType f] :
    LocallyOfFiniteType (Limits.pullback.snd f g) := by infer_instance
lemma fiberNoeth {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) :
    IsLocallyNoetherian (f.fiber y) := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) := pb f _
  exact LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
end Curve
namespace Curve
section
variable {A L : Type} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L]
lemma prodEquiv {M N : Submodule A L} (e : M ≃ₗ[A] N) (P : Submodule A L) :
    Nonempty (↥(M * P) ≃ₗ[A] ↥(N * P)) := by
  have : IsDomain A := (IsFractionRing.injective A L).isDomain _
  obtain ⟨c,hc,h⟩ : ∃ c : L, c ≠ 0 ∧ ∀ x : M, (e x).val = c * x.val := by
    by_cases h : ∀ x : M, x = 0
    · exact ⟨1, one_ne_zero, fun x => by rw [h x]; simp⟩
    push Not at h
    obtain ⟨x,hx⟩ := h
    have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    refine ⟨(e x).val / x.val, div_ne_zero (fun h => hx (e.map_eq_zero_iff.mp (Subtype.ext h))) hx', ?_⟩
    intro y
    obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective A (y.val / x.val)
    have hb' : algebraMap A L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have he : a • x = b • y := by
      apply Subtype.ext
      change a • x.val = b • y.val
      rw [Algebra.smul_def, Algebra.smul_def, (div_eq_div_iff hb' hx').mp hab, mul_comm]
    have he' := congrArg (fun z : M => (e z).val) he
    simp only [map_smul, Submodule.coe_smul, Algebra.smul_def] at he'
    rw [div_mul_eq_mul_div, eq_div_iff hx']
    apply mul_left_cancel₀ hb'
    rw [← mul_assoc, ← he', mul_assoc, mul_comm (e x).val, ← mul_assoc,
      (div_eq_div_iff hb' hx').mp hab]
    ring
  let f := (LinearMap.mulLeft A c).comp (M * P).subtype
  have hr : f.range = N * P := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change c * x.val ∈ N * P
      refine Submodule.mul_induction_on (C := fun z => c * z ∈ N * P) x.property ?_ ?_
      · intro m hm p hp
        rw [← mul_assoc, ← show (e ⟨m,hm⟩).val = c * m from h _]
        exact Submodule.mul_mem_mul (e _).property hp
      · intro x y hx hy
        rw [mul_add]
        exact add_mem hx hy
    · apply Submodule.mul_le.mpr
      intro n hn p hp
      obtain ⟨x,hx⟩ := e.surjective ⟨n,hn⟩
      refine ⟨⟨x.val * p, Submodule.mul_mem_mul x.property hp⟩, ?_⟩
      change c * (x.val * p) = n * p
      rw [← mul_assoc, ← h, hx]
  exact ⟨(LinearEquiv.ofInjective f (fun _ _ he => Subtype.ext (mul_left_cancel₀ hc he))).trans
    (LinearEquiv.ofEq _ _ hr)⟩
end
end Curve
namespace Curve
lemma baseEquiv (R A K L : Type) [CommRing R] [CommRing A] [IsDedekindDomain R] [Algebra R A]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra A L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L] [IsFractionRing A L]
    (J : Submodule R K) (hj : (1 : K) ∈ J) :
    Nonempty ((A ⊗[R] J) ≃ₗ[A] extendBase R A K L J) := by
  have : IsDomain A := (IsFractionRing.injective A L).isDomain _
  have hinj : Function.Injective (algebraMap R A) := by
    apply Function.Injective.of_comp (f := algebraMap A L)
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq R A L, IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let u : J := ⟨1,hj⟩
  let g := (IsScalarTower.toAlgHom R K L).toLinearMap.comp J.subtype
  let f := LinearMap.liftBaseChange A g
  have hr : f.range = extendBase R A K L J := by
    rw [show f = _ from rfl, LinearMap.range_liftBaseChange]
    unfold extendBase
    congr 1
    ext x
    exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,h⟩, fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    have H : ∃ r : R, r ≠ 0 ∧ ∃ a : A, algebraMap R A r • t = a ⊗ₜ[R] u := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨1,one_ne_zero,0,by simp⟩
      | tmul a x =>
        obtain ⟨s,r,hr,he⟩ := IsFractionRing.div_surjective R x.val
        have hx : r • x = s • u := by
          apply Subtype.ext
          change r • x.val = s • (1 : K)
          rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm,
            ← (div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr)).mp he]
        refine ⟨r, nonZeroDivisors.ne_zero hr, s • a, ?_⟩
        rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def r a,
          TensorProduct.smul_tmul, hx, ← TensorProduct.smul_tmul]
      | add x y hx hy =>
        obtain ⟨r,hr,a,ha⟩ := hx
        obtain ⟨s,hs,b,hb⟩ := hy
        refine ⟨s*r,mul_ne_zero hs hr,algebraMap R A s * a + algebraMap R A r * b,?_⟩
        rw [map_mul, smul_add, mul_smul, ha, mul_comm, mul_smul, hb,
          TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        rfl
    obtain ⟨r,hr,a,ha⟩ := H
    have h := congrArg f ha
    rw [map_smul, ht, smul_zero, LinearMap.liftBaseChange_tmul] at h
    change 0 = a • algebraMap K L 1 at h
    rw [map_one, Algebra.smul_def, mul_one] at h
    rw [IsFractionRing.to_map_eq_zero_iff.mp h.symm, TensorProduct.zero_tmul] at ha
    exact (smul_eq_zero.mp ha).resolve_left (fun h => hr (hinj (h.trans (map_zero _).symm)))
  exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)⟩
end Curve
namespace Curve
section
variable {R A K L : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L]
omit [Algebra R A] in
lemma mulExt {M N : Submodule A L} {J : Submodule R K}
    (h : ∀ x ∈ M, ∀ y ∈ J, x * algebraMap K L y ∈ N) :
    M * extendBase R A K L J ≤ N := by
  apply Submodule.mul_le.mpr
  intro x hx z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,hy,rfl⟩ := hz
    exact h x hx y hy
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a z _ ih => rw [mul_smul_comm]; exact N.smul_mem a ih

variable [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]
lemma extInv {J D : Submodule R K} (h : J * D = 1) :
    extendBase R A K L J * extendBase R A K L D = 1 := by
  apply le_antisymm
  · apply mulExt
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨w,hw,rfl⟩ := hz
      have hh := Submodule.mul_mem_mul hw hy
      rw [h] at hh
      obtain ⟨r,hr⟩ := Submodule.mem_one.mp hh
      rw [← map_mul, ← hr, ← IsScalarTower.algebraMap_apply R K L,
        IsScalarTower.algebraMap_apply R A L]
      exact Submodule.mem_one.mpr ⟨_,rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul a z _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ih
  · apply Submodule.one_le.mpr
    have hh : (1 : K) ∈ J * D := Submodule.one_le.mp h.ge
    rw [← map_one (algebraMap K L)]
    refine Submodule.mul_induction_on (C := fun z => algebraMap K L z ∈
      extendBase R A K L J * extendBase R A K L D) hh ?_ ?_
    · intro x hx y hy
      rw [map_mul]
      exact Submodule.mul_mem_mul (Submodule.subset_span ⟨x,hx,rfl⟩)
        (Submodule.subset_span ⟨y,hy,rfl⟩)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
end
end Curve
theorem OMA.solution : type_of% @OMA.S_mo_303277.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X R f _ h
    have hq : LocallyQuasiFinite f := by
      apply locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      intro y
      have := Curve.fiberNoeth f y
      have := IsLocallyArtinian.of_topologicalKrullDim_le_zero (h y)
      exact isDiscrete_iff_discreteTopology.mpr (f.fiberHomeo y).discreteTopology
    have := IsFinite.of_isProper_of_locallyQuasiFinite f
    have : IsAffine X := isAffine_of_isAffineHom f
    refine ⟨_, Spec.preimage (X.isoSpec.inv ≫ f), X.isoSpec, ?_, by simp⟩
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    infer_instance
  · intro R A K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    let C := codifferent R A K L
    let i := Algebra.linearMap R K
    let j := (IsScalarTower.toAlgHom R A L).toLinearMap
    have hi : Function.Injective i := IsFractionRing.injective R K
    have b : IsBaseChange K j := Algebra.IsAlgebraic.isBaseChange_of_isFractionRing R A K L
    let T := (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
    let F (x : C) := ((T x.val).restrictScalars R).comp j
    have hf (x : C) (a : A) : F x a ∈ LinearMap.range i :=
      Submodule.mem_traceDual.mp x.property _ (Submodule.mem_one.mpr ⟨a,rfl⟩)
    let g (x : C) := LinearMap.codRestrictOfInjective (F x) i hi (hf x)
    have hg (x : C) (a : A) : i (g x a) = T x.val (j a) :=
      LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ _
    let u : C →ₗ[R] (A →ₗ[R] R) :=
      { toFun := g
        map_add' := by
          intro x y
          ext a
          apply hi
          simp only [LinearMap.add_apply, map_add, hg, Submodule.coe_add]
        map_smul' := by
          intro r x
          ext a
          apply hi
          simp only [RingHom.id_apply, LinearMap.smul_apply, map_smul, hg]
          change T (r • x.val) (j a) = _
          rw [← IsScalarTower.algebraMap_smul K r, map_smul, LinearMap.smul_apply,
            IsScalarTower.algebraMap_smul] }
    have hu : Function.Bijective u := by
      constructor
      · intro x y e
        apply Subtype.ext
        apply T.injective
        apply b.algHom_ext
        intro a
        rw [← hg, ← hg]
        exact congrArg (fun f : A →ₗ[R] R => i (f a)) e
      · intro f
        obtain ⟨x,hx⟩ := T.surjective (b.lift (i.comp f))
        have hc : x ∈ C := by
          apply Submodule.mem_traceDual.mpr
          intro z hz
          obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hz
          exact ⟨f a, show i (f a) = T x (j a) by rw [hx, b.lift_eq]; rfl⟩
        refine ⟨⟨x,hc⟩, ?_⟩
        ext a
        apply hi
        change i (g ⟨x,hc⟩ a) = _
        rw [hg, hx, b.lift_eq]
        rfl
    constructor
    · let B := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)
      let p : B ≃ₗ[R] A :=
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => (Algebra.smul_def r (show A from x)).symm }
      let q : (A →ₗ[R] R) ≃ₗ[R] (B →ₗ[R] R) := p.symm.arrowCongr (LinearEquiv.refl R R)
      refine ⟨LinearEquiv.ofBijective
        ({ toFun := fun x => q (u x), map_add' := by intros; rw [map_add, map_add]; rfl,
           map_smul' := ?_ } : C →ₗ[A] dualModule R A (ModuleCat.of R R)) (q.bijective.comp hu)⟩
      intro a x
      apply LinearMap.ext
      intro z
      change g (a • x) (p z) = g x (p z * a)
      apply hi
      rw [hg, hg]
      change Algebra.trace K L ((a • x.val) * algebraMap A L (p z)) =
        Algebra.trace K L (x.val * algebraMap A L (p z * a))
      rw [Algebra.smul_def, map_mul (algebraMap A L)]
      congr 1
      ring
    · have : Module.Finite R C := Module.Finite.of_injective u hu.1
      have : Module.Finite A C := Module.Finite.of_restrictScalars_finite R A C
      refine ⟨⟨C, FractionalIdeal.isFractional_of_fg (Module.Finite.iff_fg.mp this)⟩, rfl, ?_⟩
      have hc : (1 : L) ∈ C := by
        apply Submodule.mem_traceDual.mpr
        intro z hz
        obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hz
        change Algebra.trace K L (1 * algebraMap A L a) ∈ _
        rw [one_mul]
        exact IsIntegrallyClosed.algebraMap_eq_of_integral
          (Algebra.isIntegral_trace (L := K) ((Algebra.IsIntegral.isIntegral (R := R) a).map (IsScalarTower.toAlgHom R A L)))
      intro he
      have h0 : C = ⊥ :=
        (congrArg (fun I : FractionalIdeal A⁰ L => (I : Submodule A L)) he).trans FractionalIdeal.coe_zero
      simp [h0] at hc
  · intro R A _ _ _
    exact ⟨(Adjunction.rightAdjointUniq
      ((ModuleCat.restrictCoextendScalarsAdj (algebraMap ℤ A)).ofNatIsoLeft
        (ModuleCat.restrictScalarsComp' (algebraMap ℤ R) (algebraMap R A)
          (algebraMap ℤ A) (Subsingleton.elim _ _)))
      ((ModuleCat.restrictCoextendScalarsAdj (algebraMap R A)).comp
        (ModuleCat.restrictCoextendScalarsAdj (algebraMap ℤ R)))).app (ModuleCat.of ℤ ℤ)⟩
  · intro R A K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D J E
    have hj : J = Submodule.traceDual ℤ ℚ (1 : Submodule R K) := by
      unfold J D
      rw [coeIdeal_differentIdeal ℤ ℚ K R, inv_inv, FractionalIdeal.coe_dual_one]
    have hd : D ≠ 0 := by
      unfold D
      rw [coeIdeal_differentIdeal ℤ ℚ K R]
      exact inv_ne_zero (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    have hprod : J * (D : Submodule R K) = 1 := by
      unfold J
      rw [← FractionalIdeal.coe_mul, inv_mul_cancel₀ hd, FractionalIdeal.coe_one]
    let P := extendBase R A K L (D : Submodule R K)
    have hEP : E * P = 1 := Curve.extInv hprod
    have h1 : (1 : K) ∈ J := by
      rw [hj]
      exact Submodule.one_le.mp Submodule.one_le_traceDual_one
    have tr (x z : L) (y : K) :
        Algebra.trace K L (x * algebraMap K L y * z) = Algebra.trace K L (x*z) * y := by
      rw [show x * algebraMap K L y * z = y • (x*z) by rw [Algebra.smul_def]; ring,
        map_smul, smul_eq_mul, mul_comm]
    have hEq : codifferent ℤ A ℚ L = codifferent R A K L * E := by
      apply le_antisymm
      · have hle : codifferent ℤ A ℚ L * P ≤ codifferent R A K L := by
          apply Curve.mulExt
          intro x hx y hy
          apply Submodule.mem_traceDual.mpr
          intro z hz
          have ht : Algebra.trace K L (x*z) ∈ J := by
            rw [hj]
            apply Submodule.mem_traceDual.mpr
            intro w hw
            obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hw
            change Algebra.trace ℚ K (Algebra.trace K L (x*z) * algebraMap R K r) ∈ _
            rw [← tr, Algebra.trace_trace, ← IsScalarTower.algebraMap_apply R K L,
              IsScalarTower.algebraMap_apply R A L, mul_assoc]
            apply Submodule.mem_traceDual.mp hx
            rw [← Algebra.smul_def]
            exact Submodule.smul_mem _ _ hz
          change Algebra.trace K L (x * algebraMap K L y * z) ∈ _
          rw [tr]
          have hm := Submodule.mul_mem_mul ht hy
          rw [hprod] at hm
          exact Submodule.mem_one.mp hm
        calc
          _ = codifferent ℤ A ℚ L * P * E := by rw [mul_assoc, mul_comm P, hEP, mul_one]
          _ ≤ _ := Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hle hx) hy
      · apply Curve.mulExt
        intro x hx y hy
        apply Submodule.mem_traceDual.mpr
        intro z hz
        change Algebra.trace ℚ L (x * algebraMap K L y * z) ∈ _
        rw [← Algebra.trace_trace (S := K), tr, mul_comm]
        rw [hj] at hy
        exact Submodule.mem_traceDual.mp hy _ (Submodule.mem_one.mpr (Submodule.mem_traceDual.mp hx z hz))
    refine ⟨hEq, ?_⟩
    intro hfrac
    obtain ⟨e⟩ := Curve.baseEquiv R A K L J h1
    refine ⟨hEP, ⟨e⟩, ?_⟩
    rw [hEq]
    have ho : (Algebra.linearMap A L).range = 1 := by
      ext x
      exact Submodule.mem_one.symm
    let u : A ≃ₗ[A] ↥(1 : Submodule A L) :=
      (LinearEquiv.ofInjective (Algebra.linearMap A L) (IsFractionRing.injective A L)).trans
        (LinearEquiv.ofEq _ _ ho)
    constructor
    · rintro ⟨v⟩
      have hh := Curve.prodEquiv (v.trans e) P
      rw [mul_assoc, hEP, mul_one] at hh
      exact ⟨hh.some.trans u.symm⟩
    · rintro ⟨v⟩
      have hh := Curve.prodEquiv (v.trans u) E
      rw [one_mul] at hh
      exact ⟨hh.some.trans e.symm⟩
