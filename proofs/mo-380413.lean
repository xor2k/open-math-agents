import OMAStatements.S_mo_380413
import Mathlib
open OMA.S_mo_380413
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open CategoryTheory.Limits

private noncomputable def counterFields : ℕ → Σ K : Type, Field K
  | 0 => ⟨ℝ, inferInstance⟩
  | n + 1 =>
    let K := counterFields n
    letI : Field K.1 := K.2
    ⟨FractionRing (PowerSeries K.1), inferInstance⟩

private def KAt (n : ℕ) : Type := (counterFields n).1

private noncomputable instance (n : ℕ) : Field (KAt n) := (counterFields n).2

private abbrev RAt (n : ℕ) : Type := PowerSeries (KAt n)

private noncomputable def realToK : ∀ n : ℕ, ℝ →+* KAt n
  | 0 => RingHom.id ℝ
  | n + 1 => ((algebraMap (RAt n) (FractionRing (RAt n))).comp PowerSeries.C).comp
      (realToK n)

private noncomputable instance (n : ℕ) : CharZero (RAt n) :=
  ((PowerSeries.C.comp (realToK n)).charZero_iff
    (PowerSeries.C.comp (realToK n)).injective).mp inferInstance

private noncomputable def specFiberId (A : Scheme) (x : A) :
    (𝟙 A : A ⟶ A).fiber x ≅ Spec (A.residueField x) := by
  unfold Scheme.Hom.fiber
  exact asIso (pullback.snd _ _)

private lemma birational_nonempty {Y A : Scheme} (h : Scheme.Birational Y A)
    (a : A) : Nonempty Y := by
  unfold Scheme.Birational at h
  obtain ⟨e⟩ := h
  let : Nonempty A := ⟨a⟩
  obtain ⟨x, hx⟩ := e.dense_target.nonempty
  exact ⟨e.source.ι (e.iso.inv ⟨x, hx⟩)⟩

private noncomputable def specResidueEquiv (R : CommRingCat.{0}) (x : PrimeSpectrum R) :
    ResidueField (Localization.AtPrime x.asIdeal) ≃+* (Spec R).residueField x := by
  letI : IsLocalRing ((Spec R).presheaf.stalk x) :=
    (Spec R).toLocallyRingedSpace.isLocalRing x
  letI : Algebra R ((structurePresheafInCommRingCat R).stalk x) :=
    StructureSheaf.stalkAlgebra R x
  let e := (StructureSheaf.stalkIso R x).toRingEquiv
  change ResidueField (Localization.AtPrime x.asIdeal) ≃+* _
  exact ResidueField.mapEquiv e

private noncomputable def specialPower (K : Type) [Field K] :
    ((Spec (CommRingCat.of (PowerSeries K))).residueField
      (closedPoint (PowerSeries K))) ≃+* K := by
  let R := PowerSeries K
  let x := closedPoint R
  letI : IsLocalHom (PowerSeries.constantCoeff (R := K)) :=
    ⟨fun a ha => PowerSeries.isUnit_iff_constantCoeff.mpr ha⟩
  let e : ResidueField R →+* K := ResidueField.lift PowerSeries.constantCoeff
  have he (k : K) : e (residue R (PowerSeries.C k)) = k := by
    change (e.comp (residue R)) (PowerSeries.C k) = k
    rw [ResidueField.lift_comp_residue, PowerSeries.constantCoeff_C]
  let e₁ : R ≃ₐ[R] Localization.AtPrime x.asIdeal :=
    IsLocalization.atUnits R x.asIdeal.primeCompl (by
      intro r hr
      change r ∉ maximalIdeal R at hr
      exact not_not.mp hr)
  exact (specResidueEquiv (CommRingCat.of R) x).symm.trans
    ((ResidueField.mapEquiv e₁.toRingEquiv).symm.trans
      (RingEquiv.ofBijective e ⟨e.injective, fun k => ⟨_, he k⟩⟩))

private noncomputable def genericPower (R : Type) [CommRing R] [IsDomain R] :
    ((Spec (CommRingCat.of R)).residueField
      (genericPoint (Spec (CommRingCat.of R)))) ≃+* FractionRing R := by
  let z : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hz : IsGenericPoint z Set.univ := by
    change closure {z} = Set.univ
    rw [PrimeSpectrum.closure_singleton, show z.asIdeal = ⊥ from rfl,
      PrimeSpectrum.zeroLocus_bot]
  have h : genericPoint (Spec (CommRingCat.of R)) = z :=
    (genericPoint_spec _).eq hz
  rw [h]
  letI : IsLocalization z.asIdeal.primeCompl (FractionRing R) := by
    change IsLocalization (⊥ : Ideal R).primeCompl (FractionRing R)
    rw [Ideal.primeCompl_bot]
    infer_instance
  let e₁ := IsLocalization.algEquiv z.asIdeal.primeCompl (FractionRing R)
    (Localization.AtPrime z.asIdeal)
  letI : IsLocalHom (RingHom.id (FractionRing R)) := ⟨fun _ h => h⟩
  let e : ResidueField (FractionRing R) →+* FractionRing R :=
    ResidueField.lift (RingHom.id _)
  have he (a : FractionRing R) : e (residue _ a) = a := by
    change (e.comp (residue _)) a = a
    rw [ResidueField.lift_comp_residue]
    rfl
  exact (specResidueEquiv (CommRingCat.of R) z).symm.trans
    ((ResidueField.mapEquiv e₁.toRingEquiv).symm.trans
      (RingEquiv.ofBijective e ⟨e.injective, fun a => ⟨_, he a⟩⟩))

private lemma impossibleSmooth {R : Type} [CommRing R] (j : ℝ →+* R)
    {Y : Scheme} (p : Y ⟶ Spec (CommRingCat.of R))
    (h : IsSmoothOverQ Y) (y : Y) : False := by
  obtain ⟨s, hs⟩ := h
  let c := Y.affineCover
  let i := c.idx y
  let A := c.X i
  let g : A ⟶ Y := c.f i
  obtain ⟨a, ha⟩ := c.covers y
  let : IsAffine A := by
    dsimp [A, c]
    infer_instance
  let : IsOpenImmersion g := by
    dsimp [g, c]
    infer_instance
  have hf : LocallyOfFiniteType (g ≫ s) := by
    infer_instance
  have ht : (g ≫ s).appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp hf
  let B := A.presheaf.obj (Opposite.op ⊤)
  let q : ℚ →+* B :=
    ((g ≫ s).appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom
  have hq : q.FiniteType :=
    ht.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv).2)
  let := q.toAlgebra
  have hB : Algebra.FiniteType ℚ B := by
    apply RingHom.finiteType_algebraMap.mp
    rwa [RingHom.algebraMap_toAlgebra]
  obtain ⟨m, v, hv⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hB
  let encode : MvPolynomial (Fin m) ℚ → ((Fin m →₀ ℕ) →₀ ℚ) :=
    fun p => Finsupp.onFinset p.support (fun d => MvPolynomial.coeff d p)
      (fun _ hd => MvPolynomial.mem_support_iff.mpr hd)
  have he : Function.Injective encode := by
    intro p₁ p₂ hp
    apply MvPolynomial.ext
    intro d
    simpa [encode, Finsupp.onFinset_apply] using
      congrArg (fun c : (Fin m →₀ ℕ) →₀ ℚ => c d) hp
  let : Countable (MvPolynomial (Fin m) ℚ) := he.countable
  let : Countable B := hv.countable
  let b : PrimeSpectrum B := A.isoSpec.hom a
  let : Nontrivial B := by
    rcases subsingleton_or_nontrivial B with h | h
    · exact False.elim (b.isPrime.ne_top (Subsingleton.elim _ _))
    · exact h
  let r : ℝ →+* B :=
    (g ≫ p).appTop.hom.comp ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.comp j)
  exact (not_countable (α := ℝ)) r.injective.countable

private noncomputable abbrev XAt (n : ℕ) : Scheme := Spec (CommRingCat.of (RAt n))

private noncomputable abbrev fAt (n : ℕ) : XAt n ⟶ Spec (CommRingCat.of (RAt n)) := 𝟙 _

private lemma connect (n : ℕ) :
    Nonempty (genericFiber (RAt n) (fAt n) ≅
      specialFiber (RAt n.succ) (fAt n.succ)) := by
  let u := specFiberId (XAt n) (genericPoint (XAt n))
  let v := specFiberId (XAt n.succ) (closedPoint (RAt n.succ))
  let e := (genericPower (RAt n)).trans (specialPower (KAt n.succ)).symm
  exact ⟨u.trans ((Scheme.Spec.mapIso e.symm.toCommRingCatIso.op).trans v.symm)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380413.main) := by
  intro h
  obtain ⟨n, hn⟩ := h RAt XAt fAt (fun n => ⟨inferInstance, inferInstance⟩) connect
  obtain ⟨Y, π, hπ, _⟩ := hn n le_rfl
  obtain ⟨y⟩ := birational_nonempty hπ.2.1 (closedPoint (RAt n))
  exact impossibleSmooth (PowerSeries.C.comp (realToK n)) π hπ.2.2 y
