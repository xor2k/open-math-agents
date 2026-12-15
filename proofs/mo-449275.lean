import OMAStatements.S_mo_449275
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

namespace OMA_Helpers
open OMA.S_mo_449275 IsLocalRing

-- Unramifiedness controls generators of the maximal ideal and flatness gives going down.
set_option maxHeartbeats 800000 in
lemma regularOfEtale {R S : Type u} [CommRing R] [CommRing S] [IsRegularRing R]
    {f : R →+* S} (hf : f.Etale) : IsRegularRing S := by
  let := f.toAlgebra
  have : Algebra.Etale R S := hf.toAlgebra
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  apply isRegularRing_iff.mpr
  intro q hq
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hm := ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  rw [IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime q),
    ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)] at hm
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hm]
  have h := Ideal.spanFinrank_map_le_of_fg
    (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
    (IsNoetherian.noetherian (maximalIdeal (Localization.AtPrime p)))
  refine le_trans (Nat.cast_le.mpr h) ?_
  rw [(isRegularLocalRing_iff _).mp (isRegularRing_iff.mp ‹IsRegularRing R› p),
    IsLocalization.AtPrime.ringKrullDim_eq_height p,
    IsLocalization.AtPrime.ringKrullDim_eq_height q,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
  exact WithBot.coe_le_coe.mpr le_self_add

lemma regularAtPrime {R S : Type u} [CommRing R] [CommRing S] [IsRegularRing R]
    [Algebra R S] {p : Ideal R} [p.IsPrime] (h : IsLocalization.AtPrime S p) :
    IsRegularLocalRing S :=
  IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) S).toRingEquiv

set_option maxHeartbeats 800000 in
lemma regularStalk {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [Smooth f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth f).mp inferInstance x
  have ht : U = ⊤ := by
    refine top_unique fun y _ => ?_
    have he : y = f x := Subsingleton.elim _ _
    rw [he]
    exact e hx
  subst U
  have : IsRegularRing Γ(Spec (CommRingCat.of K), ⊤) :=
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  obtain ⟨n, g, -, hg⟩ := hs.exists_etale_mvPolynomial
  have := regularOfEtale hg
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  exact regularAtPrime (hV.isLocalization_stalk ⟨x, hx⟩)

lemma crossingsOfUnit {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {a : A} (ha : IsUnit a) : Crossings a := by
  classical
  obtain ⟨s, hc, hs⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  let e := s.equivFin
  refine ⟨inferInstance, s.card, fun i => (e.symm i).val, ∅, ?_, ?_, ?_⟩
  · exact hc
  · change Ideal.span (Set.range (Subtype.val ∘ e.symm)) = _
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    exact hs
  · rw [Finset.prod_empty]
    exact associated_one_iff_isUnit.mpr ha

lemma bottomRamified (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    FiniteTotallyRamified R K ⊥ := by
  let E : SubExt K := ⊥
  have : IsFractionRing R E :=
    IsFractionRing.of_algEquiv
      ((IntermediateField.botEquiv K (AlgebraicClosure K)).symm.restrictScalars R)
  let e := IsIntegralClosure.equiv R R E (integralClosure R E)
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e, t, e t, ht,
    (MulEquiv.irreducible_iff e).mpr ht, ?_⟩
  rw [IntermediateField.finrank_bot, pow_one]
  have h := e.commutes t
  rw [Algebra.algebraMap_self_apply] at h
  rw [h]

set_option maxHeartbeats 800000 in
lemma genericModel {A F : Type u} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] {X : Scheme.{u}} (w : X ⟶ Spec (CommRingCat.of F))
    [Smooth w] {π : A} (hp : Irreducible π) :
    RegularModel (w ≫ Spec.map (CommRingCat.ofHom (algebraMap A F))) π := by
  let a := CommRingCat.ofHom (algebraMap A F)
  have : Flat (Spec.map a) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat F (nonZeroDivisors A)))
  refine ⟨inferInstance, fun x => ?_⟩
  have := regularStalk w x
  apply crossingsOfUnit
  have eq : StructureSheaf.toStalk A ((Spec.map a) (w x)) ≫
      (Spec.map a).stalkMap (w x) = a ≫ StructureSheaf.toStalk F (w x) :=
    stalkMap_toStalk a (w x)
  have hu : IsUnit ((a ≫ StructureSheaf.toStalk F (w x)).hom π) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr
      hp.ne_zero)).map (StructureSheaf.toStalk F (w x)).hom
  rw [← eq] at hu
  rw [Scheme.Hom.stalkMap_comp]
  exact hu.map (w.stalkMap x).hom

-- Use the base change itself as the model. Its special fiber is empty.
set_option maxHeartbeats 1000000 in
lemma hasModel (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {V : Scheme.{u}}
    (v : V ⟶ Spec (CommRingCat.of K)) [Smooth v]
    (E : SubExt K) (h : FiniteTotallyRamified R K E) : HasModel R v E := by
  obtain ⟨hfin, hd, t, π, ht, hp, _⟩ := h
  let A := integralClosure R E
  let i := Spec.map (CommRingCat.ofHom (algebraMap A E))
  let j := Spec.map (CommRingCat.ofHom (algebraMap K E))
  let w := pullback.snd v j
  have : IsFractionRing A E := integralClosure.isFractionRing_of_finite_extension K E
  have : Epi (CommRingCat.ofHom (algebraMap A E)) :=
    IsLocalization.epi (nonZeroDivisors A) E
  have : Mono i := by
    change Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A E)).op)
    infer_instance
  have sq : IsPullback (𝟙 _) w (w ≫ i) i :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  exact ⟨_, w ≫ i, π, hp, genericModel w hp, sq.isoPullback.symm, sq.isoPullback_inv_snd⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_449275.main := by
  intro R K _ _ _ _ _ _ _ V v hv
  have h := bottomRamified R K
  have m := hasModel R K v ⊥ h
  exact ⟨⟨⊥, h, m⟩, fun L _ => ⟨⊥, bot_le, h, m⟩⟩
