import OMAStatements.S_mo_503569
import Mathlib

open IntermediateField

namespace OMA.Mo503569

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private lemma map_adjoin_singleton {L : Type*} [Field L] [Algebra k L]
    (f : K →ₐ[k] L) (x : K) :
    (k⟮x⟯).map f = k⟮f x⟯ := by
  rw [adjoin_map, Set.image_singleton]

private lemma isAlgebraic_adjoin_image (x : K) [Algebra.IsAlgebraic k⟮x⟯ K]
    (g : K ≃ₐ[k] K) : Algebra.IsAlgebraic k⟮g x⟯ K := by
  exact map_adjoin_singleton g.toAlgHom x ▸ (Algebra.isAlgebraic_ringHom_iff_of_comp_eq
    ((k⟮x⟯).equivMap g.toAlgHom) g rfl).2 inferInstance

private lemma relfinrank_sup_adjoin_ne_zero (A : IntermediateField k K)
    [Algebra.IsAlgebraic A K] (S : Set K) [Finite S] :
    A.relfinrank (A ⊔ adjoin k S) ≠ 0 := by
  have he : extendScalars (le_sup_left : A ≤ A ⊔ adjoin k S) = adjoin A S := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  rw [relfinrank_eq_finrank_of_le le_sup_left, he]
  let : FiniteDimensional A (adjoin A S) :=
    finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  exact Module.finrank_pos.ne'

/-- The parity of the exponent of two in a finite relative degree. -/
private noncomputable def degreeParity (A B : IntermediateField k K) : ZMod 2 :=
  ((A.relfinrank B).factorization 2 : ZMod 2)

private lemma degreeParity_tower {A B D : IntermediateField k K} (hAB : A ≤ B)
    (hBD : B ≤ D) (hAD : A.relfinrank D ≠ 0) :
    degreeParity A B + degreeParity B D = degreeParity A D := by
  have h := relfinrank_mul_relfinrank hAB hBD
  have hne : A.relfinrank B * B.relfinrank D ≠ 0 := h ▸ hAD
  rw [degreeParity, degreeParity, degreeParity, ← h,
    Nat.factorization_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    Finsupp.add_apply, Nat.cast_add]

/-- The difference between the degree parities measured in a common overfield. -/
private noncomputable def relativeParity (A B : IntermediateField k K) : ZMod 2 :=
  degreeParity B (A ⊔ B) - degreeParity A (A ⊔ B)

private lemma relativeParity_eq {A B D : IntermediateField k K} (ha : A ≤ D) (hb : B ≤ D)
    (hna : A.relfinrank D ≠ 0) (hnb : B.relfinrank D ≠ 0) :
    relativeParity A B = degreeParity B D - degreeParity A D := by
  rw [relativeParity, ← degreeParity_tower le_sup_left (sup_le ha hb) hna,
    ← degreeParity_tower le_sup_right (sup_le ha hb) hnb]
  abel

/-- Computing all three differences in a single compositum makes them telescope. -/
private lemma relativeParity_trans (x y z : K) [Algebra.IsAlgebraic k⟮x⟯ K]
    [Algebra.IsAlgebraic k⟮y⟯ K] [Algebra.IsAlgebraic k⟮z⟯ K] :
    relativeParity k⟮x⟯ k⟮y⟯ + relativeParity k⟮y⟯ k⟮z⟯ =
      relativeParity k⟮x⟯ k⟮z⟯ := by
  let D := k⟮x⟯ ⊔ k⟮y⟯ ⊔ k⟮z⟯
  have hx : k⟮x⟯ ≤ D := le_sup_left.trans le_sup_left
  have hy : k⟮y⟯ ≤ D := le_sup_right.trans le_sup_left
  have hz : k⟮z⟯ ≤ D := le_sup_right
  have hfinite (a b c : K) [Algebra.IsAlgebraic k⟮a⟯ K] :
      (k⟮a⟯).relfinrank (k⟮a⟯ ⊔ k⟮b⟯ ⊔ k⟮c⟯) ≠ 0 := by
    simpa only [← Set.singleton_union, adjoin_union, sup_assoc] using
      relfinrank_sup_adjoin_ne_zero k⟮a⟯ ({b, c} : Set K)
  have hnx : (k⟮x⟯).relfinrank D ≠ 0 := hfinite x y z
  have hny : (k⟮y⟯).relfinrank D ≠ 0 := by
    change (k⟮y⟯).relfinrank (k⟮x⟯ ⊔ k⟮y⟯ ⊔ k⟮z⟯) ≠ 0
    rw [sup_comm k⟮x⟯ k⟮y⟯]
    exact hfinite y x z
  have hnz : (k⟮z⟯).relfinrank D ≠ 0 := by
    change (k⟮z⟯).relfinrank (k⟮x⟯ ⊔ k⟮y⟯ ⊔ k⟮z⟯) ≠ 0
    rw [sup_comm _ k⟮z⟯, ← sup_assoc]
    exact hfinite z x y
  rw [relativeParity_eq hx hy hnx hny, relativeParity_eq hy hz hny hnz,
    relativeParity_eq hx hz hnx hnz]
  abel

private lemma relativeParity_map (A B : IntermediateField k K) (f : K →ₐ[k] K) :
    relativeParity (A.map f) (B.map f) = relativeParity A B := by
  simp only [relativeParity, degreeParity, ← IntermediateField.map_sup, relfinrank_map_map]

private noncomputable def degreeCharacter (t : K) [Algebra.IsAlgebraic k⟮t⟯ K] :
    (K ≃ₐ[k] K) →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (relativeParity k⟮t⟯ k⟮g t⟯)
  map_one' := by
    change Multiplicative.ofAdd (relativeParity k⟮t⟯ k⟮t⟯) = _
    simp [relativeParity]
  map_mul' g h := by
    let := isAlgebraic_adjoin_image t g
    let := isAlgebraic_adjoin_image t (g * h)
    apply Multiplicative.toAdd.injective
    change relativeParity k⟮t⟯ k⟮g (h t)⟯ =
      relativeParity k⟮t⟯ k⟮g t⟯ + relativeParity k⟮t⟯ k⟮h t⟯
    have hm : relativeParity k⟮g t⟯ k⟮g (h t)⟯ =
        relativeParity k⟮t⟯ k⟮h t⟯ := by
      simpa only [map_adjoin_singleton, AlgEquiv.coe_toAlgHom] using
        relativeParity_map k⟮t⟯ k⟮h t⟯ g.toAlgHom
    rw [← hm]
    exact (relativeParity_trans t (g t) ((g * h) t)).symm

private lemma finrank_adjoin_X_sq (k : Type*) [Field k] :
    Module.finrank k⟮(RatFunc.X : RatFunc k) ^ 2⟯ (RatFunc k) = 2 := by
  rw [RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

private theorem counterexample (k : Type*) [Field k] :
    ¬ Algebra.IsAlgebraic k (AlgebraicClosure (RatFunc k)) ∧
      ∃ H : Subgroup (AlgebraicClosure (RatFunc k) ≃ₐ[k] AlgebraicClosure (RatFunc k)),
        H.FiniteIndex ∧ H ≠ ⊤ := by
  let F := RatFunc k
  let L := AlgebraicClosure F
  let x : F := RatFunc.X
  let i := IsScalarTower.toAlgHom k F L
  let t := i x
  have hx : Transcendental k x := RatFunc.transcendental_X
  have ht : Transcendental k t := (transcendental_algebraMap_iff i.injective).2 hx
  refine ⟨fun h => ht (h.isAlgebraic t), ?_⟩

  let e := RatFunc.algEquivOfTranscendental (x ^ 2) (hx.pow (by decide))
  let j : F →ₐ[k] F := (k⟮x ^ 2⟯).val.comp e.toAlgHom
  have hj : j x = x ^ 2 := RatFunc.algEquivOfTranscendental_X _ _
  have hdim : Module.finrank k⟮x ^ 2⟯ F = 2 := finrank_adjoin_X_sq k
  let : FiniteDimensional k⟮x ^ 2⟯ F := Module.finite_of_finrank_pos (by rw [hdim]; decide)
  let : Algebra.IsAlgebraic k⟮x ^ 2⟯ F := Algebra.IsAlgebraic.of_finite _ _
  have hji : j.toRingHom.IsIntegral :=
    RingHom.IsIntegral.trans e.toRingHom (algebraMap k⟮x ^ 2⟯ F)
      (e.toRingHom.isIntegral_of_surjective e.surjective)
      (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral k⟮x ^ 2⟯ F))
  have hii : i.toRingHom.IsIntegral := algebraMap_isIntegral_iff.mpr
    (inferInstance : Algebra.IsIntegral F L)
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (M := L) (E := L) (i.comp j)
  have hcomp : f.comp i = i.comp j := hf
  -- The image of the extended embedding is algebraically closed, and the target
  -- is integral over this image because it is already integral over the image of the rational field.
  have hfi : f.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top i.toRingHom f.toRingHom
    change (f.comp i).toRingHom.IsIntegral
    rw [hcomp]
    exact RingHom.IsIntegral.trans j.toRingHom i.toRingHom hji hii
  let g := AlgEquiv.ofBijective f (IsAlgClosed.ringHom_bijective_of_isIntegral f.toRingHom hfi)
  have hg : g t = t ^ 2 := by
    change (f.comp i) x = _
    rw [hcomp, AlgHom.comp_apply, hj, map_pow]

  have hA : (⊤ : IntermediateField k F).map i = k⟮t⟯ := by
    rw [← RatFunc.adjoin_X (K := k)]
    exact map_adjoin_singleton i x
  have hB : (k⟮x ^ 2⟯).map i = k⟮t ^ 2⟯ := by
    rw [map_adjoin_singleton, map_pow]
  have hdeg : (k⟮t ^ 2⟯).relfinrank k⟮t⟯ = 2 := by
    rw [← hA, ← hB, relfinrank_map_map, relfinrank_top_right]
    exact hdim
  have hAlg : Algebra.IsAlgebraic i.fieldRange L :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq i.equivFieldRange (RingHom.id L)
      i.equivFieldRange.injective Function.surjective_id rfl
  let : Algebra.IsAlgebraic k⟮t⟯ L := i.fieldRange_eq_map.trans hA ▸ hAlg
  let c := degreeCharacter (k := k) t
  refine ⟨c.ker, inferInstance, ?_⟩
  intro hker
  have hc : c g = 1 := c.mem_ker.mp (hker.symm ▸ Subgroup.mem_top g)
  have hzero : relativeParity k⟮t⟯ k⟮g t⟯ = 0 := congrArg Multiplicative.toAdd hc
  have hle : k⟮t ^ 2⟯ ≤ k⟮t⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self k t) 2)
  rw [hg, relativeParity, sup_eq_left.mpr hle, degreeParity, degreeParity,
    hdeg, relfinrank_self, Nat.prime_two.factorization_self, Nat.factorization_one] at hzero
  norm_num at hzero

private lemma isAlgClosed_of_equiv {A B : Type*} [Field A] [Field B] [IsAlgClosed A]
    (e : A ≃+* B) : IsAlgClosed B := by
  refine ⟨fun p => ?_⟩
  have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id B :=
    RingHom.ext fun x => e.apply_symm_apply x
  simpa only [Polynomial.map_map, hcomp, Polynomial.map_id] using
    (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom

end OMA.Mo503569

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503569.main) := by
  intro h
  let k₀ := AlgebraicClosure (ZMod 2)
  let K₀ := AlgebraicClosure (RatFunc k₀)
  let k := ULift k₀
  let K := ULift K₀
  let ek : k ≃+* k₀ := ULift.ringEquiv
  let eK : K ≃ₐ[k₀] K₀ := ULift.algEquiv
  let : Algebra k K := ULift.algebra' k₀ K
  have : IsAlgClosed k := Mo503569.isAlgClosed_of_equiv ek.symm
  have : IsAlgClosed K := Mo503569.isAlgClosed_of_equiv eK.symm.toRingEquiv
  obtain ⟨htr, H, hfin, hproper⟩ := Mo503569.counterexample k₀
  have htr' : ¬ Algebra.IsAlgebraic k K := fun halg =>
    htr ((Algebra.isAlgebraic_ringHom_iff_of_comp_eq ek eK rfl).2 halg)
  let eG := (AlgEquiv.extendScalarsHomOfSurjective (A := K) ek.symm.surjective).symm.trans eK.autCongr
  let H' := H.comap eG.toMonoidHom
  have hfin' : H'.FiniteIndex :=
    ⟨(H.index_comap_of_surjective eG.surjective).trans_ne hfin.index_ne_zero⟩
  have heq : H' = ⊤ := h k K htr' H' hfin'
  apply hproper
  refine top_unique fun g _ => ?_
  obtain ⟨g', rfl⟩ := eG.surjective g
  exact show g' ∈ H' from heq.symm ▸ Subgroup.mem_top g'
