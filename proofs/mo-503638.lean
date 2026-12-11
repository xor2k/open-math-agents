import OMAStatements.S_mo_503638

namespace OMA.S_mo_503638.Proof

open scoped TensorProduct

private lemma completion_surjection {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal A) :
    ∃ F : AdicCompletion I A →+* AdicCompletion (I.map f) B, Function.Surjective F := by
  let J := I.map f
  have hp (n : ℕ) : (I ^ n).map f = J ^ n := Ideal.map_pow _ _ _
  let g (n : ℕ) : A ⧸ I ^ n →+* B ⧸ J ^ n :=
    Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (hp n).le)
  let G (n : ℕ) : AdicCompletion I A →+* B ⧸ J ^ n :=
    (g n).comp (AdicCompletion.evalₐ I n).toRingHom
  have hcompat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorPow J hmn).comp (G n) = G m := by
    ext x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I A x
    simp only [G, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    change g m (Ideal.Quotient.mk (I ^ m) (a.val n)) =
      g m (Ideal.Quotient.mk (I ^ m) (a.val m))
    apply congrArg (g m)
    change Ideal.Quotient.mk (I ^ m) (a.val n) = Ideal.Quotient.mk (I ^ m) (a.val m)
    apply Ideal.Quotient.eq.mpr
    simpa [smul_eq_mul] using
      ((Submodule.Quotient.eq _).mp (AdicCompletion.AdicCauchySequence.mk_eq_mk hmn a))
  refine ⟨AdicCompletion.liftRingHom J G hcompat, ?_⟩
  intro b
  obtain ⟨b, rfl⟩ := AdicCompletion.mk_surjective J B b
  have hstep (n : ℕ) : b.val n - b.val (n + 1) ∈ J ^ n := by
    simpa [smul_eq_mul] using ((Submodule.Quotient.eq _).mp
      (AdicCompletion.AdicCauchySequence.mk_eq_mk (Nat.le_succ n) b).symm)
  have hlift (n : ℕ) : ∃ a : A, a ∈ I ^ n ∧ f a = b.val n - b.val (n + 1) :=
    (Ideal.mem_map_iff_of_surjective _ hf).mp (hp n ▸ hstep n)
  choose c hc hfc using hlift
  obtain ⟨a₀, ha₀⟩ := hf (b.val 0)
  let a : ℕ → A := Nat.rec a₀ (fun n x ↦ x - c n)
  have ha (n : ℕ) : f (a n) = b.val n := by
    induction n with
    | zero => exact ha₀
    | succ n ih =>
      change f (a n - c n) = _
      rw [map_sub, ih, hfc, sub_sub_cancel]
  let a' := AdicCompletion.AdicCauchySequence.mk I A a (fun n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    change a n - (a n - c n) ∈ I ^ n
    simpa using hc n)
  refine ⟨AdicCompletion.mk I A a', AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
  rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_mk]
  change g n (AdicCompletion.evalₐ I n (AdicCompletion.mk I A a')) = _
  simp only [AdicCompletion.evalₐ_mk, g, Ideal.quotientMap_mk]
  change Ideal.Quotient.mk (J ^ n) (f (a n)) = Ideal.Quotient.mk (J ^ n) (b.val n)
  rw [ha]

private lemma completion_noetherian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let f : MvPolynomial (Fin n) R →+* R := MvPolynomial.eval x
  have hf : Function.Surjective f := fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.eval_C _⟩
  let J := MvPolynomial.idealOfVars (Fin n) R
  have hJ : J.map f = I := by
    change (Ideal.span (Set.range MvPolynomial.X)).map f = I
    rw [Ideal.map_span, ← Set.range_comp]
    simpa [f, Function.comp_def] using hx
  obtain ⟨F, hF⟩ := completion_surjection f hf J
  have : IsNoetherianRing (AdicCompletion J (MvPolynomial (Fin n) R)) :=
    isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) R)
      (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  rw [← hJ]
  exact isNoetherianRing_of_surjective _ _ F hF

private lemma regular_of_goingDown {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsRegularLocalRing A] [IsLocalRing B] [IsNoetherianRing B]
    [IsLocalHom (algebraMap A B)] [Algebra.HasGoingDown A B]
    (hQ : IsRegularLocalRing (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))) :
    IsRegularLocalRing B := by
  classical
  let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
  have hreg : IsRegularLocalRing (B ⧸ I) := hQ
  let π := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsLocalHom π := IsLocalHom.of_surjective _ hπ
  have hm : (IsLocalRing.maximalIdeal (B ⧸ I)).comap π = IsLocalRing.maximalIdeal B :=
    IsLocalRing.maximalIdeal_comap π
  have hmQ : (IsLocalRing.maximalIdeal B).map π = IsLocalRing.maximalIdeal (B ⧸ I) := by
    rw [← hm, Ideal.map_comap_of_surjective _ hπ]
  have hdim : ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ I) := by
    have hht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
    change (IsLocalRing.maximalIdeal B).height = _ + ((IsLocalRing.maximalIdeal B).map π).height at hht
    rw [hmQ] at hht
    simp only [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hht]
    norm_cast
  obtain ⟨s, hs_card, hs_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
  obtain ⟨t, ht_card, ht_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsLocalRing.maximalIdeal (B ⧸ I)).fg_of_isNoetherianRing
  obtain ⟨g, hg⟩ := hπ.hasRightInverse
  let s' := algebraMap A B '' (s : Set A)
  let t' := g '' (t : Set (B ⧸ I))
  have hsI : Ideal.span s' = I := by
    change Ideal.span (algebraMap A B '' (s : Set A)) = I
    rw [← Ideal.map_span]
    exact congrArg (Ideal.map (algebraMap A B)) hs_span
  have htQ : (Ideal.span t').map π = IsLocalRing.maximalIdeal (B ⧸ I) := by
    rw [Ideal.map_span, Set.image_image,
      show (fun x ↦ π (g x)) = id from funext hg, Set.image_id]
    exact ht_span
  have hgen : IsLocalRing.maximalIdeal B = Ideal.span (s' ∪ t') := by
    rw [← hm, ← htQ, Ideal.comap_map_of_surjective _ hπ, Ideal.span_union, hsI, sup_comm]
    change RingHom.ker (Ideal.Quotient.mk I) ⊔ Ideal.span t' = _
    rw [Ideal.mk_ker]
  have hs' : s'.Finite := s.finite_toSet.image _
  have ht' : t'.Finite := t.finite_toSet.image _
  have hspan : (IsLocalRing.maximalIdeal B).spanFinrank ≤
      (IsLocalRing.maximalIdeal A).spanFinrank +
        (IsLocalRing.maximalIdeal (B ⧸ I)).spanFinrank := by
    rw [hgen, ← hs_card, ← ht_card]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (hs'.union ht')).trans
      ((Set.ncard_union_le _ _).trans (add_le_add ?_ ?_))
    · simpa [s'] using Set.ncard_image_le (f := algebraMap A B) s.finite_toSet
    · simpa [t'] using Set.ncard_image_le (f := g) t.finite_toSet
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := B ⧸ I)]
  exact_mod_cast hspan

universe u

private lemma regular_fiber {R : Type u} [CommRing R] [IsLocalRing R]
    (hEx : ExcellentLocalRing R) (p : Ideal R) [p.IsPrime] :
    IsRegularRing (p.Fiber (AdicCompletion (IsLocalRing.maximalIdeal R) R)) := by
  let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
  have h := hEx.2.1 ⟨p, inferInstance⟩ p.ResidueField
  have heq : ((algebraMap p.ResidueField p.ResidueField).comp
      (algebraMap R p.ResidueField)).toAlgebra =
      (inferInstance : Algebra R p.ResidueField) := by
    exact Algebra.algebra_ext _ _ fun _ ↦ rfl
  rw [heq] at h
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm R C p.ResidueField).toRingEquiv

private lemma regular_at_prime {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    [Module.Flat R C] [IsNoetherianRing C] (p : Ideal R) (q : Ideal C)
    [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    (hp : IsRegularLocalRing (Localization.AtPrime p)) (hf : IsRegularRing (p.Fiber C)) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : PrimeSpectrum (p.Fiber C),
      Q.asIdeal.comap Algebra.TensorProduct.includeRight = q := by
    let e := PrimeSpectrum.primesOverOrderIsoFiber R C p
    let a : p.primesOver C := ⟨q, ‹_›, ‹_›⟩
    refine ⟨e a, ?_⟩
    rw [← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply, e.symm_apply_apply]
  subst q
  let q := Q.asIdeal.comap Algebra.TensorProduct.includeRight
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have : Localization.AtPrime.IsLiesOverAlgebra p q := ⟨rfl⟩
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q (algebraMap R C) (q.over_def p)
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  have : Algebra.HasGoingDown (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.HasGoingDown.of_flat
  apply regular_of_goingDown (A := Localization.AtPrime p)
  have hI : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
      p.map (algebraMap R (Localization.AtPrime q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [hI]
  have : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) :=
    IsRegularRing.isRegularLocalRing_localization Q.asIdeal
  have h := IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime Q.asIdeal)
    (Ideal.Fiber.localizationAlgEquivQuotient p Q.asIdeal).toRingEquiv
  exact h

end OMA.S_mo_503638.Proof

theorem OMA.solution : type_of% @OMA.S_mo_503638.main := by
  intro R _ _ hEx d hd
  have : IsNoetherianRing R := hEx.1
  let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
  have : IsNoetherianRing C :=
    OMA.S_mo_503638.Proof.completion_noetherian (IsLocalRing.maximalIdeal R)
  have : Module.Flat R C := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal R)
  let e := algebraMap R C d
  let D := Localization.Away e
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing (.powers e) D inferInstance
  change IsRegularRing D
  apply isRegularRing_iff.mpr
  intro Q hQ
  let q : Ideal C := Q.comap (algebraMap C D)
  have : q.IsPrime := hQ.comap _
  have hloc : IsLocalization.AtPrime (Localization.AtPrime Q) q :=
    IsLocalization.isLocalization_atPrime_localization_atPrime (.powers e) Q
  have : IsLocalization.AtPrime (Localization.AtPrime Q) q := hloc
  suffices IsRegularLocalRing (Localization.AtPrime q) by
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv q.primeCompl
        (Localization.AtPrime q) (Localization.AtPrime Q)).toRingEquiv
  have hdq : e ∉ q := by
    have hdisj := ((IsLocalization.isPrime_iff_isPrime_disjoint (.powers e) D Q).mp hQ).2
    exact fun hmem => Set.disjoint_left.mp hdisj (Submonoid.mem_powers _) hmem
  let p : Ideal R := q.comap (algebraMap R C)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have : q.LiesOver p := ⟨rfl⟩
  have hRp : IsRegularLocalRing (Localization.AtPrime p) := by
    have hdisj : Disjoint (Submonoid.powers d : Set R) p := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ hmem
      exact hdq (‹p.IsPrime›.mem_of_pow_mem n hmem)
    let P : Ideal (Localization.Away d) := p.map (algebraMap R (Localization.Away d))
    have : P.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers d) (Localization.Away d) p ‹p.IsPrime› hdisj
    have hP : P.under R = p :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers d) (Localization.Away d) ‹p.IsPrime› hdisj
    have : IsLocalization.AtPrime (Localization.AtPrime P) p := by
      change IsLocalization p.primeCompl (Localization.AtPrime P)
      have hc : (P.under R).primeCompl = p.primeCompl := by
        ext x
        change x ∉ P.under R ↔ x ∉ p
        rw [hP]
      rw [← hc]
      exact IsLocalization.isLocalization_atPrime_localization_atPrime (.powers d) P
    have : IsRegularLocalRing (Localization.AtPrime P) :=
      IsRegularRing.isRegularLocalRing_localization P
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime P) (Localization.AtPrime p)).toRingEquiv
  exact OMA.S_mo_503638.Proof.regular_at_prime p q hRp
    (OMA.S_mo_503638.Proof.regular_fiber hEx p)
