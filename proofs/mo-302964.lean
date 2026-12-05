import OMAStatements.S_mo_302964
open OMA.S_mo_302964

open NumberField IsDedekindDomain
open scoped Pointwise

namespace OMA302964

lemma closed_mul_powers {A B G D C T : Type*}
    [CommGroup A] [CommGroup B] [CommGroup G] [CommGroup D] [CommGroup C]
    [TopologicalSpace G] [IsTopologicalGroup G] [Finite C] [Finite T]
    (f : A →* G) (j : G →* D) (c : D →* C) (s : B →* A) (r : T → B)
    (n : ℕ) (hc : c.ker = (j.comp f).range) (hs : s.range = (j.comp f).ker)
    (hr : ∀ b : B, ∃ t z, b = r t * z ^ n)
    (ho : IsOpen (j.ker : Set G))
    (hp : IsClosed {g : G | ∃ z : G, j z = 1 ∧ g = z ^ n}) :
    IsClosed {g : G | ∃ a : A, ∃ y : G, g = f a * y ^ n} := by
  classical
  let H := f.range ⊔ (powMonoidHom (α := G) n).range
  have hm (x : G) : x ∈ H ↔ ∃ a : A, ∃ y : G, x = f a * y ^ n := by
    constructor
    · rintro hx
      rcases Subgroup.mem_sup.mp hx with ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, h⟩
      exact ⟨a, y, h.symm⟩
    · rintro ⟨a, y, rfl⟩
      exact Subgroup.mem_sup.mpr ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  let E := {k : C // ∃ (a : A) (y : G), j (f a * y ^ n) = 1 ∧ c (j y) = k}
  have he (k : E) := k.property
  choose a₀ y₀ h₀ hk using he
  let d (k : E × T) := f (a₀ k.1) * y₀ k.1 ^ n * f (s (r k.2))
  have hd (k : E × T) : d k ∈ H ⊓ j.ker := by
    have hu : j (f (s (r k.2))) = 1 := by
      have hh : s (r k.2) ∈ (j.comp f).ker := hs ▸ ⟨r k.2, rfl⟩
      exact hh
    exact ⟨H.mul_mem ((hm _).2 ⟨_, _, rfl⟩)
        ((hm _).2 ⟨s (r k.2), 1, by simp⟩), by simp [d, h₀, hu]⟩
  have hEq : (↑(H ⊓ j.ker) : Set G) =
      ⋃ k : E × T, (fun x : G => (d k)⁻¹ * x) ⁻¹'
        {g : G | ∃ z : G, j z = 1 ∧ g = z ^ n} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨a, y, rfl⟩ := (hm x).1 hx.1
      have hxy : j (f a * y ^ n) = 1 := hx.2
      let k : E := ⟨c (j y), a, y, hxy, rfl⟩
      have hb : j (y / y₀ k) ∈ (j.comp f).range := by
        rw [← hc, MonoidHom.mem_ker, map_div, map_div, hk]
        exact div_self' _
      obtain ⟨b, hb⟩ := hb
      change j (f b) = j (y / y₀ k) at hb
      let z := y / y₀ k / f b
      have hz : j z = 1 := by simp [z, hb]
      have hy : y = y₀ k * f b * z := by
        dsimp only [z]
        symm
        calc
          _ = (y / y₀ k * f b / f b) * y₀ k := by
            simp only [div_eq_mul_inv]
            ac_rfl
          _ = y := by simp
      have hfactor : f a * y ^ n =
          (f (a₀ k) * y₀ k ^ n) * f (a / a₀ k * b ^ n) * z ^ n := by
        rw [hy, mul_pow, mul_pow, map_mul, map_div, map_pow, div_eq_mul_inv]
        calc
          _ = (f (a₀ k) * (f (a₀ k))⁻¹) * (f a * y₀ k ^ n * f b ^ n * z ^ n) := by simp; ac_rfl
          _ = _ := by ac_rfl
      have hu : a / a₀ k * b ^ n ∈ s.range := by
        rw [hs, MonoidHom.mem_ker]
        change j (f (a / a₀ k * b ^ n)) = 1
        rw [show j (f (a / a₀ k * b ^ n)) =
          j ((f (a₀ k) * y₀ k ^ n) * f (a / a₀ k * b ^ n) * z ^ n) by
          simp [h₀, hz], ← hfactor, hxy]
      obtain ⟨u, hu⟩ := hu
      obtain ⟨t, w, hw⟩ := hr u
      refine ⟨(k, t), f (s w) * z, ?_, ?_⟩
      · have hsw : s w ∈ (j.comp f).ker := hs ▸ ⟨w, rfl⟩
        have hsw' : j (f (s w)) = 1 := hsw
        simp [hsw', hz]
      · rw [hfactor, ← hu, hw, mul_pow]
        simp only [map_mul, map_pow]
        have hd' : f (a₀ k) * y₀ k ^ n * (f (s (r t)) * f (s w) ^ n) * z ^ n =
            d (k, t) * (f (s w) ^ n * z ^ n) := by
          dsimp only [d]
          ac_rfl
        rw [hd', inv_mul_cancel_left]
    · rintro ⟨k, z, hz, heq⟩
      have hx : x = d k * z ^ n := by
        rw [← heq, mul_inv_cancel_left]
      rw [hx]
      exact (H ⊓ j.ker).mul_mem (hd k) ⟨(hm _).2 ⟨1, z, by simp⟩,
        by simp [hz]⟩
  have hclosed : IsClosed (↑(H ⊓ j.ker) : Set G) := by
    rw [hEq]
    exact isClosed_iUnion_of_finite fun k => hp.preimage (continuous_const.mul continuous_id)
  have hc' : (H.topologicalClosure : Set G) ∩ ↑j.ker ⊆ ↑(H ⊓ j.ker) := by
    change closure (H : Set G) ∩ ↑j.ker ⊆ _
    rw [← hclosed.closure_eq]
    simpa only [Set.inter_comm, Subgroup.coe_inf] using
      (ho.inter_closure (t := (H : Set G)))
  have hH : IsClosed (H : Set G) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hopen : IsOpen ((fun y : G => y⁻¹ * x) ⁻¹' (j.ker : Set G)) :=
      ho.preimage (continuous_inv.mul continuous_const)
    have hmem : x ∈ (fun y : G => y⁻¹ * x) ⁻¹' (j.ker : Set G) := by simp
    obtain ⟨y, hyU, hyH⟩ := (mem_closure_iff.mp hx) _ hopen hmem
    have hyc : y ∈ H.topologicalClosure := Subgroup.le_topologicalClosure H hyH
    have hsub : y⁻¹ * x ∈ H ⊓ j.ker :=
      hc' ⟨H.topologicalClosure.mul_mem (H.topologicalClosure.inv_mem hyc) hx, hyU⟩
    simpa using H.mul_mem hyH hsub.1
  convert hH using 1
  ext x
  exact (hm x).symm

end OMA302964

namespace OMA302964

open Filter

variable (K : Type*) [Field K] [NumberField K]

abbrev R := RingOfIntegers K
abbrev G := (AdeleRing (R K) K)ˣ

noncomputable def principal : Kˣ →* G K :=
  Units.map (algebraMap K (AdeleRing (R K) K)).toMonoidHom
abbrev D := (FractionalIdeal (nonZeroDivisors (R K)) K)ˣ
abbrev V := HeightOneSpectrum (R K)
abbrev F := IsDedekindDomain.FiniteAdeleRing (R K) K

noncomputable def finPart : G K →* (F K)ˣ :=
  Units.map (RingHom.snd (InfiniteAdeleRing K) (F K)).toMonoidHom

noncomputable def vf (x : G K) (v : V K) : WithZero (Multiplicative ℤ) :=
  Valued.v ((x.val).2 v)

lemma vf_ne_zero (x : G K) (v : V K) : vf K x v ≠ 0 :=
  (Valuation.ne_zero_iff _).2 ((IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mp (finPart K x).isUnit).1 v)

noncomputable def exponents (x : G K) : V K →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v => -(WithZero.log (vf K x v)))
    ((Filter.eventually_cofinite.mp (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mp (finPart K x).isUnit).2).subset
      (by
        intro v hv h
        change vf K x v = 1 at h
        exact hv (by simp [h])))

lemma exponents_apply (x : G K) (v : V K) :
    exponents K x v = -(WithZero.log (vf K x v)) := rfl

noncomputable def primeIdeal (v : V K) : D K :=
  Units.mk0 (v.asIdeal : FractionalIdeal (nonZeroDivisors (R K)) K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

noncomputable def idealMap : G K →* D K where
  toFun x := (exponents K x).prod (fun v e => primeIdeal K v ^ e)
  map_one' := by
    have h : exponents K (1 : G K) = 0 := by
      ext v
      change -(WithZero.log (Valued.v (1 : v.adicCompletion K))) = 0
      simp
    simp [h]
  map_mul' x y := by
    change (exponents K (x * y)).prod _ = (exponents K x).prod _ * (exponents K y).prod _
    rw [show exponents K (x * y) = exponents K x + exponents K y by
      ext v
      rw [exponents_apply]
      have h : vf K (x * y) v = vf K x v * vf K y v := by
        change Valued.v (((x.val).2 v) * ((y.val).2 v)) = _
        exact map_mul Valued.v _ _
      rw [h] 
      rw [WithZero.log_mul (vf_ne_zero K x v) (vf_ne_zero K y v)]
      simp [exponents_apply, add_comm]]
    exact Finsupp.prod_add_index' (fun v => zpow_zero _) (fun v a b => zpow_add _ _ _)

lemma count_idealMap (x : G K) (v : V K) :
    FractionalIdeal.count K v (idealMap K x : FractionalIdeal (nonZeroDivisors (R K)) K) =
      exponents K x v := by
  change FractionalIdeal.count K v (((exponents K x).prod
    (fun v e => primeIdeal K v ^ e) : D K) : FractionalIdeal (nonZeroDivisors (R K)) K) = _
  simpa [Finsupp.prod, primeIdeal, Units.val_zpow_eq_zpow_val] using
    (FractionalIdeal.count_finsuppProd K v (exponents K x))

lemma idealMap_eq_one (x : G K) : idealMap K x = 1 ↔ ∀ v, vf K x v = 1 := by
  constructor
  · intro hx v
    have h := count_idealMap K x v
    rw [hx, Units.val_one, FractionalIdeal.count_one, exponents_apply] at h
    have h' := WithZero.exp_log (vf_ne_zero K x v)
    rw [show WithZero.log (vf K x v) = 0 by omega, WithZero.exp_zero] at h'
    exact h'.symm
  · intro hx
    have h : exponents K x = 0 := by ext v; simp [exponents_apply, hx]
    change (exponents K x).prod _ = _
    simp [h]

lemma idealMap_principal (a : Kˣ) :
    idealMap K (principal K a) = toPrincipalIdeal (R K) K a := by
  classical
  obtain ⟨b, q, hbq⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (R K)) (a : K)
  have hb : b ≠ 0 := by
    intro h
    apply a.ne_zero
    rw [← hbq, h, IsLocalization.mk'_zero]
  have hq : (q : R K) ≠ 0 := nonZeroDivisors.ne_zero q.prop
  have he (v : V K) : exponents K (principal K a) v =
      (↑((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {b})).factors) -
        ↑((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(q : R K)})).factors) : ℤ) := by
    rw [exponents_apply]
    change -(WithZero.log (Valued.v (algebraMap K (v.adicCompletion K) (a : K)))) = _
    have hv : Valued.v (algebraMap K (v.adicCompletion K) (a : K)) = v.valuation K (a : K) :=
      v.valuedAdicCompletion_eq_valuation' (a : K)
    rw [hv, ← hbq, v.valuation_of_mk',
      v.intValuation_if_neg hb, v.intValuation_if_neg hq,
      WithZero.log_div (by simp) (by simp)]
    simp [sub_eq_add_neg, add_comm]
  apply Units.ext
  rw [coe_toPrincipalIdeal, ← hbq,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction hb q]
  change ((exponents K _).prod (fun v e => primeIdeal K v ^ e) : D K).val = _
  change (Units.coeHom (FractionalIdeal (nonZeroDivisors (R K)) K))
    (∏ v ∈ (exponents K (principal K a)).support, primeIdeal K v ^ exponents K (principal K a) v) = _
  rw [map_prod]
  rw [finprod_eq_prod_of_mulSupport_subset (s := (exponents K (principal K a)).support)]
  · apply Finset.prod_congr rfl
    intro v hv
    change (primeIdeal K v ^ exponents K (principal K a) v).val = _
    rw [Units.val_zpow_eq_zpow_val, he]
    rfl
  · intro v hv
    by_contra hn
    have hz := Finsupp.notMem_support_iff.mp hn
    apply hv
    dsimp only
    rw [← he v, hz, zpow_zero]

end OMA302964

namespace OMA302964

variable (K : Type*) [Field K] [NumberField K]

abbrev Rep (n : ℕ) := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Fin n)

noncomputable def rep (n : ℕ) (t : Rep K n) : (R K)ˣ :=
  t.1.val * ∏ i, NumberField.Units.fundSystem K i ^ (t.2 i : ℕ)

lemma rep_exists (n : ℕ) (hn : 0 < n) (u : (R K)ˣ) :
    ∃ (t : Rep K n) (z : (R K)ˣ), u = rep K n t * z ^ n := by
  classical
  obtain ⟨⟨a, e⟩, he, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let t (i : Fin (NumberField.Units.rank K)) : Fin n :=
    ⟨(e i % n).toNat, by
      have h₀ : (0 : ℤ) ≤ e i % n := Int.emod_nonneg _ (by omega)
      have h₁ : e i % n < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  refine ⟨(a, t), ∏ i, NumberField.Units.fundSystem K i ^ (e i / n : ℤ), ?_⟩
  rw [rep, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib, he]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  change _ ^ e i = _ ^ (t i : ℕ) * (_ ^ (e i / n : ℤ)) ^ n
  rw [← zpow_natCast _ n, ← zpow_mul, ← zpow_natCast, ← zpow_add]
  congr 1
  have hh : ((t i : ℕ) : ℤ) = e i % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [hh, mul_comm, Int.emod_add_mul_ediv]

noncomputable def globalUnits : (R K)ˣ →* Kˣ :=
  Units.map (algebraMap (R K) K).toMonoidHom

lemma globalUnits_range : (globalUnits K).range = (toPrincipalIdeal (R K) K).ker := by
  classical
  ext a
  change (∃ u, globalUnits K u = a) ↔ toPrincipalIdeal (R K) K a = 1
  have memOne (x : K) :
      x ∈ (1 : FractionalIdeal (nonZeroDivisors (R K)) K) ↔ ∃ z : R K, algebraMap (R K) K z = x := by
    rw [← FractionalIdeal.spanSingleton_one, FractionalIdeal.mem_spanSingleton]
    simp [Algebra.smul_def]
  constructor
  · rintro ⟨u, rfl⟩
    apply Units.ext
    rw [coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton _ (algebraMap (R K) K (u : R K)) = 1
    apply FractionalIdeal.ext
    intro x
    rw [FractionalIdeal.mem_spanSingleton, memOne]
    simp only [Algebra.smul_def, ← map_mul]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z * ↑u, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z * ↑u⁻¹, by simp [mul_assoc]⟩
  · intro h
    have h₁ : FractionalIdeal.spanSingleton (nonZeroDivisors (R K)) (a : K) = 1 :=
      (toPrincipalIdeal_eq_iff.mp h)
    have h₂ : FractionalIdeal.spanSingleton (nonZeroDivisors (R K)) (↑a⁻¹ : K) = 1 := by
      have h' : toPrincipalIdeal (R K) K a⁻¹ = 1 := by rw [map_inv, h, inv_one]
      exact toPrincipalIdeal_eq_iff.mp h'
    obtain ⟨b, hb⟩ := (memOne _).1 (h₁ ▸ FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨d, hd⟩ := (memOne _).1 (h₂ ▸ FractionalIdeal.mem_spanSingleton_self _ _)
    have hu : b * d = 1 := by
      apply FaithfulSMul.algebraMap_injective (R K) K
      simp [hb, hd]
    refine ⟨⟨b, d, hu, by rwa [mul_comm]⟩, Units.ext hb⟩

lemma class_ker : (ClassGroup.mk (R := R K) K).ker = (toPrincipalIdeal (R K) K).range := by
  classical
  ext I
  change ClassGroup.mk K I = 1 ↔ I ∈ (toPrincipalIdeal (R K) K).range
  rw [ClassGroup.mk_eq_one_iff, mem_principal_ideals_iff]
  constructor
  · intro h
    refine ⟨h.generator, ?_⟩
    apply Subtype.ext
    simpa [FractionalIdeal.spanSingleton] using (Submodule.IsPrincipal.span_singleton_generator (↑(I.val) : Submodule (R K) K))
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact ⟨⟨x, by simp [FractionalIdeal.spanSingleton]⟩⟩

end OMA302964

namespace OMA302964

variable (K : Type*) [Field K] [NumberField K]

lemma finite_proper (v : V K) : ProperSpace (v.adicCompletion K) := by
  let L := v.adicCompletion K
  let A := v.adicCompletionIntegers K
  let q : R K →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp (algebraMap (R K) A)
  have he (r : R K) :
      Valued.v (↑(algebraMap (R K) A r) : L) = v.intValuation r := by
    exact (v.valuedAdicCompletion_eq_valuation r).trans (v.valuation_of_algebraMap r)
  have hsurj : Function.Surjective q := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, hk⟩ := (v.denseRange_algebraMap K).exists_dist_lt (a : L) zero_lt_one
    have hk' : Valued.v ((a : L) - algebraMap K L k) < 1 :=
      Valued.toNormedField.norm_lt_one_iff.mp (by simpa [dist_eq_norm] using hk)
    have hka : v.valuation K k ≤ 1 := by
      rw [← v.valuedAdicCompletion_eq_valuation' k]
      change Valued.v (algebraMap K L k) ≤ 1
      have hh := (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).map_sub
        (a : L) ((a : L) - algebraMap K L k)
      rw [sub_sub_cancel] at hh
      exact hh.trans (max_le a.property hk'.le)
    obtain ⟨b, hb⟩ := v.exists_valuation_sub_lt_of_integer hka (1 : (WithZero (Multiplicative ℤ))ˣ)
    have hb' : Valued.v (algebraMap (R K) L b - algebraMap K L k) < 1 := by
      rw [IsScalarTower.algebraMap_apply (R K) K L, ← map_sub]
      exact (v.valuedAdicCompletion_eq_valuation' _).trans_lt (by simpa using hb)
    refine ⟨b, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ?_⟩
    rw [IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (algebraMap (R K) A b - a)
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    · exact ne_of_lt (by
        change Valued.v (algebraMap (R K) L b - (a : L)) < 1
        have hh := (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).map_sub
          (algebraMap (R K) L b - algebraMap K L k) ((a : L) - algebraMap K L k)
        rw [sub_sub_sub_cancel_right] at hh
        exact hh.trans_lt (max_lt hb' hk'))
  have hker : v.asIdeal ≤ RingHom.ker q := by
    intro r hr
    change IsLocalRing.residue A (algebraMap (R K) A r) = 0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    change ¬ IsUnit (algebraMap (R K) A r)
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, he]
    exact ne_of_lt ((v.intValuation_lt_one_iff_mem r).2 hr)
  have : Finite (IsLocalRing.ResidueField A) :=
    Finite.of_surjective (Ideal.Quotient.lift v.asIdeal q hker)
      (by intro x; obtain ⟨r, hr⟩ := hsurj x; exact ⟨Ideal.Quotient.mk _ r, hr⟩)
  apply (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
    (K := L) (Γ₀ := WithZero (Multiplicative ℤ))).2
  refine ⟨inferInstance, ?_, ?_⟩
  · change IsDiscreteValuationRing A
    infer_instance
  · exact ‹Finite (IsLocalRing.ResidueField A)›

lemma infinite_proper (w : InfinitePlace K) : ProperSpace w.Completion := by
  refine ⟨fun x r => ?_⟩
  rcases w.isReal_or_isComplex with h | h
  · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal h
    rw [← e.symm_apply_apply x, ← e.symm.image_closedBall]
    exact (isCompact_closedBall _ _).image e.symm.isometry.continuous
  · let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex h
    rw [← e.symm_apply_apply x, ← e.symm.image_closedBall]
    exact (isCompact_closedBall _ _).image e.symm.isometry.continuous

lemma closed_pow {L : Type*} [NormedField L] [ProperSpace L] (n : ℕ) (hn : 0 < n) :
    IsClosed (Set.range (fun x : L => x ^ n)) := by
  suffices hh : IsProperMap (fun x : L => x ^ n) by
    simpa using hh.isClosedMap Set.univ isClosed_univ
  apply isProperMap_iff_isCompact_preimage.2
  refine ⟨continuous_id.pow n, ?_⟩
  intro s hs
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall (0 : L)
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨hs.isClosed.preimage (continuous_id.pow n), ?_⟩
  apply (Metric.isBounded_closedBall (x := (0 : L)) (r := max 1 r)).subset
  intro x hx
  have hh : ‖x‖ ^ n ≤ r := by
    simpa [dist_zero_right, norm_pow] using hr hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases h : ‖x‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · exact (le_self_pow₀ (le_of_lt (lt_of_not_ge h)) hn.ne').trans (hh.trans (le_max_right _ _))

end OMA302964

namespace OMA302964

variable (K : Type*) [Field K] [NumberField K]

lemma vf_mul (x y : G K) (v : V K) :
    vf K (x * y) v = vf K x v * vf K y v := by
  change Valued.v (((x.val).2 v) * ((y.val).2 v)) = _
  exact map_mul Valued.v _ _

lemma vf_one (v : V K) : vf K (1 : G K) v = 1 := by
  change Valued.v (1 : v.adicCompletion K) = 1
  exact map_one Valued.v

lemma open_kernel : IsOpen ((idealMap K).ker : Set (G K)) := by
  let S : Set (F K) := {y | ∀ v : V K, y v ∈ v.adicCompletionIntegers K}
  have hS : IsOpen S := RestrictedProduct.isOpen_forall_mem
    (fun v => Valued.isOpen_valuationSubring (v.adicCompletion K))
  have hf : Continuous (fun x : G K => (x.val).2) := continuous_snd.comp Units.continuous_val
  have hh : ((idealMap K).ker : Set (G K)) =
      (fun x : G K => (x.val).2) ⁻¹' S ∩ (fun x : G K => (x⁻¹.val).2) ⁻¹' S := by
    ext x
    change idealMap K x = 1 ↔ (∀ v, vf K x v ≤ 1) ∧ (∀ v, vf K x⁻¹ v ≤ 1)
    rw [idealMap_eq_one]
    have h (v : V K) : vf K x v * vf K x⁻¹ v = 1 := by
      rw [← vf_mul, mul_inv_cancel, vf_one]
    constructor
    · intro hx
      exact ⟨fun v => (hx v).le, fun v => by simpa [hx v] using (h v).le⟩
    · rintro ⟨h₁, h₂⟩ v
      exact le_antisymm (h₁ v) (by
        calc
          1 = vf K x v * vf K x⁻¹ v := (h v).symm
          _ ≤ vf K x v := mul_le_of_le_one_right zero_le (h₂ v))
  rw [hh]
  exact (hS.preimage hf).inter (hS.preimage (hf.comp continuous_inv))

lemma closed_kernel_powers (n : ℕ) (hn : 0 < n) :
    IsClosed {g : G K | ∃ z : G K, idealMap K z = 1 ∧ g = z ^ n} := by
  classical
  let A (w : InfinitePlace K) : Set (w.Completion) := Set.range fun x => x ^ n
  let B (v : V K) : Set (v.adicCompletion K) := Set.range fun x => x ^ n
  have hA (w : InfinitePlace K) : IsClosed (A w) :=
    letI := infinite_proper K w
    closed_pow n hn
  have hB (v : V K) : IsClosed (B v) :=
    letI := finite_proper K v
    closed_pow n hn
  have hEq : {g : G K | ∃ z : G K, idealMap K z = 1 ∧ g = z ^ n} =
      ((idealMap K).ker : Set (G K)) ∩
        ((⋂ w : InfinitePlace K, (fun x : G K => (x.val).1 w) ⁻¹' A w) ∩
          (⋂ v : V K, (fun x : G K => (x.val).2 v) ⁻¹' B v)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      A, B, Set.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by
        change idealMap K (z ^ n) = 1
        rw [map_pow, hz, one_pow], fun w => ⟨(z.val).1 w, rfl⟩,
        fun v => ⟨(z.val).2 v, rfl⟩⟩
    · rintro ⟨hx, hA', hB'⟩
      choose a ha using hA'
      choose b hb using hB'
      have hf (v : V K) : Valued.v (b v) = 1 := by
        have h := (idealMap_eq_one K x).mp hx v
        change Valued.v ((x.val).2 v) = 1 at h
        rw [← hb v, map_pow] at h
        have hlog := congrArg WithZero.log h
        rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at hlog
        have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
        have hz := (mul_eq_zero.mp hlog).resolve_left hn'
        have hv : Valued.v (b v) ≠ 0 := by
          intro h0
          have hx' := (idealMap_eq_one K x).mp hx v
          change Valued.v ((x.val).2 v) = 1 at hx'
          rw [← hb v, map_pow, h0, zero_pow hn.ne'] at hx'
          exact zero_ne_one hx'
        simpa [hz] using (WithZero.exp_log hv).symm
      let bf : F K := ⟨b, Filter.Eventually.of_forall fun v => (hf v).le⟩
      let z : AdeleRing (R K) K := (a, bf)
      have hz : IsUnit z := by
        apply Prod.isUnit_iff.mpr
        constructor
        · apply Pi.isUnit_iff.mpr
          intro w
          apply isUnit_iff_ne_zero.mpr
          intro h
          change a w = 0 at h
          have hxw : IsUnit ((x.val).1 w) :=
            Pi.isUnit_iff.mp (Prod.isUnit_iff.mp x.isUnit).1 w
          exact hxw.ne_zero (by rw [← ha w, h, zero_pow hn.ne'])
        · apply IsDedekindDomain.FiniteAdeleRing.isUnit_iff.mpr
          exact ⟨fun v hv => by
            change b v = 0 at hv
            simpa [hv] using hf v, Filter.Eventually.of_forall hf⟩
      obtain ⟨y, hy⟩ := hz
      have hY : (y.val) = z := hy
      refine ⟨y, (idealMap_eq_one K y).2 (fun v => ?_), ?_⟩
      · change Valued.v ((y.val).2 v) = 1
        rw [hY]
        exact hf v
      · apply Units.ext
        rw [Units.val_pow_eq_pow_val, hY]
        apply Prod.ext
        · funext w
          exact (ha w).symm
        · apply IsDedekindDomain.FiniteAdeleRing.ext K
          intro v
          exact (hb v).symm
  rw [hEq]
  refine ((idealMap K).ker.isClosed_of_isOpen (open_kernel K)).inter
    ((isClosed_iInter fun w => (hA w).preimage ?_).inter
      (isClosed_iInter fun v => (hB v).preimage ?_))
  · exact (continuous_apply w).comp (continuous_fst.comp Units.continuous_val)
  · exact (RestrictedProduct.continuous_eval v).comp (continuous_snd.comp Units.continuous_val)

end OMA302964

theorem OMA.solution : type_of% @OMA.S_mo_302964.main := by
  intro K _ _ p hp
  open OMA302964 in
  have hcomp : (idealMap K).comp (principal K) = toPrincipalIdeal (R K) K :=
    MonoidHom.ext (idealMap_principal K)
  exact OMA302964.closed_mul_powers (OMA302964.principal K) (OMA302964.idealMap K)
    (ClassGroup.mk K) (OMA302964.globalUnits K) (OMA302964.rep K p) p
    (by rw [hcomp]; exact OMA302964.class_ker K)
    (by rw [hcomp]; exact OMA302964.globalUnits_range K)
    (OMA302964.rep_exists K p hp.pos) (OMA302964.open_kernel K)
    (OMA302964.closed_kernel_powers K p hp.pos)
