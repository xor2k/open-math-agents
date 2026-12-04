import OMAStatements.S_mo_484543
open OMA.S_mo_484543
open NumberField Ideal
open scoped NumberField Pointwise nonZeroDivisors BigOperators ComplexConjugate

namespace OMA484543

lemma map_mk {A B : Type} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] (e : A ≃+* B)
    (I : (Ideal A)⁰) (J : (Ideal B)⁰) (h : J.val = I.val.map e.toRingHom) :
    ClassGroup.mulEquiv e (ClassGroup.mk0 I) = ClassGroup.mk0 J := by
  rw [ClassGroup.mulEquiv_apply]
  apply (ClassGroup.equiv (FractionRing B)).injective
  simp only [MulEquiv.apply_symm_apply, ClassGroup.equiv_mk0]
  change QuotientGroup.mk (Units.mapEquiv _ (FractionalIdeal.mk0 _ I)) =
    QuotientGroup.mk (FractionalIdeal.mk0 _ J)
  congr 1
  apply Units.ext
  change FractionalIdeal.ringEquivOfRingEquiv (FractionRing A) (FractionRing B) e
    (I.val : FractionalIdeal A⁰ (FractionRing A)) =
    (J.val : FractionalIdeal B⁰ (FractionRing B))
  rw [FractionalIdeal.ringEquivOfRingEquiv_apply]
  apply FractionalIdeal.coeToSubmodule_injective
  ext x
  change (x ∈ Submodule.map _ _ ↔ x ∈ (J.val : FractionalIdeal B⁰ (FractionRing B)))
  rw [Submodule.mem_map, FractionalIdeal.mem_coeIdeal, h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal A⁰).mp hy
    refine ⟨e a, Ideal.mem_map_of_mem _ ha, ?_⟩
    exact (IsFractionRing.semilinearEquivOfRingEquiv_algebraMap _ _ e a).symm
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hb
    refine ⟨algebraMap A (FractionRing A) a, FractionalIdeal.mem_coeIdeal_of_mem A⁰ ha, ?_⟩
    exact IsFractionRing.semilinearEquivOfRingEquiv_algebraMap _ _ e a

lemma norm_nonneg_of_complex {K : Type} [Field K] [NumberField K]
    [IsTotallyComplex K] (x : K) : 0 ≤ Algebra.norm ℚ x := by
  classical
  have hh := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
    (fun f => f x) (fun f => f x) (fun _ => rfl)] at hh
  rw [← Fintype.prod_equiv (mixedEmbedding.indexEquiv K)
    (fun f => mixedEmbedding.indexEquiv K f x) (fun f => f x) (fun _ => rfl)] at hh
  rw [Fintype.prod_sum_type] at hh
  let : IsEmpty {w : InfinitePlace K // w.IsReal} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val)) w.prop⟩
  rw [Fintype.prod_empty, one_mul, Fintype.prod_prod_type] at hh
  simp only [Fin.prod_univ_two, mixedEmbedding.indexEquiv_apply_isComplex_fst,
    mixedEmbedding.indexEquiv_apply_isComplex_snd, ComplexEmbedding.conjugate_coe_eq,
    Complex.mul_conj] at hh
  have hh' := congrArg Complex.re hh
  simp only [Complex.ofReal_re, ← Complex.ofReal_prod, eq_ratCast, Complex.ratCast_re] at hh'
  exact_mod_cast (show (0 : ℝ) ≤ (Algebra.norm ℚ x : ℝ) from hh'.symm ▸
    Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _))

lemma absNorm_invariant {K : Type} [Field K] [NumberField K]
    (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) : absNorm (I.map e.toRingHom) = absNorm I := by
  have h := Nat.card_congr (Ideal.quotientEquiv I (I.map e.toRingHom) e rfl).toEquiv
  exact (Con.ker_rel absNorm).mp h.symm

lemma gal_map {K : Type} [Field K] [NumberField K] (g : Gal(K/ℚ)) (I : Ideal (𝓞 K)) :
    g • I = I.map ((galRestrict ℤ ℚ K (𝓞 K)) g).toRingHom := by
  rw [Ideal.pointwise_smul_def]
  congr 1
  ext x
  change g (x : K) = (algebraMap (𝓞 K) K) (((galRestrict ℤ ℚ K (𝓞 K)) g) x)
  exact (algebraMap_galRestrict_apply ℤ g x).symm

lemma absNorm_norm_eq {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) {x y : 𝓞 K}
    (h : span {x} * I.map e.toRingHom = span {y} * I) :
    Algebra.norm ℚ (x : K) = Algebra.norm ℚ (y : K) := by
  have hn := congrArg absNorm h
  simp only [map_mul, absNorm_invariant, absNorm_span_singleton] at hn
  have hn' := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hI)) hn
  have hx : 0 ≤ Algebra.norm ℤ x := by exact_mod_cast (Algebra.coe_norm_int x).symm ▸ norm_nonneg_of_complex (x : K)
  have hy : 0 ≤ Algebra.norm ℤ y := by exact_mod_cast (Algebra.coe_norm_int y).symm ▸ norm_nonneg_of_complex (y : K)
  rw [← Algebra.coe_norm_int, ← Algebra.coe_norm_int]
  exact_mod_cast (show Algebra.norm ℤ x = Algebra.norm ℤ y by omega)

lemma integral_hilbert {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCyclic Gal(K/ℚ)]
    {g : Gal(K/ℚ)} (hg : ∀ a : Gal(K/ℚ), a ∈ Subgroup.zpowers g)
    {x y : 𝓞 K} (hx : x ≠ 0)
    (hn : Algebra.norm ℚ (x : K) = Algebra.norm ℚ (y : K)) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ ((galRestrict ℤ ℚ K (𝓞 K)) g) b * y = b * x := by
  have hx' : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hd : Algebra.norm ℚ ((y : K) / (x : K)) = 1 := by
    apply mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hx')
    rw [← map_mul, div_mul_cancel₀ _ hx', one_mul, hn]
  obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one hg hd
  obtain ⟨⟨b, d⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) (v : K)
  obtain ⟨n, hn', hd'⟩ := d.property
  have hn0 : (n : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn'
  have hnK : algebraMap ℤ K n ≠ 0 := Int.cast_ne_zero.mpr hn0
  have hb' : (b : K) = (v : K) * algebraMap ℤ K n := by
    change (algebraMap (𝓞 K) K) b = _
    change (v : K) * (algebraMap (𝓞 K) K) (d : 𝓞 K) = (algebraMap (𝓞 K) K) b at hb
    rw [← hb, ← hd', ← IsScalarTower.algebraMap_apply]
  refine ⟨b, RingOfIntegers.coe_ne_zero_iff.mp ?_, ?_⟩
  · change (b : K) ≠ 0
    rw [hb']
    exact mul_ne_zero (Units.ne_zero v) hnK
  · apply RingOfIntegers.coe_injective
    rw [map_mul, map_mul, algebraMap_galRestrict_apply]
    have hvg : g (v : K) ≠ 0 := (map_ne_zero g).mpr (Units.ne_zero v)
    have hv' := (div_eq_div_iff hvg hx').mp hv
    change g (b : K) * (y : K) = (b : K) * (x : K)
    rw [hb', map_mul]
    change g (v : K) * g (n : K) * (y : K) = (v : K) * (n : K) * (x : K)
    rw [map_intCast]
    change g (v : K) * (n : K) * (y : K) = (v : K) * (n : K) * (x : K)
    linear_combination -(n : K) * hv'

open IsCyclotomicExtension.Rat in
lemma stable_factor {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊤) (hs : ∀ g : Gal(K/ℚ), g • I = I) :
    ∃ d : 𝓞 K, span {d} ≠ ⊤ ∧ I ≤ span {d} ∧
      ∀ g : Gal(K/ℚ), g • (span {d} : Ideal (𝓞 K)) = span {d} := by
  classical
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I hI
  let : P.IsMaximal := hP
  let q := Ideal.absNorm (P.under ℤ)
  have hq : q.Prime := Nat.absNorm_under_prime P
  let : Fact q.Prime := ⟨hq⟩
  let Q : Ideal ℤ := span {(q : ℤ)}
  have hQ : Q = P.under ℤ := by
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (P.under ℤ)
    have hqa : q = a.natAbs := by
      dsimp [q]
      rw [ha, absNorm_span_singleton]
      congr 1
      simp
    change span {(q : ℤ)} = P.under ℤ
    rw [hqa, ha, Int.natCast_natAbs]
    rcases le_total 0 a with ha' | ha'
    · rw [abs_of_nonneg ha']
    · rw [abs_of_nonpos ha', span_singleton_neg]
  let : Q.IsMaximal := hQ ▸ (show (P.under ℤ).IsMaximal from Ideal.IsMaximal.under ℤ P)
  let : P.LiesOver Q := ⟨hQ⟩
  have hall (T : Ideal (𝓞 K)) [T.IsPrime] [T.LiesOver Q] : I ≤ T := by
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup Q P T Gal(K/ℚ)
    rw [← hg, ← hs g]
    exact Ideal.map_mono hIP
  by_cases hqp : q = p
  · have hQ' : Q = span {(p : ℤ)} := by simp [Q, hqp]
    let : P.LiesOver (span {(p : ℤ)}) := hQ' ▸ (inferInstance : P.LiesOver Q)
    let ζ := (IsCyclotomicExtension.zeta_spec (n := p) (A := ℚ) (B := K))
    have hP' := eq_span_zeta_sub_one_of_liesOver' p K ζ P
    refine ⟨ζ.toInteger - 1, hP' ▸ hP.ne_top, hP' ▸ hIP, ?_⟩
    intro g
    rw [← hP']
    have h := eq_span_zeta_sub_one_of_liesOver' p K ζ (g • P)
    exact h.trans hP'.symm
  · let d : 𝓞 K := algebraMap ℤ (𝓞 K) (q : ℤ)
    have hd : Q.map (algebraMap ℤ (𝓞 K)) = span {d} := by simp [Q, d, Ideal.map_span]
    have hDP : span {d} ≤ P := by
      rw [← hd, Ideal.map_le_iff_le_comap, hQ]
    have hD0 : Q.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
      rw [hd]
      intro h
      have hh := Ideal.mem_span_singleton_self d
      rw [h, Ideal.mem_bot] at hh
      change algebraMap ℤ (𝓞 K) (q : ℤ) = 0 at hh
      have hq0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 K)) (hh.trans (map_zero _).symm)
      exact hq.ne_zero (by exact_mod_cast hq0)
    refine ⟨d, fun h => hP.ne_top (top_le_iff.mp (h ▸ hDP)), ?_, ?_⟩
    · rw [← hd]
      intro x hx
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply (Ideal.Factors.piQuotientEquiv Q hD0).injective
      rw [Ideal.Factors.piQuotientEquiv_mk, map_zero]
      funext T
      have hT : (T.val : Ideal (𝓞 K)).ramificationIdx ℤ = 1 :=
        ramificationIdx_eq_of_not_dvd q K T.val (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq
          (Fact.out : p.Prime)).mp h))
      have hT' : Q.ramificationIdx' T.val = 1 := by
        rw [Ideal.ramificationIdx'_eq_ramificationIdx Q T.val
          ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))).not.mp hD0)]
        exact hT
      change Ideal.Quotient.mk (T.val ^ Q.ramificationIdx' T.val) x = 0
      rw [hT', pow_one, Ideal.Quotient.eq_zero_iff_mem]
      exact hall T.val hx
    · intro g
      rw [gal_map, Ideal.map_span, Set.image_singleton]
      congr 2
      exact ((galRestrict ℤ ℚ K (𝓞 K)) g).commutes (q : ℤ)

lemma stable_principal {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hs : ∀ g : Gal(K/ℚ), g • I = I) :
    I.IsPrincipal := by
  classical
  induction I using (measure (Ideal.absNorm : Ideal (𝓞 K) → ℕ)).wf.induction with
  | h I ih =>
    by_cases htop : I = ⊤
    · subst I
      infer_instance
    obtain ⟨d, hd, hle, hds⟩ := stable_factor p I htop hs
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hD0 : span {d} ≠ (⊥ : Ideal (𝓞 K)) := ne_bot_of_le_ne_bot hI hle
    have hJ0 : J ≠ ⊥ := by
      rintro rfl
      exact hI (by simpa using hJ)
    have hJs (g : Gal(K/ℚ)) : g • J = J := by
      apply mul_left_cancel₀ hD0
      have h := congrArg (fun L : Ideal (𝓞 K) => g • L) hJ
      change g • I = g • (span {d} * J) at h
      rw [hs g, gal_map g (span {d} * J), Ideal.map_mul, ← gal_map, ← gal_map, hds g] at h
      exact h.symm.trans hJ
    have hlt : absNorm J < absNorm I := by
      have hpos : 0 < absNorm J := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hJ0)
      have hd' : 1 < absNorm (span {d}) := by
        have h₀ := absNorm_eq_zero_iff.not.mpr hD0
        have h₁ := absNorm_eq_one_iff.not.mpr hd
        omega
      rw [hJ, map_mul]
      simpa using Nat.mul_lt_mul_of_pos_right hd' hpos
    have hpr : J.IsPrincipal := ih J hlt hJ0 hJs
    obtain ⟨j, hj⟩ := Submodule.IsPrincipal.principal J
    rw [hJ, hj, Ideal.span_singleton_mul_span_singleton]
    infer_instance

lemma span_ne_bot {R : Type} [CommRing R] {x : R} (hx : x ≠ 0) :
    (span {x} : Ideal R) ≠ ⊥ := by
  intro h
  have hm := Ideal.mem_span_singleton_self x
  rw [h, Ideal.mem_bot] at hm
  exact hx hm

noncomputable def mapIdeal {A B : Type} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] (e : A ≃+* B)
    (I : (Ideal A)⁰) : (Ideal B)⁰ :=
  ⟨I.val.map e.toRingHom, mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩

lemma map_mk' {A B : Type} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] (e : A ≃+* B)
    (I : (Ideal A)⁰) :
    ClassGroup.mulEquiv e (ClassGroup.mk0 I) = ClassGroup.mk0 (mapIdeal e I) :=
  map_mk e I _ rfl

lemma map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain C]
    (e : A ≃+* B) (f : B ≃+* C) (c : ClassGroup A) :
    ClassGroup.mulEquiv f (ClassGroup.mulEquiv e c) = ClassGroup.mulEquiv (e.trans f) c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  simp only [map_mk']
  congr 1
  apply Subtype.ext
  exact Ideal.map_map _ _

lemma fixed_eq_one {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) [Fact p.Prime] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    (c : ClassGroup (𝓞 K))
    (hc : ∀ g : Gal(K/ℚ),
      ClassGroup.mulEquiv ((galRestrict ℤ ℚ K (𝓞 K)) g).toRingEquiv c = c) : c = 1 := by
  classical
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : I.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  let e := IsCyclotomicExtension.Rat.galEquivZMod p K
  by_cases hp : p = 2
  · have hcard : Nat.card Gal(K/ℚ) = 1 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units, hp]
    have : Subsingleton Gal(K/ℚ) := Finite.card_le_one_iff_subsingleton.mp hcard.le
    apply (ClassGroup.mk0_eq_one_iff I.property).mpr
    apply stable_principal p I.val hI
    intro g
    rw [Subsingleton.elim g 1, one_smul]
  have : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K
    (by have := (Fact.out : p.Prime).two_le; omega : 2 < p)
  have : IsCyclic Gal(K/ℚ) := isCyclic_of_injective e.toMonoidHom e.injective
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(K/ℚ))
  let s := ((galRestrict ℤ ℚ K (𝓞 K)) g).toRingEquiv
  have hfix := hc g
  change ClassGroup.mulEquiv s (ClassGroup.mk0 I) = _ at hfix
  rw [map_mk'] at hfix
  obtain ⟨x, y, hx, _, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp hfix
  change span {x} * I.val.map s.toRingHom = span {y} * I.val at hxy
  have hn := absNorm_norm_eq s I.val hI hxy
  obtain ⟨b, hb, hby⟩ := integral_hilbert hg hx hn
  change s b * y = b * x at hby
  let J : Ideal (𝓞 K) := span {b} * I.val
  have hJ : J ≠ ⊥ := mul_ne_zero (span_ne_bot hb) hI
  have hJs : g • J = J := by
    rw [gal_map]
    change J.map s.toRingHom = J
    dsimp [J]
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    apply mul_left_cancel₀ (span_ne_bot hx)
    calc
      span {x} * (span {s b} * I.val.map s.toRingHom) =
          span {s b} * (span {x} * I.val.map s.toRingHom) := by ac_rfl
      _ = span {s b} * (span {y} * I.val) := by rw [hxy]
      _ = span {x} * (span {b} * I.val) := by
        rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, hby, ←
          Ideal.span_singleton_mul_span_singleton]
        ac_rfl
  have hJs' (a : Gal(K/ℚ)) : a • J = J := by
    have hle : Subgroup.zpowers g ≤ MulAction.stabilizer Gal(K/ℚ) J :=
      Subgroup.zpowers_le.mpr hJs
    exact hle (hg a)
  have hpr := stable_principal p J hJ hJs'
  let J' : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩
  have hh : ClassGroup.mk0 I = ClassGroup.mk0 J' := by
    apply ClassGroup.mk0_eq_mk0_iff.mpr
    refine ⟨b, 1, hb, one_ne_zero, ?_⟩
    change J = span {(1 : 𝓞 K)} * J
    simp
  exact hh.trans ((ClassGroup.mk0_eq_one_iff J'.property).mpr hpr)

end OMA484543

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484543.main) := by
  classical
  rintro ⟨p, hp, c, hc, hfixed⟩
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  let R := CyclotomicRing p ℤ ℚ
  have : IsCyclotomicExtension {p} ℚ K :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let : IsIntegralClosure R ℤ K := IsCyclotomicExtension.Rat.cyclotomicRing_isIntegralClosure_of_prime
  let : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain ℤ ℚ K R
  let e : R ≃ₐ[ℤ] 𝓞 K := IsIntegralClosure.equiv ℤ R K (𝓞 K)
  let d := ClassGroup.mulEquiv e.toRingEquiv c
  have hd : d = 1 := by
    apply OMA484543.fixed_eq_one p d
    intro g
    let s := (galRestrict ℤ ℚ K (𝓞 K)) g
    let t := (e.trans s).trans e.symm
    have ht := hfixed t
    have he : t.toRingEquiv.trans e.toRingEquiv = e.toRingEquiv.trans s.toRingEquiv := by
      apply RingEquiv.ext
      intro x
      change e (e.symm (s (e x))) = s (e x)
      exact e.apply_symm_apply _
    change ClassGroup.mulEquiv s.toRingEquiv (ClassGroup.mulEquiv e.toRingEquiv c) = d
    rw [OMA484543.map_comp, ← he, ← OMA484543.map_comp, ht]
  apply hc
  apply (ClassGroup.mulEquiv e.toRingEquiv).injective
  simpa only [map_one] using hd
