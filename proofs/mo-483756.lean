import OMAStatements.S_mo_483756
import Mathlib

namespace OMA.P_mo_483756

open Polynomial NumberField

noncomputable abbrev f : ℚ[X] := X ^ 4 - C 2

theorem f_irred : Irreducible f := by
  let g : ℤ[X] := X ^ 4 - C 2
  have hg : g.Monic := by
    apply monic_X_pow_sub_C; norm_num
  have hdeg : g.natDegree = 4 := by
    exact natDegree_X_pow_sub_C
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_two
  have hE : g.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
    apply hg.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro n hn
      rw [hdeg] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp [g]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [g]
  have hirr : Irreducible g := hE.irreducible hP hg.isPrimitive (by rw [hdeg]; norm_num)
  have := (hg.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hirr
  have e : g.map (algebraMap ℤ ℚ) = f := by
    simp only [g, f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rfl
  rwa [e] at this

instance : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f

theorem f_ne_zero : f ≠ 0 := f_irred.ne_zero

instance : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis f_ne_zero).finite

instance : NumberField K where

theorem not_galois : ¬ IsGalois ℚ K := by
  intro hG
  have hN : Normal ℚ K := inferInstance
  have hmin : minpoly ℚ (AdjoinRoot.root f) = f := by
    have hm : f.Monic := by apply monic_X_pow_sub_C; norm_num
    refine (minpoly.eq_of_irreducible_of_monic f_irred ?_ hm).symm
    erw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hs := hN.splits (AdjoinRoot.root f)
  rw [hmin] at hs
  set s : ℝ := Real.sqrt 2 with hs_def
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  set r : ℝ := Real.sqrt s with hr_def
  have hr2 : r ^ 2 = s := Real.sq_sqrt hspos.le
  have hr4 : r ^ 4 = 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, hs2]
  have hroot : eval₂ (algebraMap ℚ ℝ) r f = 0 := by
    simp [hr4]
  let φ : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r hroot
  have h1 := hs.map φ
  rw [Polynomial.map_map] at h1
  have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := Subsingleton.elim _ _
  rw [hcomp] at h1
  have hfR : f.map (algebraMap ℚ ℝ) = (X ^ 2 - C s) * (X ^ 2 + C s) := by
    have : (X ^ 2 - C s) * (X ^ 2 + C s) = X ^ 4 - C (s ^ 2) := by
      rw [C_pow]; ring
    rw [this, hs2]
    simp
  rw [hfR] at h1
  have hgne : (X ^ 2 + C s : ℝ[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_add_C] at this
    simp at this
  have hprodne : ((X ^ 2 - C s) * (X ^ 2 + C s) : ℝ[X]) ≠ 0 := by
    rw [← hfR]
    exact Polynomial.map_ne_zero f_ne_zero
  have h2 : Splits (X ^ 2 + C s : ℝ[X]) := h1.of_dvd hprodne (dvd_mul_left _ _)
  have hdeg : degree (X ^ 2 + C s : ℝ[X]) ≠ 0 := by
    rw [degree_X_pow_add_C (by norm_num)]
    decide
  obtain ⟨x, hx⟩ := h2.exists_eval_eq_zero hdeg
  simp at hx
  nlinarith [sq_nonneg x]

theorem two_ne_zero' (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
  simpa using this

theorem not_irred_of_fac {p : ℕ} [Fact p.Prime] (A B : (ZMod p)[X]) (hA : A.natDegree = 2) (hB : B.natDegree = 2) :
    ¬ Irreducible (A * B) := by
  intro h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have := natDegree_eq_zero_of_isUnit hu; omega

theorem key (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (h : (ZMod p)[X]) (hirr : Irreducible h)
    (hdvd : h ∣ X ^ 4 - C (2 : ZMod p)) (hdeg : h.natDegree ≤ 2)
    (k : ℕ) (hk : p = 8 * k + 5) (h2 : (2 : ZMod p) ^ (4 * k + 2) = -1) : False := by
  have : Fact (Irreducible h) := ⟨hirr⟩
  have hne : h ≠ 0 := hirr.ne_zero
  let pb := AdjoinRoot.powerBasis hne
  have : Module.Finite (ZMod p) (AdjoinRoot h) := pb.finite
  have : Finite (AdjoinRoot h) := Module.finite_of_finite (ZMod p)
  let : Fintype (AdjoinRoot h) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot h) = p ^ h.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  set a := AdjoinRoot.root h with ha
  have ha4 : a ^ 4 = algebraMap (ZMod p) (AdjoinRoot h) 2 := by
    obtain ⟨q, hq⟩ := hdvd
    have := congrArg (aeval a) hq
    rw [map_mul, ha, AdjoinRoot.aeval_eq h, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow,
      aeval_X, aeval_C] at this
    exact sub_eq_zero.mp this
  have hinj := (algebraMap (ZMod p) (AdjoinRoot h)).injective
  have h20 := two_ne_zero' p hp2
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at ha4
    exact h20 (hinj (by rw [← ha4, map_zero]))
  have hpos := hirr.natDegree_pos
  have hone : a ^ (p ^ 2 - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a ha0
    rw [hcard] at this
    rcases (show h.natDegree = 1 ∨ h.natDegree = 2 by omega) with hd | hd
    · rw [hd, pow_one] at this
      have : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        rw [hk]
        have : (8 * k + 5) ^ 2 = (8 * k + 5 - 1) * (8 * k + 5 + 1) + 1 := by
          rw [show 8 * k + 5 - 1 = 8 * k + 4 by omega]; ring
        omega
      rw [this, pow_mul, ‹a ^ (p - 1) = 1›, one_pow]
    · rwa [hd] at this
  have hneg : a ^ (p ^ 2 - 1) = -1 := by
    have : p ^ 2 - 1 = 4 * (4 * k + 2) * (4 * k + 3) := by
      rw [hk]
      have : (8 * k + 5) ^ 2 = 4 * (4 * k + 2) * (4 * k + 3) + 1 := by ring
      omega
    rw [this, pow_mul, pow_mul, ha4, ← map_pow, h2, map_neg, map_one]
    exact Odd.neg_one_pow ⟨2 * k + 1, by ring⟩
  rw [hone] at hneg
  have h11 : (1 : ZMod p) = -1 := hinj (by rw [map_neg, map_one]; exact hneg)
  apply h20
  calc (2 : ZMod p) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← h11]
    _ = 0 := by ring

theorem x4_irred_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Irreducible (X ^ 4 - C (2 : ZMod p)) ↔ p % 8 = 5 := by
  have h20 := two_ne_zero' p hp2
  have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  constructor
  · intro hirr
    by_contra h5
    have hcases : p % 8 = 1 ∨ p % 8 = 7 ∨ p % 8 = 3 := by omega
    rcases hcases with h | h | h
    · obtain ⟨b, hb⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h)
      have hf : (X ^ 4 - C (2 : ZMod p)) = (X ^ 2 - C b) * (X ^ 2 + C b) := by
        rw [hb, map_mul]; ring
      rw [hf] at hirr
      exact not_irred_of_fac _ _ (natDegree_X_pow_sub_C) (natDegree_X_pow_add_C) hirr
    · obtain ⟨b, hb⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h)
      have hf : (X ^ 4 - C (2 : ZMod p)) = (X ^ 2 - C b) * (X ^ 2 + C b) := by
        rw [hb, map_mul]; ring
      rw [hf] at hirr
      exact not_irred_of_fac _ _ (natDegree_X_pow_sub_C) (natDegree_X_pow_add_C) hirr
    · obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr (Or.inr h)
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply h20
        simpa using hc
      have hm1 : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]; omega
      obtain ⟨c', e, hcc, hce⟩ : ∃ c' e : ZMod p, c' * c' = -2 ∧ 2 * c' = e * e := by
        by_cases hs : IsSquare (2 * c)
        · obtain ⟨e, he⟩ := hs
          exact ⟨c, e, hc.symm, he⟩
        · have h2c0 : (2 * c) ≠ 0 := mul_ne_zero h20 hc0
          have hn1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          have e1 : (2 * c) ^ (p / 2) = -1 := by
            rcases ZMod.pow_div_two_eq_neg_one_or_one p h2c0 with h' | h'
            · exact absurd ((ZMod.euler_criterion p h2c0).mpr h') hs
            · exact h'
          have e2 : (-1 : ZMod p) ^ (p / 2) = -1 := by
            rcases ZMod.pow_div_two_eq_neg_one_or_one p hn1 with h' | h'
            · exact absurd ((ZMod.euler_criterion p hn1).mpr h') hm1
            · exact h'
          have hsq : IsSquare (2 * -c) := by
            have hne : (2 * -c) ≠ 0 := mul_ne_zero h20 (neg_ne_zero.mpr hc0)
            rw [ZMod.euler_criterion p hne, show 2 * -c = (-1) * (2 * c) by ring, mul_pow, e1, e2]
            ring
          obtain ⟨e, he⟩ := hsq
          exact ⟨-c, e, by rw [neg_mul_neg]; exact hc.symm, he⟩
      have hf : (X ^ 4 - C (2 : ZMod p)) =
          (C 1 * X ^ 2 + C e * X + C c') * (C 1 * X ^ 2 + C (-e) * X + C c') := by
        have h1 : (C 1 * X ^ 2 + C e * X + C c') * (C 1 * X ^ 2 + C (-e) * X + C c') =
            X ^ 4 + C (2 * c' - e * e) * X ^ 2 + C (c' * c') := by
          simp only [map_sub, map_mul, map_neg, map_one, map_ofNat]; ring
        rw [h1, hcc, hce, sub_self, map_zero, map_neg]; ring
      rw [hf] at hirr
      exact not_irred_of_fac _ _ (natDegree_quadratic one_ne_zero)
        (natDegree_quadratic one_ne_zero) hirr
  · intro h5
    obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
    have hns : ¬ IsSquare (2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_two_iff hp2]; omega
    have h2 : (2 : ZMod p) ^ (4 * k + 2) = -1 := by
      rw [show 4 * k + 2 = p / 2 by omega]
      rcases ZMod.pow_div_two_eq_neg_one_or_one p h20 with h' | h'
      · exact absurd ((ZMod.euler_criterion p h20).mpr h') hns
      · exact h'
    by_contra hirr
    have hmon : (X ^ 4 - C (2 : ZMod p)).Monic := monic_X_pow_sub_C _ (by norm_num)
    have hdeg4 : (X ^ 4 - C (2 : ZMod p)).natDegree = 4 := natDegree_X_pow_sub_C
    have hne1 : (X ^ 4 - C (2 : ZMod p)) ≠ 1 := by
      intro h1; rw [h1, natDegree_one] at hdeg4; omega
    rw [hmon.irreducible_iff_natDegree', hdeg4] at hirr
    obtain ⟨g1, g2, -, hg2, hprod, hdeg⟩ : ∃ g1 g2 : (ZMod p)[X], g1.Monic ∧ g2.Monic ∧
        g1 * g2 = X ^ 4 - C (2 : ZMod p) ∧ g2.natDegree ∈ Finset.Ioc 0 (4 / 2) := by
      by_contra hc
      apply hirr
      refine ⟨hne1, fun f g hf hg he hm => hc ⟨f, g, hf, hg, he, hm⟩⟩
    simp only [Finset.mem_Ioc] at hdeg
    have hnu : ¬ IsUnit g2 := not_isUnit_of_natDegree_pos _ (by omega)
    obtain ⟨hh, hirrh, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg2.ne_zero
    have hle := natDegree_le_of_dvd hdvd hg2.ne_zero
    exact key p hp2 hh hirrh (dvd_trans hdvd (Dvd.intro_left _ hprod)) (by omega) k hk h2

lemma f_monic : f.Monic := by unfold f; monicity!

lemma f_natDegree : f.natDegree = 4 := by unfold f; compute_degree!

noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis f_irred.ne_zero

noncomputable abbrev θ : K := AdjoinRoot.root f

lemma θ_pow : θ ^ 4 = 2 := by
  have h := AdjoinRoot.eval₂_root f
  simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [sub_eq_zero] at h
  rw [h]
  simp

lemma θ_int : IsIntegral ℤ θ :=
  ⟨X ^ 4 - C 2, by monicity!, by simp [θ_pow]⟩

noncomputable def θO : 𝓞 K := ⟨θ, θ_int⟩

lemma θO_coe : ((θO : 𝓞 K) : K) = θ := rfl

lemma θO_pow : θO ^ 4 = 2 := by
  apply RingOfIntegers.coe_injective
  simp only [map_pow, θO_coe, θ_pow, map_ofNat]

lemma minpolyQ : minpoly ℚ θ = f := by
  refine (minpoly.eq_of_irreducible_of_monic f_irred ?_ f_monic).symm
  simp [f, θ_pow]

lemma minpolyZ : minpoly ℤ θO = X ^ 4 - C 2 := by
  rw [← RingOfIntegers.minpoly_coe]
  have e : ((θO : 𝓞 K) : K) = θ := rfl
  rw [e]
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ_int
  rw [minpolyQ] at h
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  exact h.symm.trans (by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rfl)

lemma disc_eq : Algebra.discr ℚ pb.basis = -2048 := by
  rw [Algebra.discr_powerBasis_eq_norm]
  have hg : pb.gen = θ := rfl
  have hfr : Module.finrank ℚ K = 4 := by rw [pb.finrank]; simp [pb, f_natDegree]
  rw [hg, minpolyQ, hfr]
  have hd : aeval θ (derivative f) = algebraMap ℚ K 4 * θ ^ 3 := by
    simp [f]
    left
    norm_num
  have hn : Algebra.norm ℚ θ = -2 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [hg, minpolyQ] at this
    rw [this]
    simp [pb, f]
    norm_num
  rw [hd, map_mul, map_pow, Algebra.norm_algebraMap, hn, hfr]
  norm_num

lemma cond (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (conductor ℤ θO).comap (algebraMap ℤ (𝓞 K)) ⊔ Ideal.span {(p : ℤ)} = ⊤ := by
  have h2048 : (2048 : ℤ) ∈ (conductor ℤ θO).comap (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.mem_comap, mem_conductor_iff]
    intro b
    have hb := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (B := pb)
      (z := (b : K)) θ_int b.2
    rw [disc_eq] at hb
    have hb' : (((2048 : 𝓞 K) * b : 𝓞 K) : K) ∈ Algebra.adjoin ℤ ({θ} : Set K) := by
      have := neg_mem hb
      convert this using 1
      all_goals first
        | rfl
        | (rw [neg_smul, neg_neg, Algebra.smul_def]; push_cast; rfl)
    have himg : Algebra.adjoin ℤ ({θ} : Set K) =
        (Algebra.adjoin ℤ ({θO} : Set (𝓞 K))).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K) := by
      rw [AlgHom.map_adjoin]
      simp [θO_coe]
    rw [himg] at hb'
    obtain ⟨y, hy, hyb⟩ := hb'
    have : y = (2048 : 𝓞 K) * b := RingOfIntegers.coe_injective hyb
    simpa [this] using hy
  have hcop : IsCoprime (2048 : ℤ) (p : ℤ) := by
    have : Nat.Coprime 2048 p := by
      have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm hp2)
      simpa using Nat.Coprime.pow_left 11 h2
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  obtain ⟨u, v, huv⟩ := hcop
  rw [Ideal.eq_top_iff_one, ← huv]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ h2048))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

lemma inert_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (Ideal.span {(p : 𝓞 K)}).IsPrime ↔ Irreducible (X ^ 4 - C (2 : ZMod p)) := by
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [Ideal.map_span]
  let e1 := KummerDedekind.quotMapEquivQuotQuotMap (cond p hp2) (RingOfIntegers.isIntegral θO)
  let e0 : ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  have hg : ((minpoly ℤ θO).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))).map
      (e0 : ℤ ⧸ Ideal.span {(p : ℤ)} →+* ZMod p) = X ^ 4 - C (2 : ZMod p) := by
    rw [minpolyZ, Polynomial.map_map]
    simp
    exact (map_ofNat C 2).symm
  let e2 := Ideal.quotientEquiv
    (Ideal.span {(minpoly ℤ θO).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))})
    (Ideal.span {X ^ 4 - C (2 : ZMod p)}) (Polynomial.mapEquiv e0) (by
      rw [Ideal.map_span, Set.image_singleton]
      congr 2
      exact hg.symm)
  have hne : (X ^ 4 - C (2 : ZMod p)) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [natDegree_X_pow_sub_C] at this
    simp at this
  rw [← hmap, ← Ideal.Quotient.isDomain_iff_prime,
    MulEquiv.isDomain_iff (e1.trans e2).toMulEquiv, Ideal.Quotient.isDomain_iff_prime,
    Ideal.span_singleton_prime hne, ← irreducible_iff_prime]

lemma two_not_inert : ¬ (Ideal.span {(2 : 𝓞 K)}).IsPrime := by
  intro h
  have h4 : θO ^ 4 ∈ Ideal.span {(2 : 𝓞 K)} := by
    rw [θO_pow]; exact Ideal.subset_span rfl
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (h.mem_of_pow_mem 4 h4)
  have h2 : (2 : 𝓞 K) = 16 * z ^ 4 := by rw [← θO_pow, ← hz]; ring
  have h16 : (2 : 𝓞 K) * (8 * z ^ 4) = 2 * 1 := by linear_combination -h2
  have h1 : 8 * z ^ 4 = 1 := mul_left_cancel₀ two_ne_zero h16
  apply h.ne_top
  rw [Ideal.eq_top_iff_one, ← h1]
  exact Ideal.mem_span_singleton'.2 ⟨4 * z ^ 4, by ring⟩

end OMA.P_mo_483756

open OMA.P_mo_483756 Polynomial NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_483756.main := by
  intro H
  have hK := H K
  simp only at hK
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨hgal, -⟩ := hK ⟨5, by norm_num, by
      have := (inert_iff 5 (by norm_num)).2 ((x4_irred_iff 5 (by norm_num)).2 rfl)
      exact_mod_cast this⟩
    ⟨8, by norm_num, {5}, fun p hp => by
      by_cases hp2 : p = 2
      · subst hp2
        constructor
        · intro h
          exact absurd (by exact_mod_cast h) two_not_inert
        · intro h
          exact absurd (Set.mem_singleton_iff.1 h) (by decide)
      · have : Fact p.Prime := ⟨hp⟩
        have e1 := inert_iff p hp2
        have e2 := x4_irred_iff p hp2
        have e3 : p % 8 = 5 ↔ ((p : ZMod 8) ∈ ({5} : Set (ZMod 8))) := by
          rw [Set.mem_singleton_iff, ← ZMod.natCast_mod p 8]
          have : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
          generalize p % 8 = r at this ⊢
          interval_cases r <;> decide
        rw [← e3, ← e2, ← e1]⟩
  exact not_galois hgal
