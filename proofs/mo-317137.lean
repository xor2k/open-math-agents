import OMAStatements.S_mo_317137
open OMA.S_mo_317137
open Polynomial

private lemma degree_bound {p q : Polynomial ℂ} {b : RatFunc ℂ}
    (hp : Squarefree p) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (h : (algebraMap (Polynomial ℂ) (RatFunc ℂ)) p * b ^ 2 =
      (algebraMap (Polynomial ℂ) (RatFunc ℂ)) q) : p.natDegree ≤ q.natDegree := by
  let baseMap := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have inj := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  have hd : baseMap b.denom ≠ 0 := by
    exact fun hz => b.denom_ne_zero (inj (hz.trans (map_zero baseMap).symm))
  have hb : b ≠ 0 := by
    intro hz
    subst b
    apply hq0
    apply inj
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, map_zero] using h.symm
  have he : q * b.denom ^ 2 = p * b.num ^ 2 := by
    apply inj
    simp only [map_mul, map_pow]
    have hc : b * baseMap b.denom = baseMap b.num :=
      (eq_div_iff hd).mp b.num_div_denom.symm
    calc
      baseMap q * baseMap b.denom ^ 2 =
          baseMap p * (b * baseMap b.denom) ^ 2 := by rw [← h, mul_pow, mul_assoc]
      _ = _ := by rw [hc]
  have hdvd : b.denom ^ 2 ∣ p := by
    apply (b.isCoprime_num_denom.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_left _ _
  have hu : IsUnit b.denom := hp _ (by simpa only [pow_two] using hdvd)
  have hdeg := congrArg natDegree he
  rw [natDegree_mul hq0 (pow_ne_zero _ b.denom_ne_zero),
    natDegree_mul hp0 (pow_ne_zero _ (RatFunc.num_ne_zero hb)),
    natDegree_pow, natDegree_pow, natDegree_eq_zero_of_isUnit hu] at hdeg
  omega

private lemma quadratic_irreducible {p : Polynomial ℂ} (hp : Squarefree p)
    (hdeg : 0 < p.natDegree) :
    Irreducible (X ^ 2 - C ((algebraMap (Polynomial ℂ) (RatFunc ℂ)) p)) := by
  let baseMap := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hp0 : p ≠ 0 := by
    intro hz
    simp [hz] at hdeg
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    decide
  intro b hb
  have he : b ^ 2 = baseMap p := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hb
  have hb0 : b ≠ 0 := by
    intro hz
    have hh := he.symm
    rw [hz, zero_pow (by decide : 2 ≠ 0), ← map_zero baseMap] at hh
    exact hp0 (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) hh)
  have hh : baseMap p * b⁻¹ ^ 2 = baseMap 1 := by
    rw [← he, map_one, ← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  have hc := degree_bound hp hp0 one_ne_zero hh
  simp at hc
  omega

private def quadraticMinusOne (K : Type*) [Field K] : rootsOfUnity 2 K :=
  ⟨-1, (mem_rootsOfUnity' 2 _).2 (by simp)⟩

private lemma quadratic_neg_root (K : Type*) [Field K] (a : K) :
    autAdjoinRootXPowSubC 2 a (quadraticMinusOne K)
      (AdjoinRoot.root (X ^ 2 - C a)) = -AdjoinRoot.root (X ^ 2 - C a) := by
  simp [autAdjoinRootXPowSubC, autAdjoinRootXPowSubCHom, quadraticMinusOne]

private lemma quadratic_coordinates (K : Type*) [Field K] (a : K)
    (f : AdjoinRoot (X ^ 2 - C a)) :
    ∃ c b : K, f = algebraMap K (AdjoinRoot (X ^ 2 - C a)) c +
      algebraMap K (AdjoinRoot (X ^ 2 - C a)) b * AdjoinRoot.root (X ^ 2 - C a) := by
  let p : Polynomial K := X ^ 2 - C a
  have hp : p ≠ 0 := (monic_X_pow_sub_C a (by decide : 2 ≠ 0)).ne_zero
  let P := AdjoinRoot.powerBasis hp
  have hdim : P.dim = 2 := (AdjoinRoot.powerBasis_dim hp).trans natDegree_X_pow_sub_C
  let B := P.basis.reindex (finCongr hdim)
  have hB (i : Fin 2) : B i = AdjoinRoot.root p ^ (i : ℕ) := by
    simp [B, P, AdjoinRoot.powerBasis_gen]
  have h := B.sum_repr f
  rw [Fin.sum_univ_two, hB, hB] at h
  refine ⟨B.repr f 0, B.repr f 1, ?_⟩
  simpa [Algebra.smul_def] using h.symm

private lemma quadratic_root_sq (K : Type*) [Field K] (a : K) :
    AdjoinRoot.root (X ^ 2 - C a) ^ 2 =
      algebraMap K (AdjoinRoot (X ^ 2 - C a)) a := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C a)
  simpa [AdjoinRoot.algebraMap_eq, sub_eq_zero] using h

private lemma quadratic_antivariant (K : Type*) [Field K] [CharZero K] (a : K)
    (ha : Irreducible (X ^ 2 - C a))
    (f : AdjoinRoot (X ^ 2 - C a))
    (hf : autAdjoinRootXPowSubC 2 a (quadraticMinusOne K) f = -f) :
    ∃ b : K, f = algebraMap K (AdjoinRoot (X ^ 2 - C a)) b *
      AdjoinRoot.root (X ^ 2 - C a) := by
  let _ : Fact (Irreducible (X ^ 2 - C a)) := ⟨ha⟩
  obtain ⟨c, b, hr⟩ := quadratic_coordinates K a f
  rw [hr, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, quadratic_neg_root] at hf
  have hh : algebraMap K (AdjoinRoot (X ^ 2 - C a)) (c + c) = 0 := by
    rw [map_add]
    linear_combination hf
  have hc : c + c = 0 := by
    apply (algebraMap K (AdjoinRoot (X ^ 2 - C a))).injective
    simpa only [map_zero] using hh
  have hc0 : c = 0 := by linear_combination (1 / 2 : K) * hc
  exact ⟨b, by simpa [hc0] using hr⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317137.main) := by
  intro h
  let baseMap := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let p : Polynomial ℂ := X ^ 4 - C 1
  have hpdeg : p.natDegree = 4 := natDegree_X_pow_sub_C
  have hp0 : p ≠ 0 := by
    intro hz
    simp [hz] at hpdeg
  have hp : Squarefree p :=
    (separable_X_pow_sub_C (n := 4) (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  let a := baseMap p
  have ha0 : a ≠ 0 := by
    intro hz
    exact hp0 (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
      (hz.trans (map_zero baseMap).symm))
  have ha : Irreducible (X ^ 2 - C a) := quadratic_irreducible hp (by omega)
  have hdiv : (2 : ℤ) ∣ a.intDegree := by
    change (2 : ℤ) ∣ (baseMap p).intDegree
    rw [RatFunc.intDegree_polynomial, hpdeg]
    norm_num
  obtain ⟨f, hf, q, hq, hpow⟩ := h 2 a (by decide) ha0 ha hdiv ⟨1, by decide⟩
  have hneg : autAdjoinRootXPowSubC 2 a (quadraticMinusOne (RatFunc ℂ)) f = -f := by
    simpa [quadraticMinusOne] using hf (quadraticMinusOne (RatFunc ℂ))
  obtain ⟨b, hb⟩ := quadratic_antivariant (RatFunc ℂ) a ha f hneg
  let _ : Fact (Irreducible (X ^ 2 - C a)) := ⟨ha⟩
  have he : baseMap p * b ^ 2 = baseMap q := by
    apply (algebraMap (RatFunc ℂ) (CoverField 2 a)).injective
    rw [← hpow, hb, mul_pow, quadratic_root_sq, map_mul, map_pow, mul_comm]
  have hq0 : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  have hc := degree_bound hp hp0 hq0 he
  rw [hpdeg, hq] at hc
  omega
