import OMAStatements.S_mo_286503
open OMA.S_mo_286503

open scoped BigOperators

namespace OMA.S_mo_286503

variable {F : Type*} [Field F]

lemma map_monomial (i : ℕ) (a : F) :
    algebraMap (Polynomial F) (LaurentSeries F) (Polynomial.monomial i a) =
      HahnSeries.single (i : ℤ) a := by
  simp [HahnSeries.ofPowerSeries]
  have h : HahnSeries.toPowerSeries.symm (PowerSeries.monomial i a) =
      HahnSeries.single i a := by
    apply HahnSeries.toPowerSeries.injective
    simp only [RingEquiv.apply_symm_apply]
    ext n
    simp [HahnSeries.toPowerSeries, HahnSeries.coeff_single, PowerSeries.coeff_monomial, eq_comm]
  rw [h]
  simp [HahnSeries.embDomainRingHom]

lemma map_polynomial_to_ratfunc (q : Polynomial F) :
    ((algebraMap (Polynomial F) (RatFunc F) q : RatFunc F) : LaurentSeries F) =
      algebraMap (Polynomial F) (LaurentSeries F) q := by
  exact (@IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) (LaurentSeries F)
    _ _ _ _ (RatFunc.liftAlgebra F (LaurentSeries F)) _ inferInstance q).symm

lemma map_polynomial (q : Polynomial F) :
    algebraMap (Polynomial F) (LaurentSeries F) q =
      ∑ i ∈ q.support, HahnSeries.single (i : ℤ) (q.coeff i) := by
  conv_lhs => rw [q.as_sum_support, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_monomial i (q.coeff i)

lemma coeff_polynomial_mul (q : Polynomial F) (f : LaurentSeries F) (n : ℤ) :
    ((algebraMap (Polynomial F) (LaurentSeries F)) q * f).coeff n =
      ∑ i ∈ q.support, q.coeff i * f.coeff (n - (i : ℤ)) := by
  rw [map_polynomial, Finset.sum_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun _ _ => HahnSeries.coeff_single_mul

lemma coeff_polynomial_vanishes (q : Polynomial F) (n : ℤ) (hn : (q.natDegree : ℤ) < n) :
    ((algebraMap (Polynomial F) (LaurentSeries F)) q).coeff n = 0 := by
  rw [map_polynomial, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ q.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  rw [HahnSeries.coeff_single, if_neg (by omega)]

lemma single_in_ratfunc_image (a : F) (j : ℤ) :
    ∃ r : RatFunc F, (r : LaurentSeries F) = HahnSeries.single j a := by
  cases j with
  | ofNat i =>
    refine ⟨algebraMap (Polynomial F) (RatFunc F) (Polynomial.monomial i a), ?_⟩
    rw [map_polynomial_to_ratfunc, map_monomial]
    rfl
  | negSucc i =>
    let p : Polynomial F := Polynomial.monomial (i + 1) 1
    have hp : (HahnSeries.single ((i + 1 : ℕ) : ℤ) (1 : F) : LaurentSeries F) ≠ 0 := by simp
    refine ⟨algebraMap (Polynomial F) (RatFunc F) (Polynomial.monomial 0 a) /
      algebraMap (Polynomial F) (RatFunc F) p, ?_⟩
    dsimp only [p]
    rw [map_div₀, map_polynomial_to_ratfunc, map_polynomial_to_ratfunc, map_monomial, map_monomial]
    apply (div_eq_iff hp).2
    have h : Int.negSucc i + ((i + 1 : ℕ) : ℤ) = 0 := by omega
    rw [HahnSeries.single_mul_single, mul_one, h]
    rfl

lemma finite_series_in_ratfunc_image (g : LaurentSeries F) (N : ℤ)
    (hN : ∀ n : ℤ, N ≤ n → g.coeff n = 0) :
    ∃ r : RatFunc F, (r : LaurentSeries F) = g := by
  classical
  let s := Finset.Ico g.order N
  choose r hr using fun j : ℤ => single_in_ratfunc_image (g.coeff j) j
  refine ⟨∑ j ∈ s, r j, ?_⟩
  rw [map_sum]
  apply HahnSeries.ext
  funext n
  rw [HahnSeries.coeff_sum]
  simp only [hr, HahnSeries.coeff_single]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hj
    exact if_neg (Ne.symm hj)
  · intro hn
    rw [if_pos rfl]
    by_cases hl : n < g.order
    · exact HahnSeries.coeff_eq_zero_of_lt_order hl
    · apply hN
      by_contra! h
      exact hn (Finset.mem_Ico.mpr ⟨le_of_not_gt hl, h⟩)

end OMA.S_mo_286503

theorem OMA.solution : type_of% @OMA.S_mo_286503.main := by
  intro F _ f
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.denom, RatFunc.denom_ne_zero r, (r.num.natDegree : ℤ) + 1, ?_⟩
    intro n hn
    rw [← coeff_polynomial_mul, ← map_polynomial_to_ratfunc, ← map_mul]
    have hr : r * algebraMap (Polynomial F) (RatFunc F) r.denom =
        algebraMap (Polynomial F) (RatFunc F) r.num := by
      have hden : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 := by
        intro h
        apply RatFunc.denom_ne_zero r
        apply IsFractionRing.injective (Polynomial F) (RatFunc F)
        simpa only [map_zero] using h
      exact (eq_div_iff hden).1 (RatFunc.num_div_denom r).symm
    rw [mul_comm, hr, map_polynomial_to_ratfunc]
    exact coeff_polynomial_vanishes _ _ (by omega)
  · rintro ⟨q, hq, N, hN⟩
    obtain ⟨r, hr⟩ := finite_series_in_ratfunc_image
      (algebraMap (Polynomial F) (LaurentSeries F) q * f) N (by
        intro n hn
        rw [coeff_polynomial_mul]
        exact hN n hn)
    refine ⟨r / algebraMap (Polynomial F) (RatFunc F) q, ?_⟩
    rw [map_div₀, hr, map_polynomial_to_ratfunc]
    have hq' : algebraMap (Polynomial F) (LaurentSeries F) q ≠ 0 := by
      intro h
      apply hq
      apply FaithfulSMul.algebraMap_injective (Polynomial F) (LaurentSeries F)
      simpa only [map_zero] using h
    exact (div_eq_iff hq').2 (mul_comm _ _)
