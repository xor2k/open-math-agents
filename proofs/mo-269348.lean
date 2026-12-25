import OMAStatements.S_mo_269348

/-!
# Proof: cyclotomic factors and the fixed groups of powers of an endomorphism

Source: https://mathoverflow.net/questions/269348
Credit: @Kay0k1
-/

open Polynomial

private lemma coprime_rat (p : ℤ[X]) (hp : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ p)
    (N : ℕ) (hN : 0 < N) :
    IsCoprime (p.map (Int.castRingHom ℚ)) ((X : ℚ[X]) ^ N - 1) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hN ℚ]
  refine IsCoprime.prod_right fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  refine ((cyclotomic.irreducible_rat hd0).coprime_iff_not_dvd.2 ?_).symm
  intro h
  rw [← map_cyclotomic d (Int.castRingHom ℚ),
    map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic d ℤ)] at h
  exact hp d hd0 h

private lemma bezout_int (p : ℤ[X]) (hp : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ p)
    (N : ℕ) (hN : 0 < N) :
    ∃ (m : ℤ) (a b : ℤ[X]), m ≠ 0 ∧ a * p + b * (X ^ N - 1) = C m := by
  obtain ⟨u, v, huv⟩ := coprime_rat p hp N hN
  obtain ⟨d1, hd1, e1⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨d2, hd2, e2⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  set U := IsLocalization.integerNormalization (nonZeroDivisors ℤ) u
  set V := IsLocalization.integerNormalization (nonZeroDivisors ℤ) v
  have hd10 : d1 ≠ 0 := nonZeroDivisors.ne_zero hd1
  have hd20 : d2 ≠ 0 := nonZeroDivisors.ne_zero hd2
  refine ⟨d1 * d2, C d2 * U, C d1 * V, mul_ne_zero hd10 hd20, ?_⟩
  apply map_injective (Int.castRingHom ℚ) Int.cast_injective
  have e1' : U.map (Int.castRingHom ℚ) = C (d1 : ℚ) * u := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, e1]
    ext i
    simp
  have e2' : V.map (Int.castRingHom ℚ) = C (d2 : ℚ) * v := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, e2]
    ext i
    simp
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_X, Polynomial.map_one, map_C, e1', e2', eq_intCast, Int.cast_mul, Polynomial.map_intCast,
    Polynomial.map_mul, map_intCast]
  linear_combination ((d1 : ℚ[X]) * (d2 : ℚ[X])) * huv

theorem OMA.solution : type_of% @OMA.S_mo_269348.main := by
  intro p
  constructor
  · intro hp N hN
    obtain ⟨m, a, b, hm, hab⟩ := bezout_int p hp N hN
    refine ⟨m, hm, fun G _ s x hpx hsx => ?_⟩
    have h := congrArg (fun q : ℤ[X] => aeval s q x) hab
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one, LinearMap.add_apply,
      Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, hpx, hsx, sub_self,
      map_zero, add_zero] at h
    rw [show (C m : ℤ[X]) = (m : ℤ[X]) from (eq_intCast C m), map_intCast,
      Module.End.intCast_apply] at h
    exact h.symm
  · intro h n hn hdvd
    obtain ⟨m, hm, hG⟩ := h n hn
    set Φ := cyclotomic n ℤ with hΦ
    let s : Module.End ℤ (AdjoinRoot Φ) := LinearMap.mulLeft ℤ (AdjoinRoot.root Φ)
    have hs : ∀ q : ℤ[X], aeval s q 1 = AdjoinRoot.mk Φ q := by
      intro q
      have : aeval s q = LinearMap.mulLeft ℤ (aeval (AdjoinRoot.root Φ) q) := by
        have := aeval_algHom_apply (Algebra.lmul ℤ (AdjoinRoot Φ)) (AdjoinRoot.root Φ) q
        exact this
      rw [this, LinearMap.mulLeft_apply, mul_one, AdjoinRoot.aeval_eq]
    have h1 : aeval s p 1 = 0 := by
      rw [hs, AdjoinRoot.mk_eq_zero]; exact hdvd
    have h2 : (s ^ n) 1 = 1 := by
      have e : (s ^ n) 1 = AdjoinRoot.mk Φ (X ^ n) := by
        rw [← hs, map_pow, aeval_X]
      rw [e, ← sub_eq_zero, ← map_one (AdjoinRoot.mk Φ), ← map_sub, AdjoinRoot.mk_eq_zero]
      exact cyclotomic.dvd_X_pow_sub_one n ℤ
    have h3 := hG (AdjoinRoot Φ) s 1 h1 h2
    have h4 : AdjoinRoot.mk Φ (C m) = 0 := by
      rw [show (C m : ℤ[X]) = (m : ℤ[X]) from (eq_intCast C m), map_intCast]
      rwa [zsmul_eq_mul, mul_one] at h3
    rw [AdjoinRoot.mk_eq_zero] at h4
    have hdeg := natDegree_le_of_dvd h4 (by simpa using hm)
    rw [natDegree_C, hΦ, natDegree_cyclotomic] at hdeg
    exact absurd (Nat.totient_pos.2 hn) (by omega)
