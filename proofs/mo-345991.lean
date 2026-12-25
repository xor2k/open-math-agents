import OMAStatements.S_mo_345991
import Mathlib

open OMA.S_mo_345991

private lemma prod_chern_coeffs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    let P : Polynomial ℤ := ∏ j ∈ s, (1 + Polynomial.C (f j) * Polynomial.X)
    P.coeff 0 = 1 ∧ P.coeff 1 = ∑ j ∈ s, f j ∧
      2 * P.coeff 2 + ∑ j ∈ s, f j ^ 2 = (∑ j ∈ s, f j) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set Q : Polynomial ℤ := ∏ j ∈ s, (1 + Polynomial.C (f j) * Polynomial.X)
    have hmul : (1 + Polynomial.C (f a) * Polynomial.X) * Q =
        Q + Polynomial.C (f a) * (Polynomial.X * Q) := by ring
    rw [hmul]
    refine ⟨?_, ?_, ?_⟩
    · simp [Polynomial.coeff_add, ih.1]
    · simp [Polynomial.coeff_add, Polynomial.coeff_X_mul, ih.1, ih.2.1]; ring
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [ih.2.1]
      linarith [ih.2.2]

theorem OMA.solution : type_of% @OMA.S_mo_345991.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) U(1)^n -> SU(n+1)
    intro n z hz
    have hprod : ‖∏ i : Fin n, z i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => hz i
    have hne : (∏ i : Fin n, z i) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hprod; norm_num at hprod
    exact ⟨by rw [norm_inv, hprod, inv_one], mul_inv_cancel₀ hne⟩
  · -- (2) Chern polynomial coefficients and Newton identity for c_1 = 0
    intro n t
    dsimp only
    set t' : Fin (n + 1) → ℤ := Fin.snoc t (-∑ i : Fin n, t i)
    have hsum : ∑ j : Fin (n + 1), t' j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [t']
    have hc := prod_chern_coeffs Finset.univ t'
    dsimp only at hc
    refine ⟨hsum, hc.1, ?_, ?_⟩
    · rw [hc.2.1, hsum]
    · rw [hc.2.2, hsum]; norm_num
  · -- (3) 2 is a unit mod odd prime p
    intro p hp hne
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd).symm
    have h2 : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := by norm_num
    rw [h2]
    exact (ZMod.isUnit_iff_coprime 2 p).mpr hcop
  · -- (4) i = p^t - 1 <-> i + 1 = p^t
    intro p i hp
    constructor
    · rintro ⟨t, ht⟩
      have hpos : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
      exact ⟨t, by omega⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by omega⟩
  · -- (5) 2 + 1 = p^t <-> p = 3 for prime p
    intro p hp
    constructor
    · rintro ⟨t, ht⟩
      have ht_ne : t ≠ 0 := by
        intro h0; subst h0; norm_num at ht
      have hdvd : p ∣ 3 := by
        rw [show (3 : ℕ) = p ^ t by omega]
        exact dvd_pow_self p ht_ne
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd
    · rintro rfl; exact ⟨1, by norm_num⟩
