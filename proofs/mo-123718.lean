import OMAStatements.S_mo_123718
import Mathlib

namespace OMA.P_mo_123718

open OMA.S_mo_123718

private lemma bern_4 : bernoulli 4 = -1 / 30 := by
  have h := bernoulli_eq_bernoulli'_of_ne_one (n := 4) (by norm_num)
  rw [h]; norm_num [bernoulli'_four]

private lemma bern_6 : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.choose_zero_right, Nat.choose_one_right, h0, h1, h2, h3, bern_4, h5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bern_8 : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
  simp only [h0, h1, h2, h3, bern_4, h5, bern_6, h7] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bern_10 : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [h0, h1, h2, h3, bern_4, h5, bern_6, h7, bern_8, h9] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bern_12 : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [h0, h1, h2, h3, bern_4, h5, bern_6, h7, bern_8, h9, bern_10, h11] at h
  norm_num [Nat.choose] at h
  linarith

private lemma perfect_of_mersenne_prime (n : ℕ) (hn : 1 ≤ n)
    (hp : Nat.Prime (2 ^ (2 * n - 1) - 1)) : Nat.Perfect (kmPrefactor n) := by
  unfold kmPrefactor
  have hk : 2 * n - 1 = (2 * n - 2) + 1 := by omega
  rw [hk]
  exact Nat.perfect_iff_sum_divisors_eq_two_mul
    (Nat.mul_pos (Nat.pow_pos (by norm_num)) (by rw [← hk]; exact hp.pos)) |>.mpr (by
    set k := 2 * n - 2
    set p := 2 ^ (k + 1) - 1
    have hp_prime : Nat.Prime p := by
      dsimp only [p, k]
      rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega]
      exact hp
    have hcop : Nat.Coprime (2 ^ k) p := by
      apply Nat.Coprime.pow_left
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        intro hd
        have hpos : 2 ≤ 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this
        have h2d : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
        have h1 : 2 ∣ 1 := by
          have hsub := Nat.dvd_sub h2d hd
          rwa [Nat.sub_sub_self (by omega)] at hsub
        omega)
    have hsig : ArithmeticFunction.sigma 1 (2 ^ k * p) =
        ArithmeticFunction.sigma 1 (2 ^ k) * ArithmeticFunction.sigma 1 p :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [show ∑ d ∈ (2 ^ k * p).divisors, d = ArithmeticFunction.sigma 1 (2 ^ k * p) by
      simp [ArithmeticFunction.sigma_apply]]
    rw [hsig]
    have hs1 : ArithmeticFunction.sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_one, id_eq]
      have hgeom : ∀ r : ℕ, ∑ x ∈ Finset.range (r + 1), 2 ^ x = 2 ^ (r + 1) - 1 := by
        intro r
        induction r with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
          omega
      exact hgeom k
    have hs2 : ArithmeticFunction.sigma 1 p = p + 1 := by
      rw [ArithmeticFunction.sigma_one_apply, hp_prime.divisors]
      rw [Finset.sum_pair hp_prime.ne_one.symm]; omega
    rw [hs1, hs2]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hp1 : p + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel hpos
    rw [hp1, show 2 ^ (k + 1) = 2 ^ k * 2 by rw [pow_succ]]
    change (2 ^ k * 2 - 1) * (2 ^ k * 2) = 2 * (2 ^ k * p)
    have hpeq : 2 ^ k * 2 - 1 = p := by dsimp only [p]; rw [pow_succ]
    rw [hpeq]; ring)

end OMA.P_mo_123718

open OMA.P_mo_123718 OMA.S_mo_123718 in
theorem OMA.solution : type_of% @OMA.S_mo_123718.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    perfect_of_mersenne_prime, ⟨?_, ?_, ?_⟩⟩
  · unfold bPOrder kmPrefactor; rw [show 2 * 2 = 4 by norm_num, bern_4]; norm_num
  · unfold bPOrder kmPrefactor; rw [show 2 * 3 = 6 by norm_num, bern_6]; norm_num
  · unfold bPOrder kmPrefactor; rw [show 2 * 4 = 8 by norm_num, bern_8]; norm_num
  · unfold bPOrder kmPrefactor; rw [show 2 * 5 = 10 by norm_num, bern_10]; norm_num
  · unfold bPOrder kmPrefactor; rw [show 2 * 6 = 12 by norm_num, bern_12]; norm_num
  · unfold jOrder; rw [show 2 * 2 = 4 by norm_num, bern_4]; norm_num
  · unfold jOrder; rw [show 2 * 3 = 6 by norm_num, bern_6]; norm_num
  · unfold jOrder; rw [show 2 * 4 = 8 by norm_num, bern_8]; norm_num
  · unfold jOrder; rw [show 2 * 5 = 10 by norm_num, bern_10]; norm_num
  · unfold jOrder; rw [show 2 * 6 = 12 by norm_num, bern_12]; norm_num
  · unfold bPOrder; rw [show 2 * 2 = 4 by norm_num, bern_4]; norm_num
  · unfold bPOrder; rw [show 2 * 3 = 6 by norm_num, bern_6]; norm_num
  · unfold bPOrder; rw [show 2 * 4 = 8 by norm_num, bern_8]; norm_num
  · unfold bPOrder; rw [show 2 * 5 = 10 by norm_num, bern_10]; norm_num
  · unfold bPOrder; rw [show 2 * 6 = 12 by norm_num, bern_12]; norm_num
  · intro n hn
    have h4dvd : 4 ∣ 2 ^ (2 * n - 2) := by
      have : 2 ^ 2 ∣ 2 ^ (2 * n - 2) := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4dvd _) _,
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _, ?_, ?_⟩
    · apply Nat.Coprime.pow_left
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        intro hd
        have hpos : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2d : 2 ∣ 2 ^ (2 * n - 1) := dvd_pow_self 2 (by omega)
        have h1 : 2 ∣ 1 := by
          have := Nat.dvd_sub h2d hd
          rwa [Nat.sub_sub_self hpos] at this
        omega)
    · unfold kmPrefactor
      have h1 : 4 ≤ 2 ^ (2 * n - 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 7 ≤ 2 ^ (2 * n - 1) - 1 := by
        have : 8 ≤ 2 ^ (2 * n - 1) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      nlinarith
  · exact perfect_of_mersenne_prime 2 (by norm_num) (by norm_num)
  · exact perfect_of_mersenne_prime 3 (by norm_num) (by norm_num)
  · exact perfect_of_mersenne_prime 4 (by norm_num) (by norm_num)
