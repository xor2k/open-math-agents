import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-! Write n = 2^k m with m odd. The unitary divisor sum is multiplicative and equals 1 + p^a
on a prime power, so a unitary perfect n satisfies (1 + 2^k) ∏_{p | m} (1 + p^a) = 2^(k+1) m.
Dividing by m gives the product identity; cancelling q^a, which is coprime to 1 + q^a, gives the
divisibility; comparing 2-adic valuations gives ∑_{p | m} v_2(1 + p^a) = k + 1, and each term
is at least 1, at least 2 when a = 1 and p ≡ 3 (mod 4), at least 3 when a = 1 and p ≡ 7 (mod 8). -/
namespace A7E1052U
theorem usig_mul_of_coprime {x y : ℕ} (hxy : Nat.Coprime x y) :
    (∑ d ∈ (x * y).divisors, if Nat.Coprime d (x * y / d) then d else 0) =
      (∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0) *
        (∑ d ∈ y.divisors, if Nat.Coprime d (y / d) then d else 0) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image (fun u hu v hv huv =>
    hxy.mul_injOn_divisors hu hv huv), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hax := (Nat.mem_divisors.mp ha).1
  have hby := (Nat.mem_divisors.mp hb).1
  have e1 : Nat.Coprime a (y / b) :=
    (hxy.coprime_dvd_left hax).coprime_dvd_right (Nat.div_dvd_of_dvd hby)
  have e2 : Nat.Coprime b (x / a) :=
    (hxy.symm.coprime_dvd_left hby).coprime_dvd_right (Nat.div_dvd_of_dvd hax)
  have key : Nat.Coprime (a * b) (x * y / (a * b)) ↔
      Nat.Coprime a (x / a) ∧ Nat.Coprime b (y / b) := by
    rw [← Nat.div_mul_div_comm hax hby, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, e1⟩, ⟨e2, h.2⟩⟩⟩
  by_cases h1 : Nat.Coprime a (x / a) <;> by_cases h2 : Nat.Coprime b (y / b)
  · rw [if_pos (key.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
  · rw [if_neg (fun h => h2 (key.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (key.mp h).1), if_neg h1, zero_mul]

theorem usig_one : (∑ d ∈ (1 : ℕ).divisors, if Nat.Coprime d (1 / d) then d else 0) = 1 := by
  simp

theorem usig_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (∑ d ∈ (p ^ k).divisors, if Nat.Coprime d (p ^ k / d) then d else 0) = 1 + p ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∀ i ∈ Finset.range j,
      (if Nat.Coprime (p ^ (i + 1)) (p ^ (j + 1) / p ^ (i + 1)) then p ^ (i + 1) else 0) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by omega), Nat.coprime_self]
    exact hp.one_lt.ne'
  rw [Finset.sum_congr rfl hmid, Nat.div_self (pow_pos hp.pos _)]
  simp

theorem usig_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  refine (Nat.multiplicative_factorization
    (fun m => ∑ d ∈ m.divisors, if Nat.Coprime d (m / d) then d else 0)
    (fun x y hxy => usig_mul_of_coprime hxy) usig_one hn).trans ?_
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => usig_prime_pow (Nat.prime_of_mem_primeFactors hp) ?_
  exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)

theorem usig_of_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ d ∈ n.divisors, if Nat.Coprime d (n / d) then d else 0) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.properDivisors.filter (fun d => Nat.Coprime d (n / d)) =
      Erdos1052.properUnitaryDivisors n := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, hlt⟩, hc⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
    · rintro ⟨⟨-, hlt⟩, hd, hc⟩
      exact ⟨⟨hd, hlt⟩, hc⟩
  rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
    ← Finset.sum_filter, hset, hs,
    Nat.div_self hpos, if_pos (Nat.coprime_one_right n)]
  ring

theorem balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← usig_eq_prod h.2.ne']
  exact usig_of_perfect h

end A7E1052U

namespace UP1052

open Finset

theorem main_core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hk1 : 1 ≤ n.factorization 2) :
    ((∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ n.factorization 2 / ((2 : ℚ) ^ n.factorization 2 + 1)) ∧
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ n.factorization 2) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) ∧
    ((n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      n.factorization 2 + 1)) := by
  have hpos := hn.2
  set k := n.factorization 2 with hk
  set S := n.primeFactors.erase 2 with hS
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hbal := A7E1052U.balance_eq hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hself : n = 2 ^ k * ∏ p ∈ S, p ^ n.factorization p := by
    have h := Nat.prod_factorization_pow_eq_self hpos.ne'
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ h2mem] at h
    exact h.symm
  set M := ∏ p ∈ S, p ^ n.factorization p with hM
  set Pr := ∏ p ∈ S, (1 + p ^ n.factorization p) with hPr
  have hmemS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rw [hS, Finset.mem_erase] at hp
    exact ⟨Nat.prime_of_mem_primeFactors hp.2, hp.1⟩
  have hbal2 : (1 + 2 ^ k) * Pr = 2 ^ (k + 1) * M := by
    rw [hbal, hself, pow_succ]; ring
  have hMpos : 0 < M := by
    rw [hM]; exact Finset.prod_pos fun p hp => pow_pos (hmemS p hp).1.pos _
  refine ⟨?_, ?_, ?_⟩
  · -- product identity
    have hq : ∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = (Pr : ℚ) / (M : ℚ) := by
      rw [hPr, hM]
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : ((p : ℚ) ^ n.factorization p) ≠ 0 := by
        have := (hmemS p hp).1.pos
        positivity
      field_simp
      ring
    rw [hq]
    have hbq : ((1 + 2 ^ k : ℕ) : ℚ) * (Pr : ℚ) = ((2 ^ (k + 1) * M : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, hbal2]
    push_cast at hbq
    have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have h20 : (2 : ℚ) ^ k + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hM0 h20]
    rw [pow_succ] at hbq
    linear_combination hbq
  · intro q hqS
    have hPr' : Pr = (1 + q ^ n.factorization q) *
        ∏ r ∈ S.erase q, (1 + r ^ n.factorization r) := (Finset.mul_prod_erase _ _ hqS).symm
    have hMq : q ^ n.factorization q ∣ M := Finset.dvd_prod_of_mem _ hqS
    have hd : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) *
        ((1 + 2 ^ k) * ∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) := by
      have : (1 + q ^ n.factorization q) *
          ((1 + 2 ^ k) * ∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) = 2 ^ (k + 1) * M := by
        rw [← hbal2, hPr']; ring
      rw [this]
      exact Dvd.dvd.mul_left hMq _
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [Nat.coprime_add_self_right]
      exact Nat.coprime_one_right _
    exact hcop.dvd_of_dvd_mul_left hd
  · -- 2-adic count
    have hne : ∀ p ∈ S, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    have hModd : Odd M := Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun p hp => ((hmemS p hp).1.odd_of_ne_two (hmemS p hp).2).pow)
    have h2M : M.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by
        obtain ⟨c, hc⟩ := hModd; omega)
    have h2k : (1 + 2 ^ k).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      obtain ⟨c, hc⟩ : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      omega
    have hsum : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 = k + 1 := by
      have h := congrArg (fun x => x.factorization 2) hbal2
      rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hne),
        Nat.factorization_mul (by positivity) hMpos.ne', Nat.factorization_prod hne,
        Nat.prime_two.factorization_pow] at h
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_eq_same, h2k,
        h2M] at h
      omega
    rw [Finset.card_eq_sum_ones, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpp, hp2⟩ := hmemS p hp
    have hx : 1 + p ^ n.factorization p ≠ 0 := by omega
    have hle : ∀ j, 2 ^ j ∣ 1 + p ^ n.factorization p →
        j ≤ (1 + p ^ n.factorization p).factorization 2 :=
      fun j hj => (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hj
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    obtain ⟨c, hc⟩ := hodd
    have h1 := hle 1 ⟨c + 1, by rw [hc, pow_one]; ring⟩
    split_ifs with h3 h7 h7
    · have := hle 3 (by rw [h7.1, pow_one]; show (8 : ℕ) ∣ 1 + p; omega)
      omega
    · have := hle 2 (by rw [h3.1, pow_one]; show (4 : ℕ) ∣ 1 + p; omega)
      omega
    · exfalso; omega
    · omega

end UP1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro n hn _ _ _ _ hv _ _ _ _ _
  have h := UP1052.main_core n hn (by rw [Nat.factorization_def n Nat.prime_two]; omega)
  rw [Nat.factorization_def n Nat.prime_two] at h
  exact h
