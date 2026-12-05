import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H2_R1
import Mathlib

open OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1
open scoped BigOperators

lemma erdos396_log_prime_sum_le {Q : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ∣ a) :
    (∑ p ∈ Q, Nat.log 2 p) ≤ Nat.log 2 a := by
  have hsub : Q ⊆ a.primeFactors := by
    intro p hp
    exact (hQ p hp).1.mem_primeFactors (hQ p hp).2 (ne_of_gt ha)
  have hdvd : (∏ p ∈ Q, p) ∣ a :=
    (Finset.prod_dvd_prod_of_subset Q a.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd a)
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc
    (2 : ℕ) ^ (∑ p ∈ Q, Nat.log 2 p) =
        ∏ p ∈ Q, (2 : ℕ) ^ Nat.log 2 p :=
      (Finset.prod_pow_eq_pow_sum Q (Nat.log 2) (2 : ℕ)).symm
    _ ≤ ∏ p ∈ Q, p := by
      have hpoint : ∀ p ∈ Q, (2 : ℕ) ^ Nat.log 2 p ≤ p :=
        fun p hp => Nat.pow_log_le_self 2 (hQ p hp).1.ne_zero
      first
      | exact Finset.prod_le_prod hpoint
      | exact Finset.prod_le_prod' hpoint
    _ ≤ a := Nat.le_of_dvd ha hdvd

lemma erdos396_log_mul_le {M T : ℕ} (hM : 0 < M) (hT : 2 * M ≤ T) :
    Nat.log 2 (M * T) ≤ 2 * Nat.log 2 T := by
  have hpow : T < (2 : ℕ) ^ (Nat.log 2 T + 1) :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two T
  have hMpow : M ≤ (2 : ℕ) ^ Nat.log 2 T := by
    rw [pow_succ] at hpow
    omega
  have hTpos : 0 < T := by omega
  have hprod : M * T < (2 : ℕ) ^ (2 * Nat.log 2 T + 1) := by
    calc
      M * T ≤ 2 ^ Nat.log 2 T * T := Nat.mul_le_mul_right T hMpow
      _ < 2 ^ Nat.log 2 T * 2 ^ (Nat.log 2 T + 1) :=
        Nat.mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 2 ^ (2 * Nat.log 2 T + 1) := by
        rw [← pow_add]
        exact congrArg (fun e : ℕ => (2 : ℕ) ^ e) (by omega)
  exact Nat.le_of_lt_succ
    (Nat.log_lt_of_lt_pow (ne_of_gt (Nat.mul_pos hM hTpos)) hprod)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R6_H2_R1_H2_R1.H2
  intro k s r hs hr
  refine ⟨2 * ((k + 1).factorial * primorial (k + 2)), ?_⟩
  intro T hT M n S P i hi
  have hprimorial : 2 ≤ primorial (k + 2) := by
    simpa only [primorial_two] using
      (primorial_mono (show 2 ≤ k + 2 by omega))
  have hM : k + 2 ≤ M := by
    calc
      k + 2 ≤ (k + 1) * 2 := by omega
      _ ≤ M := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hprimorial
  have hbudget : Nat.log 2 (M * T) ≤ 2 * Nat.log 2 T :=
    erdos396_log_mul_le (by omega) (show 2 * M ≤ T from hT)
  have hprime : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    simp only [P, Finset.mem_filter] at hp
    exact hp.2
  have hrow : ∀ t ∈ S,
      (∑ p ∈ P.filter (fun p => p ∣ n t - i), Nat.log 2 p) ≤ 2 * Nat.log 2 T := by
    intro t ht
    have htT : t < T := by
      simp only [S, Finset.mem_filter, Finset.mem_range] at ht
      exact ht.1
    have hlower : M ≤ M * (t + 1) := by
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left M (show 1 ≤ t + 1 by omega))
    have hpos : 0 < n t - i := by
      change 0 < M * (t + 1) - 1 - i
      omega
    have hupper : n t - i ≤ M * T := by
      change M * (t + 1) - 1 - i ≤ M * T
      exact (Nat.sub_le _ _).trans
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left M (Nat.succ_le_of_lt htT)))
    calc
      (∑ p ∈ P.filter (fun p => p ∣ n t - i), Nat.log 2 p) ≤ Nat.log 2 (n t - i) := by
        apply erdos396_log_prime_sum_le hpos
        intro p hp
        obtain ⟨hpP, hpdvd⟩ := Finset.mem_filter.mp hp
        exact ⟨hprime p hpP, hpdvd⟩
      _ ≤ Nat.log 2 (M * T) := Nat.log_mono_right hupper
      _ ≤ 2 * Nat.log 2 T := hbudget
  calc
    (∑ p ∈ P, Nat.log 2 p * (S.filter fun t => p ∣ n t - i).card) =
        ∑ p ∈ P, ∑ t ∈ S, if p ∣ n t - i then Nat.log 2 p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      calc
        Nat.log 2 p * (S.filter fun t => p ∣ n t - i).card =
            ∑ t ∈ S.filter (fun t => p ∣ n t - i), Nat.log 2 p := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
          exact Nat.mul_comm _ _
        _ = _ := Finset.sum_filter _ _
    _ = ∑ t ∈ S, ∑ p ∈ P, if p ∣ n t - i then Nat.log 2 p else 0 :=
      Finset.sum_comm
    _ = ∑ t ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n t - i), Nat.log 2 p := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (Finset.sum_filter _ _).symm
    _ ≤ ∑ _t ∈ S, 2 * Nat.log 2 T := Finset.sum_le_sum hrow
    _ = (2 * Nat.log 2 T) * S.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_comm _ _
