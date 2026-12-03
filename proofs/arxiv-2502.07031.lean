import OMAStatements.S_arxiv_2502_07031
import Mathlib

open OMA.S_arxiv_2502_07031

lemma sylvester_ge_two (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => decide
  | succ j ih =>
    simp only [sylvester]
    have h1 : 1 ≤ sylvester j - 1 := by omega
    have h2 : 2 * 1 ≤ sylvester j * (sylvester j - 1) := Nat.mul_le_mul ih h1
    omega

lemma sylvester_pos (n : ℕ) : 0 < sylvester n := by
  have := sylvester_ge_two n
  omega

lemma d2_pos (n : ℕ) : 1 ≤ d2 n := by
  simp only [d2]
  have := sylvester_ge_two n
  omega

lemma d2_eq_prod (n : ℕ) : d2 n = ∏ i ∈ Finset.range n, sylvester i := by
  induction n with
  | zero =>
    simp [d2, sylvester]
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp only [d2, sylvester, Nat.add_sub_cancel]
    exact Nat.mul_comm _ _

lemma sylvester_dvd_d2 {n i : ℕ} (hi : i < n) : sylvester i ∣ d2 n := by
  rw [d2_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)

lemma sum_d2_div_sylvester (n : ℕ) :
    ∑ i ∈ Finset.range n, d2 n / sylvester i = d2 n - 1 := by
  induction n with
  | zero =>
    simp [d2, sylvester]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hd2_succ : d2 (j + 1) = sylvester j * d2 j := by
      simp only [d2, sylvester]
      omega
    have hsum : ∑ i ∈ Finset.range j, d2 (j + 1) / sylvester i =
        sylvester j * ∑ i ∈ Finset.range j, d2 j / sylvester i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < j := Finset.mem_range.mp hi
      rw [hd2_succ, Nat.mul_div_assoc _ (sylvester_dvd_d2 hi')]
    have hlast : d2 (j + 1) / sylvester j = d2 j := by
      rw [hd2_succ, Nat.mul_div_right _ (sylvester_pos j)]
    rw [hsum, hlast, ih]
    have hs : 1 ≤ sylvester j := sylvester_pos j
    have hd : 1 ≤ d2 j := d2_pos j
    have h_eq : d2 j + 1 = sylvester j := by
      simp only [d2]
      have := sylvester_ge_two j
      omega
    have hd2_succ_pos : 1 ≤ d2 (j + 1) := d2_pos (j + 1)
    zify [hd, hd2_succ_pos]
    have h_eq_z : (d2 j : ℤ) + 1 = (sylvester j : ℤ) := by exact_mod_cast h_eq
    have hd2_succ_z : (d2 (j + 1) : ℤ) = (sylvester j : ℤ) * (d2 j : ℤ) := by exact_mod_cast hd2_succ
    linarith

lemma d1_eq_two_d2 (n : ℕ) : d1 n = 2 * d2 (n - 1) := by
  simp only [d1, d2]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_07031.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have hdvd2 : ∀ i < n, sylvester i ∣ d2 n := fun i hi => sylvester_dvd_d2 hi
    have hsum2_aux : ∑ i ∈ Finset.range n, d2 n / sylvester i = d2 n - 1 :=
      sum_d2_div_sylvester n
    have hsum1 : ∑ i ∈ Finset.range (n + 1), w1 n i = d1 n := by
      have hn_eq : n + 1 = (n - 1) + 2 := by omega
      rw [hn_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have hw_n : w1 n (n - 1 + 1) = 1 := by
        simp only [w1]
        split_ifs with h
        · omega
        · rfl
      have hw_n1 : w1 n (n - 1) = 1 := by
        simp only [w1]
        split_ifs with h
        · omega
        · rfl
      have hsum_pre : ∑ i ∈ Finset.range (n - 1), w1 n i =
          2 * ∑ i ∈ Finset.range (n - 1), d2 (n - 1) / sylvester i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < n - 1 := Finset.mem_range.mp hi
        simp only [w1, show i + 2 ≤ n by omega, ↓reduceIte]
        rw [d1_eq_two_d2 n, Nat.mul_div_assoc _ (sylvester_dvd_d2 hi')]
      rw [hw_n, hw_n1, hsum_pre, sum_d2_div_sylvester (n - 1), d1_eq_two_d2 n]
      have hd := d2_pos (n - 1)
      omega
    have hdvd_w1 : ∀ i ≤ n, w1 n i ∣ d1 n := by
      intro i hi
      simp only [w1]
      split_ifs with h
      · exact Nat.div_dvd_of_dvd (by
          rw [d1_eq_two_d2 n]
          exact dvd_mul_of_dvd_right (sylvester_dvd_d2 (by omega)) 2)
      · exact one_dvd _
    have hsum2 : ∑ i ∈ Finset.range (n + 1), w2 n i = d2 n := by
      rw [Finset.sum_range_succ]
      have hw_n : w2 n n = 1 := by simp [w2]
      have hsum_pre : ∑ i ∈ Finset.range n, w2 n i =
          ∑ i ∈ Finset.range n, d2 n / sylvester i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < n := Finset.mem_range.mp hi
        simp [w2, hi']
      rw [hw_n, hsum_pre, hsum2_aux]
      have hd := d2_pos n
      omega
    have hdvd_w2 : ∀ i ≤ n, w2 n i ∣ d2 n := by
      intro i hi
      simp only [w2]
      split_ifs with h
      · exact Nat.div_dvd_of_dvd (sylvester_dvd_d2 h)
      · exact one_dvd _
    exact ⟨hdvd2, hsum2_aux, hsum1, hdvd_w1, hsum2, hdvd_w2⟩
  · decide
