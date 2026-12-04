import OMAStatements.S_oeis_a279048
import Mathlib

open OMA.S_oeis_a279048

lemma one_le_two_pow (k : ℕ) : 1 ≤ 2 ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := one_le_two_pow n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

lemma two_pow_lt_two_pow (k : ℕ) : ∀ j : ℕ, j < k → 2 ^ j < 2 ^ k := by
  induction k with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    intro j hj
    have h1 : 1 ≤ 2 ^ k := one_le_two_pow k
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hjk : j = k
    · rw [hjk]
      omega
    · have hlt : j < k := by omega
      have ih' : 2 ^ j < 2 ^ k := ih j hlt
      omega

lemma two_pow_dvd_two_pow (k : ℕ) : ∀ j : ℕ, j ≤ k → 2 ^ j ∣ 2 ^ k := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · rw [hjk]
    · have hle : j ≤ k := by omega
      obtain ⟨t, ht⟩ := ih j hle
      refine ⟨2 * t, ?_⟩
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
      rw [hpow, ht]
      ring

lemma mul_lt_mul_of_pos_right_nat (a b : ℕ) (hab : a < b) :
    ∀ c : ℕ, 0 < c → a * c < b * c := by
  intro c
  induction c with
  | zero =>
    intro hc
    omega
  | succ c ih =>
    intro _
    have h1 : a * (c + 1) = a * c + a := by ring
    have h2 : b * (c + 1) = b * c + b := by ring
    by_cases hc0 : c = 0
    · simp [hc0, hab]
    · have hc' : 0 < c := by omega
      have ih' : a * c < b * c := ih hc'
      omega

lemma div_mod_exists (n : ℕ) (hn : 0 < n) (m : ℕ) :
    ∃ q r : ℕ, q * n + r = m ∧ r < n := by
  induction m with
  | zero =>
    exact ⟨0, 0, by ring, hn⟩
  | succ m ih =>
    obtain ⟨q, r, hqr, hr⟩ := ih
    by_cases hr1 : r + 1 = n
    · refine ⟨q + 1, 0, ?_, hn⟩
      have h1 : (q + 1) * n + 0 = q * n + n := by ring
      omega
    · refine ⟨q, r + 1, ?_, ?_⟩
      · omega
      · omega

lemma binary_rep_mul (c k : ℕ) (hc : 0 < c) : ∀ m : ℕ, m < 2 ^ k →
    ∃ s : Finset ℕ,
      (∀ d ∈ s, (∃ j : ℕ, j < k ∧ d = 2 ^ j * c) ∧ c ≤ d ∧ d ≤ m * c) ∧
      s.sum (fun d => d) = m * c := by
  induction k with
  | zero =>
    intro m hm
    have h20 : (2 : ℕ) ^ 0 = 1 := rfl
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨∅, ?_, ?_⟩
    · intro d hd
      simp at hd
    · simp
  | succ k ih =>
    intro m hm
    by_cases hmk : m < 2 ^ k
    · obtain ⟨s, hs1, hs2⟩ := ih m hmk
      refine ⟨s, ?_, hs2⟩
      intro d hd
      obtain ⟨⟨j, hj, hdj⟩, hcd, hdm⟩ := hs1 d hd
      exact ⟨⟨j, by omega, hdj⟩, hcd, hdm⟩
    · have hle : 2 ^ k ≤ m := by omega
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have hsub : m - 2 ^ k < 2 ^ k := by omega
      obtain ⟨s, hs1, hs2⟩ := ih (m - 2 ^ k) hsub
      have hnotmem : 2 ^ k * c ∉ s := by
        intro hmem
        obtain ⟨⟨j, hj, hdj⟩, _, _⟩ := hs1 (2 ^ k * c) hmem
        have hlt : 2 ^ j < 2 ^ k := two_pow_lt_two_pow k j hj
        have hmul_lt : 2 ^ j * c < 2 ^ k * c :=
          mul_lt_mul_of_pos_right_nat (2 ^ j) (2 ^ k) hlt c hc
        omega
      have hm_eq : 2 ^ k + (m - 2 ^ k) = m := by omega
      have hm_mul : 2 ^ k * c + (m - 2 ^ k) * c = m * c := by
        calc 2 ^ k * c + (m - 2 ^ k) * c
          _ = (2 ^ k + (m - 2 ^ k)) * c := by ring
          _ = m * c := by rw [hm_eq]
      have h1 : 1 ≤ 2 ^ k := one_le_two_pow k
      have hk_eq : 1 + (2 ^ k - 1) = 2 ^ k := by omega
      have hc_le : c ≤ 2 ^ k * c := by
        have hk_mul : c + (2 ^ k - 1) * c = 2 ^ k * c := by
          calc c + (2 ^ k - 1) * c
            _ = (1 + (2 ^ k - 1)) * c := by ring
            _ = 2 ^ k * c := by rw [hk_eq]
        omega
      refine ⟨insert (2 ^ k * c) s, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact ⟨⟨k, by omega, rfl⟩, hc_le, by omega⟩
        · obtain ⟨⟨j, hj, hdj⟩, hcd, hdm⟩ := hs1 d hd
          exact ⟨⟨j, by omega, hdj⟩, hcd, by omega⟩
      · have hsum : (insert (2 ^ k * c) s).sum (fun d => d) =
            2 ^ k * c + s.sum (fun d => d) := Finset.sum_insert hnotmem
        rw [hsum, hs2]
        exact hm_mul

theorem OMA.solution : type_of% @OMA.S_oeis_a279048.main := by
  intro n hn
  refine ⟨n, ?_⟩
  dsimp [Practical]
  intro m _ hm_le
  obtain ⟨q, r, hqr, hr⟩ := div_mod_exists n hn m
  have hq_le : q ≤ 2 ^ n := by
    by_cases hq : q ≤ 2 ^ n
    · exact hq
    · have hlt : 2 ^ n < q := by omega
      have hmul : 2 ^ n * n < q * n := mul_lt_mul_of_pos_right_nat (2 ^ n) q hlt n hn
      omega
  have h1 : 1 ≤ 2 ^ n := one_le_two_pow n
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hq_lt : q < 2 ^ (n + 1) := by omega
  have hn_lt : n < 2 ^ n := lt_two_pow n
  have hr_lt : r < 2 ^ n := by omega
  have hr1 : r * 1 = r := by ring
  obtain ⟨sq, hsq1, hsq2⟩ := binary_rep_mul n (n + 1) hn q hq_lt
  obtain ⟨sr, hsr1, hsr2⟩ := binary_rep_mul 1 n (by omega) r hr_lt
  have hdisj : Disjoint sq sr := by
    rw [Finset.disjoint_left]
    intro d hdq hdr
    obtain ⟨_, hnd, _⟩ := hsq1 d hdq
    obtain ⟨_, _, hdr_le⟩ := hsr1 d hdr
    omega
  refine ⟨sq ∪ sr, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdq | hdr
    · obtain ⟨⟨j, hj, hdj⟩, _, _⟩ := hsq1 d hdq
      have hle : j ≤ n := by omega
      obtain ⟨t, ht⟩ := two_pow_dvd_two_pow n j hle
      refine ⟨t, ?_⟩
      rw [hdj, ht]
      ring
    · obtain ⟨⟨j, hj, hdj⟩, _, _⟩ := hsr1 d hdr
      have hle : j ≤ n := by omega
      obtain ⟨t, ht⟩ := two_pow_dvd_two_pow n j hle
      refine ⟨t * n, ?_⟩
      rw [hdj, ht]
      ring
  · have hsum : (sq ∪ sr).sum (fun d => d) =
        sq.sum (fun d => d) + sr.sum (fun d => d) := Finset.sum_union hdisj
    rw [hsum, hsq2, hsr2]
    omega
