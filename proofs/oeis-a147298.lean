import OMAStatements.S_oeis_a147298

namespace OMA.Helper147298
open OMA.S_oeis_a147298

lemma rad_mul {a b : ℕ} (h : a.Coprime b) : rad (a*b) = rad a * rad b := by
  unfold rad; rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]

lemma rad_one : rad 1 = 1 := by simp [rad]

lemma scan_le (n : ℕ) : ∀ k, scan n k ≤ rad (n-1) ∧
    ∀ i, 1 ≤ i → i ≤ k → i.Coprime n → scan n k ≤ rad i * rad (n-i) := by
  intro k
  induction k with
  | zero => exact ⟨le_refl _, fun i h1 h2 _ => by omega⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [scan]
    split_ifs with hc
    · refine ⟨le_trans (min_le_left _ _) h1, fun i hi1 hi2 hic => ?_⟩
      rcases Nat.lt_or_ge i (k+1) with h | h
      · exact le_trans (min_le_left _ _) (h2 i hi1 (by omega) hic)
      · have : i = k+1 := by omega
        subst this; exact min_le_right _ _
    · refine ⟨h1, fun i hi1 hi2 hic => ?_⟩
      rcases Nat.lt_or_ge i (k+1) with h | h
      · exact h2 i hi1 (by omega) hic
      · have : i = k+1 := by omega
        subst this; exact absurd hic hc

lemma scan_ex (n : ℕ) : ∀ k, ∃ i, 1 ≤ i ∧ i ≤ max k 1 ∧ i.Coprime n ∧
    scan n k = rad i * rad (n-i) := by
  intro k
  induction k with
  | zero => exact ⟨1, le_refl _, by simp, Nat.coprime_one_left n, by simp [scan, rad_one]⟩
  | succ k ih =>
    obtain ⟨i, h1, h2, h3, h4⟩ := ih
    simp only [scan]
    split_ifs with hc
    · rcases min_choice (scan n k) (rad (k+1) * rad (n-(k+1))) with h | h
      · exact ⟨i, h1, by omega, h3, by rw [h, h4]⟩
      · exact ⟨k+1, by omega, by omega, hc, h⟩
    · exact ⟨i, h1, by omega, h3, h4⟩

lemma radval (n m : ℕ) (hm : m ≤ n) (hc : m.Coprime n) :
    rad (m * (n-m) * n) = rad n * (rad m * rad (n-m)) := by
  have h1 : m.Coprime (n-m) := (Nat.coprime_sub_self_right hm).mpr hc
  have h2 : (n-m).Coprime n := (Nat.coprime_self_sub_left hm).mpr hc
  have h3 : (m * (n-m)).Coprime n := Nat.Coprime.mul_left hc h2
  rw [rad_mul h3, rad_mul h1]; ring

end OMA.Helper147298

open OMA.S_oeis_a147298 OMA.Helper147298 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147298.main := by
  intro n hn
  unfold a147298
  apply le_antisymm
  · obtain ⟨i, h1, h2, h3, h4⟩ := scan_ex n (n/2)
    apply Finset.min'_le
    rw [Finset.mem_image]
    refine ⟨i, ?_, ?_⟩
    · unfold splits
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, h3⟩
    · rw [radval n i (by omega) h3, h4]
  · apply Finset.le_min'
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    unfold splits at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hm1, hm2, hm3⟩ := hm
    rw [radval n m (by omega) hm3]
    apply Nat.mul_le_mul_left
    obtain ⟨_, hle⟩ := scan_le n (n/2)
    rcases Nat.lt_or_ge (n/2) m with h | h
    · have hc : (n-m).Coprime n := (Nat.coprime_self_sub_left (by omega)).mpr hm3
      have := hle (n-m) (by omega) (by omega) hc
      rwa [Nat.sub_sub_self (by omega), mul_comm (rad (n-m))] at this
    · exact hle m hm2 h hm3
