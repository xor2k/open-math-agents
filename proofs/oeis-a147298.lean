import OMAStatements.S_oeis_a147298

open OMA.S_oeis_a147298

private theorem rad_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    rad (a * b) = rad a * rad b := by
  simpa only [rad, ← Nat.radical_eq_prod_primeFactors] using
    UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp h)

private theorem rad_split {n m : ℕ} (hmn : m ≤ n) (hc : m.Coprime n) :
    rad (m * (n - m) * n) = rad n * (rad m * rad (n - m)) := by
  have hsub : (n - m).Coprime n := (Nat.coprime_self_sub_left hmn).2 hc
  rw [rad_mul_of_coprime (Nat.coprime_mul_iff_left.2 ⟨hc, hsub⟩),
    rad_mul_of_coprime ((Nat.coprime_sub_self_right hmn).2 hc), mul_comm _ (rad n)]

private theorem scan_min (n i : ℕ) :
    (∃ m, 0 < m ∧ m ≤ max 1 i ∧ m.Coprime n ∧
      scan n i = rad m * rad (n - m)) ∧
    (∀ m, 0 < m → m ≤ max 1 i → m.Coprime n →
      scan n i ≤ rad m * rad (n - m)) := by
  induction i with
  | zero =>
    have hrad : rad 1 = 1 := by simp [rad]
    refine ⟨⟨1, by omega, le_max_left _ _, Nat.coprime_one_left n, ?_⟩, ?_⟩
    · simp [scan, hrad]
    · intro m hm hmi _
      have : m = 1 := by omega
      subst m
      simp [scan, hrad]
  | succ i ih =>
    obtain ⟨⟨k, hk, hki, hkc, hval⟩, hlower⟩ := ih
    rw [scan]
    by_cases hc : (i + 1).Coprime n
    · rw [if_pos hc]
      constructor
      · rcases min_choice (scan n i) (rad (i + 1) * rad (n - (i + 1))) with h | h
        · exact ⟨k, hk, by omega, hkc, h.trans hval⟩
        · exact ⟨i + 1, by omega, le_max_right _ _, hc, h⟩
      · intro m hm hmi hmc
        by_cases h : m = i + 1
        · subst m
          exact min_le_right _ _
        · exact (min_le_left _ _).trans (hlower m hm (by omega) hmc)
    · rw [if_neg hc]
      refine ⟨⟨k, hk, by omega, hkc, hval⟩, ?_⟩
      intro m hm hmi hmc
      have h : m ≠ i + 1 := fun he => hc (he ▸ hmc)
      exact hlower m hm (by omega) hmc

theorem OMA.solution : type_of% @OMA.S_oeis_a147298.main := by
  intro n hn
  obtain ⟨⟨k, hk, hki, hkc, hval⟩, hlower⟩ := scan_min n (n / 2)
  have hklt : k < n := by omega
  have hks : k ∈ splits n :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hklt, hk, hkc⟩
  rw [a147298]
  apply le_antisymm
  · rw [hval, ← rad_split hklt.le hkc]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hks)
  · apply Finset.le_min'
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hmrange, hmpos, hmc⟩ := Finset.mem_filter.mp hm
    have hmlt := Finset.mem_range.mp hmrange
    rw [rad_split hmlt.le hmc]
    apply Nat.mul_le_mul_left
    by_cases hhalf : m ≤ n / 2
    · exact hlower m hmpos (hhalf.trans (le_max_right _ _)) hmc
    · have hcomp := (Nat.coprime_self_sub_left hmlt.le).2 hmc
      calc
        scan n (n / 2) ≤ rad (n - m) * rad (n - (n - m)) :=
          hlower (n - m) (by omega) (by omega) hcomp
        _ = rad m * rad (n - m) := by
          rw [show n - (n - m) = m by omega, mul_comm]
