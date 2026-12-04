import OMAStatements.S_mo_402827

open OMA.S_mo_402827

lemma mo402827_cap_value (s B : ℕ) (hB : 2 ≤ B) :
    ∃ a : P B → ℕ, value a = cap s := by
  have htwo : 2 ∈ primes B := by
    unfold primes
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hB), Nat.prime_two⟩
  let two : P B := ⟨2, htwo⟩
  let a : P B → ℕ := fun p => if p = two then Nat.log 2 s + 1 else 0
  refine ⟨a, ?_⟩
  unfold value
  calc
    (∏ p : P B, (p : ℕ) ^ a p) = (two : ℕ) ^ a two := by
      refine Finset.prod_eq_single_of_mem two (Finset.mem_univ two) ?_
      intro p _ hp
      simp only [a, if_neg hp, pow_zero]
    _ = cap s := by
      change (2 : ℕ) ^ a two = cap s
      simp only [a, if_pos (rfl : two = two), cap]

lemma mo402827_mem_candidates {s B : ℕ} (a : P B → ℕ)
    (ha : 0 < value a) (hcap : value a ≤ cap s) :
    value a ∈ candidates s B := by
  have hbound (p : P B) : a p ≤ Nat.log (p : ℕ) (cap s) := by
    have hp : Nat.Prime (p : ℕ) := by
      have hm : (p : ℕ) ∈ primes B := p.property
      unfold primes at hm
      exact (Finset.mem_filter.mp hm).2
    have hd : (p : ℕ) ^ a p ∣ value a := by
      unfold value
      exact Finset.dvd_prod_of_mem (fun q : P B => (q : ℕ) ^ a q) (Finset.mem_univ p)
    exact Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd ha hd).trans hcap)
  let b : Box s B := fun p => ⟨a p, Nat.lt_succ_of_le (hbound p)⟩
  unfold candidates
  exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_402827.main := by
  intro s B hB
  have hcapAbove : s < cap s :=
    Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s
  have hcapCandidate : cap s ∈ candidates s B := by
    obtain ⟨a, ha⟩ := mo402827_cap_value s B hB
    have haPos : 0 < value a := by
      rw [ha]
      exact lt_of_le_of_lt (Nat.zero_le s) hcapAbove
    rw [← ha]
    exact mo402827_mem_candidates a haPos ha.le
  have hnextFilter : next s B ∈ (candidates s B).filter (s < ·) := by
    have hnextMem : next s B ∈ search s B := by
      unfold next
      exact Finset.min'_mem _ _
    unfold search at hnextMem
    rcases Finset.mem_insert.mp hnextMem with h | h
    · rw [h]
      exact Finset.mem_filter.mpr ⟨hcapCandidate, hcapAbove⟩
    · exact h
  have hminimal (n : ℕ) (hn : n ∈ search s B) : next s B ≤ n := by
    unfold next
    exact Finset.min'_le _ _ hn
  have hcard : Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by
    simp only [Box, Fintype.card_pi, Fintype.card_fin]
  obtain ⟨hnextCandidate, hnextAbove⟩ := Finset.mem_filter.mp hnextFilter
  refine ⟨hnextAbove, ?_, ?_, hcard, ?_⟩
  · unfold candidates at hnextCandidate
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hnextCandidate
    exact ⟨fun p => (b p : ℕ), hb⟩
  · intro a ha
    by_cases h : value a ≤ cap s
    · have hc : value a ∈ candidates s B :=
        mo402827_mem_candidates a (lt_of_le_of_lt (Nat.zero_le s) ha) h
      apply hminimal
      unfold search
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hc, ha⟩))
    · have hc : cap s ∈ search s B := by
        unfold search
        exact Finset.mem_insert_self _ _
      exact (hminimal (cap s) hc).trans (le_of_lt (lt_of_not_ge h))
  · rw [← hcard]
    unfold candidates
    exact Finset.card_image_le
