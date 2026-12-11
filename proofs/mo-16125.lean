import OMAStatements.S_mo_16125

open scoped BigOperators
open OMA.S_mo_16125 (bin count)

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  intro s hs w _hw bins n entropy
  classical
  have hn : 0 < n := by
    change 0 < (s.card : ℝ)
    exact_mod_cast hs.card_pos
  have hcount (k : ℤ) (hk : k ∈ bins) : 1 ≤ count s w k := by
    obtain ⟨x, hx, hbin⟩ := Finset.mem_image.mp hk
    have hne : (s.filter fun y => bin w y = k).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, hbin⟩⟩
    unfold count
    exact_mod_cast Finset.one_le_card.mpr hne
  have hcard : s.card = ∑ k ∈ bins, (s.filter fun x => bin w x = k).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem (bin w) hx)
  have hsum : ∑ k ∈ bins, count s w k = n := by
    change (∑ k ∈ bins, ((s.filter fun x => bin w x = k).card : ℝ)) = (s.card : ℝ)
    rw [← Nat.cast_sum, ← hcard]
  have hmass : ∑ k ∈ bins, count s w k / n = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hn.ne']
  have hclosed : entropy =
      Real.log n - (∑ k ∈ bins, count s w k * Real.log (count s w k)) / n := by
    change -(∑ k ∈ bins, (count s w k / n) * Real.log (count s w k / n)) = _
    have hterms :
        (∑ k ∈ bins, (count s w k / n) * Real.log (count s w k / n)) =
          ∑ k ∈ bins, ((count s w k * Real.log (count s w k)) / n -
            (count s w k / n) * Real.log n) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkpos : 0 < count s w k := lt_of_lt_of_le zero_lt_one (hcount k hk)
      rw [Real.log_div hkpos.ne' hn.ne']
      ring
    rw [hterms, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  refine ⟨hclosed, ?_, ?_⟩
  · change 0 ≤ -(∑ k ∈ bins, (count s w k / n) * Real.log (count s w k / n))
    apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro k hk
    have hle : count s w k ≤ n := by
      change ((s.filter fun x => bin w x = k).card : ℝ) ≤ (s.card : ℝ)
      exact_mod_cast Finset.card_filter_le s (fun x => bin w x = k)
    have hnonneg : 0 ≤ count s w k / n :=
      div_nonneg (zero_le_one.trans (hcount k hk)) hn.le
    exact mul_nonpos_of_nonneg_of_nonpos hnonneg
      (Real.log_nonpos hnonneg ((div_le_one hn).mpr hle))
  · rw [hclosed]
    apply sub_le_self
    apply div_nonneg _ hn.le
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (zero_le_one.trans (hcount k hk)) (Real.log_nonneg (hcount k hk))
