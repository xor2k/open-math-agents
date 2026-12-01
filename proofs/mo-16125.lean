import OMAStatements.S_mo_16125

open scoped BigOperators
open OMA.S_mo_16125 (bin count)

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  intro s hs w _hw bins n entropy
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast hs.card_pos
  have hcount_one (k : ℤ) (hk : k ∈ bins) : 1 ≤ count s w k := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    have h : (s.filter (fun y => bin w y = bin w x)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    unfold count
    exact_mod_cast h.card_pos
  have hcount_le (k : ℤ) : count s w k ≤ n := by
    dsimp only [count, n]
    exact_mod_cast (Finset.card_filter_le (s := s) (p := fun x => bin w x = k))
  have hsum : ∑ k ∈ bins, count s w k = n := by
    simp only [count, bins, n, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
  have hprob_sum : ∑ k ∈ bins, count s w k / n = 1 := by
    rw [← Finset.sum_div, hsum, div_self hn.ne']
  have hformula : entropy = Real.log n - (∑ k ∈ bins, count s w k * Real.log (count s w k)) / n := by
    calc
      entropy = -(∑ k ∈ bins,
          (count s w k * Real.log (count s w k) / n - (count s w k / n) * Real.log n)) := by
        dsimp only [entropy]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : 0 < count s w k := zero_lt_one.trans_le (hcount_one k hk)
        rw [Real.log_div hk'.ne' hn.ne']
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hprob_sum, one_mul]
        ring
  refine ⟨hformula, ?_, ?_⟩
  · -- adapted from `OAI.GaussianMoat.aD.Om` in proofs/wp-gaussian-moat-problem.lean
    have h : 0 ≤ ∑ k ∈ bins, Real.negMulLog (count s w k / n) :=
      Finset.sum_nonneg fun k hk => Real.negMulLog_nonneg
        (div_nonneg (zero_le_one.trans (hcount_one k hk)) hn.le)
        ((div_le_one hn).2 (hcount_le k))
    simpa only [entropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib] using h
  · rw [hformula]
    apply sub_le_self _ (div_nonneg ?_ hn.le)
    exact Finset.sum_nonneg fun k hk =>
      mul_nonneg (zero_le_one.trans (hcount_one k hk)) (Real.log_nonneg (hcount_one k hk))
