import OMAStatements.S_mo_199108

-- With no white marbles, the lower-tail cutoff is negative for every positive deviation.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199108.main) := by
  intro h
  obtain ⟨f, hbound, happrox⟩ := h
  obtain ⟨k, hk, t, ht, hlarge⟩ :=
    happrox 1 1 0 (by decide) (by decide) (by decide) (1 / 4) (by norm_num)
  have hlower : OMA.S_mo_199108.lower k k 0 t = 0 := by
    unfold OMA.S_mo_199108.lower
    apply Finset.sum_eq_zero
    intro i _
    have hnonneg : 0 ≤ (i : ℝ) / (k : ℝ) := by positivity
    have hcutoff : (0 : ℝ) / (k : ℝ) - t < (i : ℝ) / (k : ℝ) := by
      simpa using (neg_lt_zero.mpr ht).trans_le hnonneg
    simpa only [Nat.cast_zero] using if_neg (not_le.mpr hcutoff)
  have hnonpos := (hbound k k 0 hk le_rfl (Nat.zero_le k) t ht).2
  rw [hlower] at hnonpos
  simp only [Nat.mul_one, Nat.mul_zero] at hlarge
  linarith
