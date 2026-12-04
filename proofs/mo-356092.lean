import OMAStatements.S_mo_356092

open OMA.S_mo_356092

theorem OMA.solution : type_of% @OMA.S_mo_356092.main := by
  classical
  intro ι s w hw hsum
  constructor
  · intro f B hB
    have hbound : (∑ i ∈ s, w i * f i) ≤ (∑ i ∈ s, w i) * B := by
      simpa only [mul_comm B] using
        (div_le_iff₀ hsum).mp (show (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) ≤ B from hB)
    obtain ⟨a, ha, hwa⟩ : ∃ a ∈ s, 0 < w a := by
      by_contra! h
      exact (not_le_of_gt hsum) (Finset.sum_nonpos h)
    have hex : ∃ i ∈ s, 0 < w i ∧ f i ≤ B := by
      by_contra! h
      have hlt : (∑ i ∈ s, w i * B) < ∑ i ∈ s, w i * f i := by
        apply Finset.sum_lt_sum
        · intro i hi
          rcases (hw i hi).eq_or_lt with hz | hp
          · simp [← hz]
          · exact mul_le_mul_of_nonneg_left (h i hi hp).le hp.le
        · exact ⟨a, ha, mul_lt_mul_of_pos_left (h a ha hwa) hwa⟩
      rw [← Finset.sum_mul] at hlt
      exact (not_lt_of_ge hbound) hlt
    obtain ⟨i, hi, hwi, hfi⟩ := hex
    exact ⟨i, hi, hwi, hfi, fun h => (abs_of_nonneg (h i hi)).symm ▸ hfi⟩
  · rintro ⟨a, ha, b, hb, hab, hwa, hwb⟩ K hK
    let S : ℝ := ∑ i ∈ s.erase a, w i
    have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hS : 0 < S := by
      exact hwb.trans_le (Finset.single_le_sum (fun i hi => hw i (Finset.mem_of_mem_erase hi)) hb')
    let T : ℝ := max ((K + 1) / w a) ((K + 1) / S)
    have hleft : K + 1 ≤ T * w a :=
      (div_le_iff₀ hwa).mp (le_max_left _ _)
    have hright : K + 1 ≤ T * S :=
      (div_le_iff₀ hS).mp (le_max_right _ _)
    let f : ι → ℝ := fun i => if i = a then -(T * S) else T * w a
    refine ⟨f, ?_, ?_⟩
    · have hrest : (∑ i ∈ s.erase a, w i * f i) = S * (T * w a) := by
        dsimp only [S]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, (Finset.mem_erase.mp hi).1]
      have hfull : (∑ i ∈ s, w i * f i) = 0 := by
        rw [← Finset.sum_erase_add _ _ ha, hrest]
        simp only [f, if_pos rfl]
        ring
      rw [momentRatio, hfull, zero_div]
    · intro i _
      have hstep : K < K + 1 := by linarith
      by_cases hi : i = a
      · simpa only [f, if_pos hi, abs_neg, abs_of_pos (hK.trans (hstep.trans_le hright))] using
          hstep.trans_le hright
      · simpa only [f, if_neg hi, abs_of_pos (hK.trans (hstep.trans_le hleft))] using
          hstep.trans_le hleft
