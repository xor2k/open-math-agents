import OMAStatements.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines

open OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines

lemma chord_orient_factor (i j k : ℕ) :
    orient i j k = ((j : ℤ) - i) * (((k : ℤ) - i) * ((k : ℤ) - j)) := by
  unfold orient
  ring

lemma chord_orient_neg {i j k : ℕ} (hij : i < j) :
    orient i j k < 0 ↔ i < k ∧ k < j := by
  simp only [chord_orient_factor, mul_neg_iff, mul_pos_iff, sub_pos, sub_neg]
  omega

lemma chord_orient_pos {i j k : ℕ} (hij : i < j) :
    0 < orient i j k ↔ k < i ∨ j < k := by
  simp only [chord_orient_factor, mul_pos_iff, mul_neg_iff, sub_pos, sub_neg]
  omega

theorem OMA.solution : type_of% @OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines.main := by
  intro n i j hij hj
  classical
  have hb : below n i j = Finset.Ioo i j := by
    ext k
    simp only [below, Finset.mem_filter, Finset.mem_range, chord_orient_neg hij,
      Finset.mem_Ioo]
    omega
  have ha : above n i j = Finset.range i ∪ Finset.Ico (j + 1) (2 * n) := by
    ext k
    simp only [above, Finset.mem_filter, Finset.mem_range, chord_orient_pos hij,
      Finset.mem_union, Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.range i) (Finset.Ico (j + 1) (2 * n)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Ico] at hk'
    omega
  have hcb : (below n i j).card = j - i - 1 := by
    rw [hb, Nat.card_Ioo]
  have hca : (above n i j).card = i + (2 * n - (j + 1)) := by
    rw [ha, Finset.card_union_of_disjoint hd, Finset.card_range, Nat.card_Ico]
  refine ⟨hcb, hca, ?_⟩
  rw [hcb, hca]
  omega
