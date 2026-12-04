import OMAStatements.S_oeis_a340493
open OMA.S_oeis_a340493

def a340493AddOne (n : ℕ) (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · decide
    · exact p.parts_pos hi
  parts_sum := by simp [p.parts_sum, Nat.add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n hn
  unfold OMA.S_oeis_a340493.sequence sectionCells cumulative
  have ht (m : ℕ) : (table m).card = partitionCount m * columnCount m := by
    simp [table]
  rw [Finset.card_sdiff_of_subset, ht, ht]
  unfold table
  apply Finset.product_subset_product
  · apply Finset.range_subset_range.mpr
    unfold partitionCount
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst n
    simp only [Nat.succ_sub_one]
    apply Fintype.card_le_of_injective (a340493AddOne m)
    intro a b hab
    apply Nat.Partition.ext
    have hab' := congrArg Nat.Partition.parts hab
    simpa [a340493AddOne] using hab'
  · apply Finset.range_subset_range.mpr
    unfold columnCount
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
