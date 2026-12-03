import OMAStatements.S_mo_235641

open OMA.S_mo_235641

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K instI instJ instK p q A C B h k
  calc
    (∑ i, ∑ j, p i * A i j * B j k) =
        ∑ j, ∑ i, p i * A i j * B j k := Finset.sum_comm
    _ = ∑ j, (∑ i, p i * A i j) * B j k := by
      simp only [Finset.sum_mul]
    _ = ∑ j, (∑ i, q i * C i j) * B j k := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j]
    _ = ∑ j, ∑ i, q i * C i j * B j k := by
      simp only [Finset.sum_mul]
    _ = ∑ i, ∑ j, q i * C i j * B j k := Finset.sum_comm
