import OMAStatements.S_arxiv_2503_18574

open OMA.S_arxiv_2503_18574

private theorem count_thirty_two : overpartitionCount 32 = 6144 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_18574.main) := by
  intro h
  obtain ⟨c, -, hc, hall⟩ := h 1 (by decide)
  have hcase : Int.ModEq 524288
      (overpartitionCount 32 - c * overpartitionCount 16 + c - 1) 0 := by
    simpa using hall 1
  have hmod := hcase.of_dvd (show (8 : ℤ) ∣ 524288 by decide)
  have hmul : Int.ModEq 8 (c * overpartitionCount 16) 0 := by
    simpa only [zero_mul] using hc.mul_right (overpartitionCount 16)
  have hcount : Int.ModEq 8 (overpartitionCount 32) 0 := by
    rw [count_thirty_two]
    decide
  have hminus : Int.ModEq 8
      (overpartitionCount 32 - c * overpartitionCount 16 + c - 1) (-1) := by
    simpa only [sub_zero, add_zero, zero_sub] using
      ((hcount.sub hmul).add hc).sub (Int.ModEq.refl 1)
  exact (by decide : ¬ Int.ModEq 8 (-1) 0) (hminus.symm.trans hmod)
