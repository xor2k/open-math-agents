import OMAStatements.S_mo_319167

open OMA.S_mo_319167

lemma oma319167_half (x : ℝ) (hx : x < 0) : x ^ (1 / 2 : ℝ) = 0 := by
  rw [Real.rpow_def_of_neg hx]
  have h : (2 : ℝ)⁻¹ * Real.pi = Real.pi / 2 := by ring
  simp [h, Real.cos_pi_div_two]

lemma oma319167_nonpos (x : ℝ) (hx : x ≤ 0) : x ∈ A 1 := by
  change x ∈ S (A 0)
  refine ⟨1, fun _ => 1, fun _ => 1 / 2, by omega, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact Subsingleton.elim i j
  · intro i
    exact ⟨1 / 2, by norm_num⟩
  · intro i
    exact ⟨⟨1, by norm_num⟩, one_ne_zero⟩
  · simp only [Fin.sum_univ_one, one_mul]
    rcases hx.lt_or_eq with h | rfl
    · exact oma319167_half x h
    · exact Real.zero_rpow (by norm_num)

lemma oma319167_rat (q : ℚ) : (q : ℝ) ∈ A 1 := by
  by_cases h : (q : ℝ) ≤ 0
  · exact oma319167_nonpos _ h
  · change (q : ℝ) ∈ S (A 0)
    refine ⟨2, ![-(q : ℝ), 1], ![0, 1], by omega, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> (first | contradiction | rfl | norm_num at hij)
    · intro i
      fin_cases i
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    · intro i
      fin_cases i
      · exact ⟨⟨-q, by norm_num⟩, neg_ne_zero.mpr (ne_of_gt (lt_of_not_ge h))⟩
      · exact ⟨⟨1, by norm_num⟩, one_ne_zero⟩
    · simp [Fin.sum_univ_two, Real.rpow_zero, Real.rpow_one]

lemma oma319167_all (x : ℝ) : x ∈ A 2 := by
  change x ∈ S (A 1)
  have hzero : (0 : ℝ) ∈ A 1 := oma319167_nonpos 0 le_rfl
  have hone : (1 : ℝ) ∈ A 1 := by simpa using oma319167_rat 1
  by_cases hx : x = 0
  · subst x
    refine ⟨1, fun _ => 1, fun _ => 1, by omega, ?_, fun _ => hone, fun _ => ⟨hone, one_ne_zero⟩, ?_⟩
    · intro i j h
      exact Subsingleton.elim i j
    · simp [Real.rpow_one]
  · have hnegone : (-1 : ℝ) ∈ A 1 := oma319167_nonpos _ (by norm_num)
    have hsign : ∃ a b : ℝ, a ∈ A 1 ∧ a ≠ 0 ∧ b ∈ A 1 ∧ b ≠ 0 ∧ a + b * x = 0 := by
      rcases lt_or_gt_of_ne hx with h | h
      · exact ⟨x, -1, oma319167_nonpos x h.le, hx, hnegone, by norm_num, by ring⟩
      · exact ⟨-x, 1, oma319167_nonpos _ (by linarith), neg_ne_zero.mpr hx, hone, one_ne_zero, by ring⟩
    obtain ⟨a, b, ha, ha0, hb, hb0, hab⟩ := hsign
    refine ⟨2, ![a, b], ![0, 1], by omega, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> (first | contradiction | rfl | norm_num at hij)
    · intro i
      fin_cases i
      · exact hzero
      · exact hone
    · intro i
      fin_cases i
      · exact ⟨ha, ha0⟩
      · exact ⟨hb, hb0⟩
    · simpa [Fin.sum_univ_two, Real.rpow_zero, Real.rpow_one] using hab

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319167.main) := by
  intro h
  exact (not_lt_of_ge (show A 3 ⊆ A 2 from fun x _ => oma319167_all x)) (h 2)
