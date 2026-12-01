import OMAStatements.S_mo_320771

open OMA.S_mo_320771

/-- In the identity matrix, every cyclic shift of rows zero and two has a row
outside the first two columns, so its two-by-two minor has a zero row. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320771.main) := by
  intro hmain
  let A : Matrix (Fin 5) (Fin 5) ℚ := 1
  let rows : Fin 2 → Fin 5 := ![0, 2]
  have hdet : A.det ≠ 0 := by simp [A]
  have htri : ∀ i j, j < i → A i j = 0 := by
    intro i j hji
    exact Matrix.one_apply_ne (ne_of_gt hji)
  have hdiag : ∀ i : Fin 5, i.val = 0 → A i i = 1 := by
    intro i _
    exact Matrix.one_apply_eq i
  have hinj : Function.Injective rows := by
    change ∀ i j : Fin 2, rows i = rows j → i = j
    decide
  have hfirst : ∀ i : Fin 2, i.val = 0 → (rows i).val = 0 := by
    intro i hi
    have : i = 0 := Fin.ext hi
    subst i
    rfl
  have hprefix : longestPrefix rows := by
    refine ⟨2, le_rfl, le_rfl, ?_, fun _ _ ht _ => ht⟩
    intro j i hj hi hjs his
    omega
  have hrows (i : Fin 2) : rows i = 0 ∨ rows i = 2 := by
    fin_cases i <;> decide
  have hshiftZero (s : Fin 5) : shiftRow s (rows 0) = s := by
    apply Fin.ext
    change (0 + s.val) % 5 = s.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt s.isLt]
  have haperiodic : aperiodic rows := by
    intro s hs _ hInvariant
    obtain ⟨i, hi⟩ := (hInvariant s).mpr ⟨0, hshiftZero s⟩
    have hs2 : s = 2 := by
      rcases hrows i with h0 | h2
      · have hs0 : s = 0 := hi.symm.trans h0
        rw [hs0] at hs
        exact (Nat.lt_irrefl 0 hs).elim
      · exact hi.symm.trans h2
    rw [hs2] at hInvariant
    obtain ⟨j, hj⟩ := (hInvariant 4).mpr ⟨1, by decide⟩
    rcases hrows j with h0 | h2
    · exact (by decide : (0 : Fin 5) ≠ 4) (h0.symm.trans hj)
    · exact (by decide : (2 : Fin 5) ≠ 4) (h2.symm.trans hj)
  obtain ⟨s, hs⟩ :=
    hmain ℚ 5 2 (by decide) A rows hdet htri hdiag hinj hfirst hprefix haperiodic
      2 (by decide) le_rfl
  have houtside : ∃ i : Fin 2, 2 ≤ (shiftRow s (rows i)).val := by
    by_cases h : 2 ≤ s.val
    · exact ⟨0, by rwa [hshiftZero]⟩
    · refine ⟨1, ?_⟩
      change 2 ≤ (2 + s.val) % 5
      rw [Nat.mod_eq_of_lt (by omega : 2 + s.val < 5)]
      omega
  obtain ⟨i, hi⟩ := houtside
  apply hs
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  apply Matrix.one_apply_ne
  intro heq
  have hval : (shiftRow s (rows i)).val = j.val := congrArg Fin.val heq
  exact (Nat.not_le_of_lt j.isLt) (hi.trans_eq hval)
