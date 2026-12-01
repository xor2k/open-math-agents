import OMAStatements.S_mo_417221

open DyckStep OMA.S_mo_417221

/-- Inserting a Dyck word at a gap preserves and reflects the Dyck word conditions.
The deletion argument is adapted from `isDyck_drop_of_append` in oeis-a097877.lean. -/
private theorem dyck_splice (before after : List DyckStep) (middle : DyckWord) :
    (∃ w : DyckWord, w.toList = before ++ middle.toList ++ after) ↔
    (∃ w : DyckWord, w.toList = before ++ after) := by
  have balanced := middle.count_U_eq_count_D
  simp only [List.append_assoc]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨before ++ after, ?_, ?_⟩, rfl⟩
    · have h := w.count_U_eq_count_D
      simp only [hw, List.count_append] at h ⊢
      omega
    · intro i
      by_cases hi : i ≤ before.length
      · have h := w.count_D_le_count_U i
        simpa only [hw, List.take_append_of_le_length hi] using h
      · have h := w.count_D_le_count_U (middle.toList.length + i)
        have hb : before.length ≤ middle.toList.length + i := by omega
        have hm : middle.toList.length ≤ middle.toList.length + i - before.length := by omega
        have ha : middle.toList.length + i - before.length - middle.toList.length =
            i - before.length := by omega
        simp only [hw, List.take_append, List.count_append, List.take_of_length_le hb,
          List.take_of_length_le hm, ha] at h
        simp only [List.take_append, List.count_append,
          List.take_of_length_le (by omega : before.length ≤ i)]
        omega
  · rintro ⟨w, hw⟩
    refine ⟨⟨before ++ (middle.toList ++ after), ?_, ?_⟩, rfl⟩
    · have h := w.count_U_eq_count_D
      simp only [hw, List.count_append] at h ⊢
      omega
    · intro i
      by_cases hi : i ≤ before.length
      · have h := w.count_D_le_count_U i
        simpa only [hw, List.take_append_of_le_length hi] using h
      · let j := i - before.length - middle.toList.length
        have h := w.count_D_le_count_U (before.length + j)
        have hb : before.length ≤ before.length + j := Nat.le_add_right _ _
        simp only [hw, List.take_append, List.count_append, List.take_of_length_le hb,
          Nat.add_sub_cancel_left] at h
        have hm := middle.count_D_le_count_U (i - before.length)
        simp only [List.take_append, List.count_append,
          List.take_of_length_le (by omega : before.length ≤ i)]
        change before.count D + ((middle.toList.take (i - before.length)).count D +
            (after.take j).count D) ≤
          before.count U + ((middle.toList.take (i - before.length)).count U +
            (after.take j).count U)
        omega

/-- Removing the matching pair and its interior leaves a Dyck word with a distinguished gap. -/
private noncomputable def markedEquiv (n m : ℕ) :
    Marked n m ≃ Fin (2 * n + 1) × {w : DyckWord // w.semilength = n} ×
      {v : DyckWord // v.semilength = m} := by
  let erase (x : Marked n m) : DyckWord :=
    Classical.choose ((dyck_splice x.before x.after x.inside.val.nest).mp x.valid)
  have erase_list (x : Marked n m) : (erase x).toList = x.before ++ x.after :=
    Classical.choose_spec ((dyck_splice x.before x.after x.inside.val.nest).mp x.valid)
  have erase_length (x : Marked n m) : (erase x).semilength = n := by
    have h := (erase x).two_mul_semilength_eq_length
    rw [erase_list, List.length_append, x.length_outside] at h
    omega
  have word_length (w : {w : DyckWord // w.semilength = n}) : w.val.toList.length = 2 * n := by
    rw [← w.val.two_mul_semilength_eq_length, w.property]
  let insert (p : Fin (2 * n + 1) × {w : DyckWord // w.semilength = n} ×
      {v : DyckWord // v.semilength = m}) : Marked n m := by
    obtain ⟨i, w, v⟩ := p
    have h := List.take_append_drop (i : ℕ) w.val.toList
    refine ⟨w.val.toList.take i, v, w.val.toList.drop i, ?_, ?_⟩
    · exact (dyck_splice _ _ v.val.nest).mpr ⟨w.val, h.symm⟩
    · rw [← List.length_append, h, word_length w]
  refine
    { toFun := fun x =>
        (⟨x.before.length, by
          have := x.length_outside
          omega⟩, ⟨erase x, erase_length x⟩, x.inside)
      invFun := insert
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    have ht : (erase x).toList.take x.before.length = x.before := by
      rw [erase_list, List.take_left]
    have hd : (erase x).toList.drop x.before.length = x.after := by
      rw [erase_list, List.drop_left]
    cases x
    simp only [insert, Marked.mk.injEq]
    exact ⟨ht, trivial, hd⟩
  · rintro ⟨i, w, v⟩
    apply Prod.ext
    · apply Fin.ext
      change (w.val.toList.take i).length = i.val
      apply List.length_take_of_le
      rw [word_length]
      exact Nat.le_of_lt_succ i.isLt
    · apply Prod.ext
      · apply Subtype.ext
        apply DyckWord.ext
        rw [erase_list]
        exact List.take_append_drop _ _
      · rfl

theorem OMA.solution : type_of% @OMA.S_mo_417221.main := by
  intro n m
  rw [Nat.card_congr (markedEquiv n m), Nat.card_prod, Nat.card_prod, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]
  exact (Nat.mul_assoc _ _ _).symm
