import OMAStatements.S_mo_160050

open Finset OMA.S_mo_160050

/-- A probe and the baseline contribute the same score outside the probed question. -/
private lemma probe_improves (key : Sheet) (i : Fin 91) (c : Fin 5) :
    score key (probe none) < score key (probe (some (i, c))) ↔
      c.succ = key (question i) := by
  let rest := (univ : Finset (Fin 100)).erase (question i)
  have hrest : (∑ j ∈ rest, if probe (some (i, c)) j = key j then 1 else 0) =
      (∑ j ∈ rest, if probe none j = key j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne := (mem_erase.mp hj).1
    simp [probe, Function.update_of_ne hne]
    rfl
  unfold score
  rw [← Finset.sum_erase_add univ _ (mem_univ (question i)),
    ← Finset.sum_erase_add univ _ (mem_univ (question i))]
  change (∑ j ∈ rest, if probe none j = key j then 1 else 0) + _ <
    (∑ j ∈ rest, if probe (some (i, c)) j = key j then 1 else 0) + _ ↔ _
  rw [hrest]
  simp only [probe, Function.update_self, Nat.add_lt_add_iff_left]
  by_cases hc : c.succ = key (question i)
  · simp [← hc, Ne.symm (Fin.succ_ne_zero c)]
  · simp [hc]

/-- An improving probe supplies the right answer, and zero is right if no probe improves. -/
private lemma decode_question (key : Sheet) (i : Fin 91) :
    decode (fun p => score key (probe p)) (question i) = key (question i) := by
  have hi : (question i).val < 91 := i.isLt
  unfold decode
  rw [dif_pos hi]
  dsimp only
  split
  · rename_i h
    exact (probe_improves key i _).mp (mem_filter.mp (min'_mem _ h)).2
  · rename_i h
    by_contra hkey
    obtain ⟨c, hc⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hkey)
    exact h ⟨c, mem_filter.mpr ⟨mem_univ _, (probe_improves key i c).mpr hc⟩⟩

-- The score counts the matching coordinates, adapted from `dist_sum` in proofs/mo-442178.lean.
private lemma score_eq_card (key guess : Sheet) :
    score key guess = (univ.filter fun j => guess j = key j).card := by
  unfold score
  rw [← Finset.sum_filter]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  constructor
  · norm_num [Probe, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  · intro key
    let guess := decode (fun p => score key (probe p))
    let first : Fin 91 ↪ Fin 100 := Fin.castLEEmb (by decide)
    have hsub : univ.map first ⊆ univ.filter (fun j => guess j = key j) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _, decode_question key i⟩
    have hscore : 91 ≤ score key guess := by
      simpa only [card_map, card_univ, Fintype.card_fin, score_eq_card] using card_le_card hsub
    exact lt_of_lt_of_le (by decide) hscore
