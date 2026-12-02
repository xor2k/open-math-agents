import OMAStatements.S_mo_273643

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  let ones (i : Fin M) := (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)
  let bad := rows.biUnion ones
  have hbad : bad.card ≤ rows.card * d := calc
    bad.card ≤ ∑ i ∈ rows, (ones i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ rows, d := Finset.sum_le_sum (fun i _ => hA i)
    _ = rows.card * d := by simp
  refine ⟨badᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_le_sub_left hbad N
  · intro i hi j hj
    by_contra h
    have htrue : A i j = true := Bool.eq_true_of_not_eq_false h
    have hjones : j ∈ ones i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨i, hi, hjones⟩)
