import OMAStatements.S_mo_379804

open OMA.S_mo_379804

theorem OMA.solution : type_of% @OMA.S_mo_379804.main := by
  intro α A B C
  unfold unionStar
  refine ⟨?_, ?_, ?_, Set.image2_union_right, Set.image2_empty_right, Set.image2_empty_left⟩
  · intro X
    simp only [Set.mem_image2, eq_comm]
  · exact Set.image2_comm Set.union_comm
  · exact Set.image2_assoc Set.union_assoc
