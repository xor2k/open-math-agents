import OMAStatements.S_mo_138406

theorem OMA.solution : type_of% @OMA.S_mo_138406.main := by
  intro A hfirst hsecond d j l
  have firstDiagonal (i k l : Fin 2) : A d i i k l = 0 := by
    linarith only [hfirst d i i k l]
  have secondDiagonal (i j k : Fin 2) : A d i j k k = 0 := by
    linarith only [hsecond d i j k k]
  have swapped : A d 1 0 1 0 = A d 0 1 0 1 := by
    rw [hfirst d 1 0 1 0, hsecond d 0 1 1 0, neg_neg]
  fin_cases j <;> fin_cases l <;>
    norm_num [Fin.sum_univ_two, firstDiagonal, secondDiagonal, swapped, two_mul]
