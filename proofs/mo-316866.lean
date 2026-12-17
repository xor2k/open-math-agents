import OMAStatements.S_mo_316866

open OMA.S_mo_316866

private def counterX : Word 1 1 where
  vertex := fun i => if i.val = 0 then (0, false) else (1, true)
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> decide

private def counterY : Word 1 2 where
  vertex := fun i => if i.val = 0 then (0, false) else if i.val = 1 then (1, true) else (1, false)
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  have := h 1 (by norm_num) 1 1 counterX counterY 2 ?_ ?_ ?_ ?_ ?_
  · exact absurd this.2 (by decide)
  · right
    intro i hi
    fin_cases i <;> simp_all [counterX]
  · rintro (⟨g, hg⟩ | hb)
    · fin_cases g
      · exact hg 0 (by simp [counterX])
      · exact hg 1 (by simp [counterX])
    · have := hb 1 (by simp [counterX])
      simp [counterX] at this
  · intro i
    fin_cases i <;> simp [counterX]
  · intro i
    fin_cases i <;> simp [counterY]
  · refine ⟨by simp [counterY], ?_, ?_⟩
    · intro k _
      fin_cases k <;> decide
    · intro k
      fin_cases k <;> simp [counterX, counterY] <;> decide
