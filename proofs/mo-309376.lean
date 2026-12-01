import OMAStatements.S_mo_309376

open scoped ContDiff
open OMA.S_mo_309376

theorem OMA.solution : type_of% @OMA.S_mo_309376.main := by
  intro β U hβ
  refine ⟨fun _ => ![1, 0, 0, 0, 0, 1], fun x => ![β x 2, β x 3, β x 0, β x 1],
    contDiffOn_const, ?_, ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> simpa using (contDiffOn_pi.mp hβ _)
  · intro x
    funext i
    fin_cases i <;> simp [hodge]
  · intro x
    funext i
    fin_cases i <;> simp [wedge]
