import OMAStatements.S_mo_107779

theorem OMA.solution : type_of% @OMA.S_mo_107779.main := by
  refine ⟨fun x => by simp [Int.fract_add_one], fun x => ?_⟩
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  rw [abs_le]
  constructor <;> linarith
