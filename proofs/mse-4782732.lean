import OMAStatements.S_mse_4782732

open OMA.S_mse_4782732

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  interval_cases n <;> norm_num at hn
  · exact ⟨2, 2, by decide, by decide, rfl⟩
  · exact ⟨3, 3, by decide, by decide, rfl⟩
  · exact ⟨3, 5, by decide, by decide, rfl⟩
  · exact ⟨3, 7, by decide, by decide, rfl⟩
  · exact ⟨5, 7, by decide, by decide, rfl⟩
  · exact ⟨3, 11, by decide, by decide, rfl⟩
  · exact ⟨3, 13, by decide, by decide, rfl⟩
  · exact ⟨5, 13, by decide, by decide, rfl⟩
  · exact ⟨3, 17, by decide, by decide, rfl⟩
  · exact ⟨3, 19, by decide, by decide, rfl⟩
  · exact ⟨5, 19, by decide, by decide, rfl⟩
  · exact ⟨3, 23, by decide, by decide, rfl⟩
  · exact ⟨5, 23, by decide, by decide, rfl⟩
  · exact ⟨7, 23, by decide, by decide, rfl⟩
  · exact ⟨3, 29, by decide, by decide, rfl⟩
  · exact ⟨3, 31, by decide, by decide, rfl⟩
  · exact ⟨5, 31, by decide, by decide, rfl⟩
  · exact ⟨7, 31, by decide, by decide, rfl⟩
  · exact ⟨3, 37, by decide, by decide, rfl⟩
  · exact ⟨5, 37, by decide, by decide, rfl⟩
  · exact ⟨3, 41, by decide, by decide, rfl⟩
  · exact ⟨3, 43, by decide, by decide, rfl⟩
  · exact ⟨5, 43, by decide, by decide, rfl⟩
  · exact ⟨3, 47, by decide, by decide, rfl⟩
  · exact ⟨5, 47, by decide, by decide, rfl⟩
  · exact ⟨7, 47, by decide, by decide, rfl⟩
  · exact ⟨3, 53, by decide, by decide, rfl⟩
  · exact ⟨5, 53, by decide, by decide, rfl⟩
  · exact ⟨7, 53, by decide, by decide, rfl⟩
  · exact ⟨3, 59, by decide, by decide, rfl⟩
  · exact ⟨3, 61, by decide, by decide, rfl⟩
  · exact ⟨5, 61, by decide, by decide, rfl⟩
  · exact ⟨7, 61, by decide, by decide, rfl⟩
  · exact ⟨3, 67, by decide, by decide, rfl⟩
  · exact ⟨5, 67, by decide, by decide, rfl⟩
  · exact ⟨3, 71, by decide, by decide, rfl⟩
  · exact ⟨3, 73, by decide, by decide, rfl⟩
  · exact ⟨5, 73, by decide, by decide, rfl⟩
  · exact ⟨7, 73, by decide, by decide, rfl⟩
  · exact ⟨3, 79, by decide, by decide, rfl⟩
  · exact ⟨5, 79, by decide, by decide, rfl⟩
  · exact ⟨3, 83, by decide, by decide, rfl⟩
  · exact ⟨5, 83, by decide, by decide, rfl⟩
  · exact ⟨7, 83, by decide, by decide, rfl⟩
  · exact ⟨3, 89, by decide, by decide, rfl⟩
  · exact ⟨5, 89, by decide, by decide, rfl⟩
  · exact ⟨7, 89, by decide, by decide, rfl⟩
