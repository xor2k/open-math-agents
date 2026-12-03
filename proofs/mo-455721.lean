import OMAStatements.S_mo_455721

open OMA.S_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have hcard : ballOne.card = 5 := by
    simp only [ballOne, generators, Finset.image_insert, Finset.image_singleton, inverse]
    norm_num
  refine ⟨?_, hcard, by omega⟩
  intro s hs
  simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> simp [mul, inverse]
