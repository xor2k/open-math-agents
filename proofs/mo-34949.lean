import OMAStatements.S_mo_34949

open OMA.S_mo_34949

theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  rintro ⟨n, f, ⟨i, hi, h01⟩, ⟨j, hj, h12⟩, ⟨k, hk, h02⟩⟩
  have h1i : f 1 i = true := by
    rw [h01]
    simp [Function.update]
  have hij : i ≠ j := by
    intro h
    subst j
    simp [h1i] at hj
  have h2i : f 2 i = true := by
    rw [h12]
    simpa [Function.update, hij, Ne.symm hij] using h1i
  have hki : k = i := by
    by_contra h
    have h2i_false : f 2 i = false := by
      rw [h02]
      simpa [Function.update, h, Ne.symm h] using hi
    simp [h2i] at h2i_false
  subst k
  have h21 : f 2 = f 1 := h02.trans h01.symm
  have h2j : f 2 j = true := by
    rw [h12]
    simp [Function.update]
  simp [h21, hj] at h2j
