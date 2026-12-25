import OMAStatements.S_mo_334325

open OMA.S_mo_334325

theorem OMA.solution : type_of% @OMA.S_mo_334325.main := by
  rintro ι J hJ ⟨L, hL⟩
  have hi : Function.Injective L := by
    intro x y he
    apply sub_eq_zero.mp
    apply hL
    · intro i
      rw [hJ i, LinearMap.zero_apply]
    · rw [map_sub, he, sub_self]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp at h
