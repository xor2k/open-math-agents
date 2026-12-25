import OMAStatements.S_mo_198237

open OMA.S_mo_198237

theorem OMA.solution : type_of% @OMA.S_mo_198237.main := by
  intro N _ B K D hsym _ hodge
  have hadd : ∀ x, B (K + D) x = B K x + B D x := fun x => by
    rw [map_add, AddMonoidHom.add_apply]
  constructor
  · intro C g hadj hD
    constructor
    · intro h
      have hC : C ≠ 0 := by
        rintro rfl; simp at hD
      have hneg := hodge C h hC
      rw [hadd] at h
      omega
    · rintro ⟨rfl, h1, h2⟩
      rw [hadd]
      push_cast at hadj
      omega
  · intro C E _ h0 hCC hDC hLC hEE hDE hLE
    have h1 : B (K + D) (C + E) = 0 := by rw [map_add, hLC, hLE, add_zero]
    have h2 : C + E ≠ 0 := by
      intro h
      have := congrArg (B D) h
      rw [map_add, map_zero, hDC, hDE] at this
      omega
    have h3 := hodge _ h1 h2
    have h4 : B (C + E) (C + E) = B C C + B C E + B E C + B E E := by
      simp only [map_add, AddMonoidHom.add_apply]; ring
    rw [h4, hsym E C, hCC, hEE] at h3
    omega
