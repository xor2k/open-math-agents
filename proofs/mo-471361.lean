import OMAStatements.S_mo_471361

open OMA.S_mo_471361 in
theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  constructor
  · rintro ⟨x, y, z, ha, hb, hc, hd, he⟩
    subst ha hb hc hd he
    by_cases hx : x = 0
    · subst hx
      right
      refine ⟨by ring, by ring, by ring⟩
    · left
      refine ⟨pow_ne_zero 2 hx, by ring, by ring⟩
  · rintro (⟨ha, hd, he⟩ | ⟨ha, hb, hde⟩)
    · obtain ⟨x, rfl⟩ := IsAlgClosed.exists_eq_mul_self a
      have hx : x ≠ 0 := by rintro rfl; simp at ha
      refine ⟨x, b / (2*x), (4*(x*x)*c - b^2) / (8*(x*x)*x), by ring, ?_, ?_, ?_, ?_⟩
      · field_simp
      · field_simp; ring
      · rw [show 2 * (b / (2*x)) * ((4*(x*x)*c - b^2) / (8*(x*x)*x))
            = b * (4*(x*x)*c - b^2) / (8*(x*x)^2) by field_simp]
        rw [eq_div_iff (by simp [hx])]
        linear_combination hd
      · rw [div_pow, eq_div_iff (by simp [hx])]
        linear_combination he
    · subst ha hb
      obtain ⟨y, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
      by_cases hy : y = 0
      · subst hy
        have hd : d = 0 := by
          have : d^2 = 0 := by rw [hde]; ring
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        subst hd
        obtain ⟨w, rfl⟩ := IsAlgClosed.exists_eq_mul_self e
        exact ⟨0, 0, w, by ring, by ring, by ring, by ring, by ring⟩
      · refine ⟨0, y, d / (2*y), by ring, by ring, by ring, ?_, ?_⟩
        · field_simp
        · rw [div_pow, eq_div_iff (by simp [hy])]
          linear_combination -hde
