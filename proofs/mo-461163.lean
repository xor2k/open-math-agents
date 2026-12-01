import OMAStatements.S_mo_461163

open OMA.S_mo_461163

theorem OMA.solution : type_of% @OMA.S_mo_461163.main := by
  constructor
  · refine ⟨0, 0, 1, ?_, ?_⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro x y
      simpa using neg_nonpos.mpr (sq_nonneg y)
    · rintro ⟨p, _, hp⟩
      have h := hp 0 (by norm_num)
      norm_num at h
  · refine ⟨-1, ?_, ?_⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro D _ h01 _
      norm_num [h01]
    · rintro ⟨p, _, hp⟩
      let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
      have hD : contraction D := by
        intro x y
        simpa [D] using (le_add_of_nonneg_left (a := y ^ 2) (sq_nonneg x))
      have h01 : D 0 1 = 1 := by simp [D]
      have h := hp D hD
      norm_num [h01] at h
