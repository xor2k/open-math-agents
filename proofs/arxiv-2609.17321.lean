import OMAStatements.S_arxiv_2609_17321

open OMA.S_arxiv_2609_17321

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17321.main := by
  intro q α β i j hq hα hβ
  have hs : 0 < α + β := add_pos hα hβ
  have hw : α / (α + β) + β / (α + β) = 1 := by
    rw [← add_div, div_self (ne_of_gt hs)]
  have harg :
      α / (α + β) * (Real.log q * (i / α)) +
        β / (α + β) * (Real.log q * (j / β)) =
      Real.log q * ((i + j) / (α + β)) := by
    field_simp [ne_of_gt hα, ne_of_gt hβ, ne_of_gt hs]
  have h := convexOn_exp.2
    (Set.mem_univ (Real.log q * (i / α)))
    (Set.mem_univ (Real.log q * (j / β)))
    (div_nonneg hα.le hs.le) (div_nonneg hβ.le hs.le) hw
  simp only [smul_eq_mul] at h
  rw [harg] at h
  simp only [Real.rpow_def_of_pos hq]
  calc
    _ ≤ (α + β) * (α / (α + β) * Real.exp (Real.log q * (i / α)) +
        β / (α + β) * Real.exp (Real.log q * (j / β))) :=
      mul_le_mul_of_nonneg_left h hs.le
    _ = _ := by
      field_simp [ne_of_gt hs]
