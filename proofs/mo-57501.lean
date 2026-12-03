import OMAStatements.S_mo_57501

open OMA.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h₁, -, h₃⟩
  have hq : q = qi * qi := by simpa only [one_mul] using h₃
  rw [hq] at h₁
  have hne : ((qj * qj) * (qi * qi)).re ≠ ((qj * qi) * (qj * qi)).re := by
    norm_num [Quaternion]
    norm_num [qi, qj, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  exact hne (congrArg QuaternionAlgebra.re h₁)
