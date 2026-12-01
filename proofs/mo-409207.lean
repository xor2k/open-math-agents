import OMAStatements.S_mo_409207

theorem OMA.solution : type_of% @OMA.S_mo_409207.main := by
  intro A B _ _ f g p d _ hcoprime hcomp x hx
  rintro ⟨y, hy⟩
  obtain ⟨a, b, hab⟩ := hcoprime
  have hdx : (p : ℤ) • g y = d • x := by
    rw [← map_zsmul, hy, hcomp x]
  apply hx
  refine ⟨a • g y + b • x, ?_⟩
  calc
    (p : ℤ) • (a • g y + b • x) = a • (d • x) + b • ((p : ℤ) • x) := by
      rw [zsmul_add, smul_comm (p : ℤ) a, smul_comm (p : ℤ) b, hdx]
    _ = (a * d + b * (p : ℤ)) • x := by
      rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = x := by rw [hab, one_zsmul]
