import OMAStatements.S_mo_407264

open OMA.S_mo_407264

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  have hneg (z : ℂ) : objective h (-l) z = objective h l (-z) := by
    simp only [objective, Complex.ofReal_neg, neg_sq, mul_neg, neg_mul]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨-z, (hneg z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by simpa only [neg_neg] using hneg (-z)⟩
