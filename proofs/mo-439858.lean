import OMAStatements.S_mo_439858
open OMA.S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP h
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro hzero
    apply hP
    apply MvPolynomial.rename_injective e e.injective
    simpa only [map_zero] using hzero
  · intro z
    rw [MvPolynomial.eval_rename]
    exact h z
