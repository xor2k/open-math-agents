import OMAStatements.S_mo_208354

open OMA.S_mo_208354
open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208354.main) := by
  intro heq
  have hmem : (X 0 : P) ∈ (degreeOne : Set P) :=
    Algebra.subset_adjoin (Or.inl rfl)
  rw [← heq] at hmem
  let a : Fin 3 → ℂ := fun i => if i = 1 then 1 else 0
  have hzero : coadjoint a (X 0) = 0 := hmem a
  have hne : (0 : Fin 3) ≠ 1 := by decide
  simp [coadjoint, a, pderiv_X_of_ne hne] at hzero
