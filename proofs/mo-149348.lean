import OMAStatements.S_mo_149348

open scoped TensorProduct BigOperators

/-- The matrix inverse argument from Sébastien Palcoux's comment on MathOverflow 149348.
The counit identity and invertibility give the identity matrix after applying the counit. -/
theorem OMA.solution : type_of% @OMA.S_mo_149348.main := by
  intro A n _ _ _ _ _ u hcomul _ hright
  let counitMatrix : Matrix n n A :=
    u.map fun x => algebraMap ℂ A (Coalgebra.counit x)
  let repr (i j : n) : Coalgebra.Repr ℂ (u i j) n :=
    ⟨Finset.univ, u i, (fun k => u k j), (hcomul i j).symm⟩
  have hcounit : counitMatrix * u = u := by
    ext i j
    simpa only [counitMatrix, Matrix.mul_apply, Matrix.map_apply, repr, Algebra.smul_def]
      using Coalgebra.sum_counit_smul (repr i j)
  have hcounit_one : counitMatrix = 1 := calc
    counitMatrix = counitMatrix * (u * u.conjTranspose) := by rw [hright, mul_one]
    _ = (counitMatrix * u) * u.conjTranspose := (mul_assoc _ _ _).symm
    _ = 1 := by rw [hcounit, hright]
  have hantipode : u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) * u = 1 := by
    rw [← hcounit_one]
    ext i j
    simpa only [counitMatrix, Matrix.mul_apply, Matrix.map_apply, repr]
      using HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (repr i j)
  exact left_inv_eq_right_inv hantipode hright
