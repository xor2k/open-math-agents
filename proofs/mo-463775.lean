import OMAStatements.S_mo_463775

open OMA.S_mo_463775 (square)

private theorem square_single {R : Type*} [Ring R] (a b : R) (m n : ℤ) :
    square (AddMonoidAlgebra.single a m) (AddMonoidAlgebra.single b n) =
      AddMonoidAlgebra.single (a * b) (m * n) := by
  simp only [square, AddMonoidAlgebra.coeff_single, MonoidAlgebra.ofCoeff_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, AddMonoidAlgebra.ofCoeff_single]

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  constructor
  · intro R _ r s t
    constructor <;>
      simp only [AddMonoidAlgebra.single_mul_single, square_single, one_mul, mul_add, add_mul]
  · refine ⟨AddMonoidAlgebra.single 0 2, AddMonoidAlgebra.single 0 1,
      AddMonoidAlgebra.single 0 1, ?_⟩
    intro h
    simp only [AddMonoidAlgebra.single_mul_single, square_single, zero_add, zero_mul, mul_one] at h
    have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ ℤ => f.coeff 0) h
    norm_num [AddMonoidAlgebra.coeff_single] at hcoeff
