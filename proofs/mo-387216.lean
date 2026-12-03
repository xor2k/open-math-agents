import OMAStatements.S_mo_387216

open OMA.S_mo_387216

/--
By the mixed-product property, as in Igor Khavkine's comment on MathOverflow 387216,
the phase of each product is the product of the phases of its Pauli factors.
The Kronecker multiplication and scalar rewrites also appear in the Sylvester doubling
proof in `proofs/Hadamard.HadamardConjecture.variants.first_cases.lean`.
-/
theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  obtain ⟨hyx, hxz, hxy, hyz, hzz, hxi, hyy⟩ :
      PY * PX = (-Complex.I) • PZ ∧
      PX * PZ = (-Complex.I) • PY ∧
      PX * PY = Complex.I • PZ ∧
      PY * PZ = Complex.I • PX ∧
      PZ * PZ = PI ∧
      PX * PI = PX ∧
      PY * PY = PI := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext1 i j <;> fin_cases i <;> fin_cases j <;>
      simp [PX, PY, PZ, PI, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Complex.I_mul_I]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [str3, ← Matrix.mul_kronecker_mul]
  · simp only [hyx, hxz, hzz, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      neg_mul_neg, Complex.I_mul_I]
    rw [neg_one_smul]
  · simp only [hxy, hyz, hzz, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      Complex.I_mul_I]
    rw [neg_one_smul]
  · simp only [hxy, hxi, hyy, Matrix.smul_kronecker]
