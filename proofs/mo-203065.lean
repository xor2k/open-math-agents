import OMAStatements.S_mo_203065

/- The signed representatives realize the central extension viewpoint of
   Urs Schreiber's answer at https://mathoverflow.net/a/224141.
   The obstruction to a lift is the failure of the two generators to commute. -/
open OMA.S_mo_203065 in
theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  let X : M := !![0, 1; 1, 0]
  let Z : M := !![1, 0; 0, -1]
  let R : G → M
    | (false, false) => 1
    | (true, false) => X
    | (false, true) => Z
    | (true, true) => X * Z
  have hX : IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [X, Matrix.det_fin_two_of]
  have hZ : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [Z, Matrix.det_fin_two_of]
  refine ⟨R, rfl, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b
    · exact isUnit_one
    · exact hZ
    · exact hX
    · exact hX.mul hZ
  · intro g h
    -- Moving the diagonal generator past the swap contributes a sign.
    refine ⟨if g.2 && h.1 then -1 else 1, by split <;> norm_num, ?_⟩
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [R, X, Z, mul, Bool.xor, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.smul_apply]
  · rintro ⟨s, hs, hmul⟩
    have hcomm :
        (s (true, false) • X) * (s (false, true) • Z) =
          (s (false, true) • Z) * (s (true, false) • X) :=
      (hmul (true, false) (false, true)).trans (hmul (false, true) (true, false)).symm
    rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← mul_smul,
      mul_comm (s (false, true)) (s (true, false))] at hcomm
    have hXZ := smul_right_injective (M := M)
      (mul_ne_zero (hs (true, false)) (hs (false, true))) hcomm
    have hentry := congrArg (fun A : M => A 0 1) hXZ
    norm_num [X, Z, Matrix.mul_apply, Fin.sum_univ_two] at hentry
