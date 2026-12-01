import OMAStatements.S_mo_358444
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_358444.main := by
  have hr : ∀ t : ℚ, OMA.S_mo_358444.restriction t = !![-2*t, 4-2*t; 4-2*t, -8] := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_358444.restriction, OMA.S_mo_358444.scaledPotential, OMA.S_mo_358444.basis,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> ring
  have hd : ∀ t : ℚ, (OMA.S_mo_358444.restriction t).det = 4 * OMA.S_mo_358444.denominator t := by
    intro t
    rw [hr, Matrix.det_fin_two_of]
    unfold OMA.S_mo_358444.denominator; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]; simp [OMA.S_mo_358444.denominator]
  · intro t ht
    have hdet : (OMA.S_mo_358444.restriction t).det ≠ 0 := by rw [hd]; exact mul_ne_zero (by norm_num) ht
    have hb : OMA.S_mo_358444.basis * !![-8, -(4-2*t); -(4-2*t), -2*t] * (OMA.S_mo_358444.basis).transpose
        = !![2*t-16, 12-2*t, 4; 12-2*t, -8, 2*t-4; 4, 2*t-4, -2*t] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_358444.basis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hd, hr, Matrix.adjugate_fin_two_of,
      Matrix.mul_smul, Matrix.smul_mul, hb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_358444.transition, Matrix.one_apply] <;>
      field_simp <;> (try simp only [OMA.S_mo_358444.denominator]) <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_358444.transition, OMA.S_mo_358444.denominator, Matrix.one_apply]
