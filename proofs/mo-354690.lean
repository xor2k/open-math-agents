import OMAStatements.S_mo_354690

/-!
Source: https://mathoverflow.net/questions/354690
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Kahler torus T^4: a translation-invariant 2-form with coefficients a..f is symplectic iff its 4x4 skew matrix is nondegenerate, and det = (af - be + cd)^2 (Pfaffian squared). Invariant forms on T^4 only; formality of other symplectic forms is not settled here.
-/

theorem helper_354690 (a b c d e f : ℝ) :
    Matrix.det !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]
      = (a*f - b*e + c*d)^2 := by
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, e1, e2, e3]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_354690.main := @helper_354690
