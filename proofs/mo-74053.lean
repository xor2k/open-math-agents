import OMAStatements.S_mo_74053

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold D
    positivity
  · intro x y
    unfold D
    simp only [dist_comm]
  · intro x y
    unfold D
    constructor
    · intro h
      have h0 : 0 ≤ dist (x 0) (y 0) := dist_nonneg
      have h1 : 0 ≤ dist (x 1) (y 1) := dist_nonneg
      have h2 : 0 ≤ dist (x 2) (y 2) := dist_nonneg
      have h3 : 0 ≤ dist (x 3) (y 3) := dist_nonneg
      have e0 : x 0 = y 0 := dist_eq_zero.mp (by linarith)
      have e1 : x 1 = y 1 := dist_eq_zero.mp (by linarith)
      have e2 : x 2 = y 2 := dist_eq_zero.mp (by linarith)
      have e3 : x 3 = y 3 := dist_eq_zero.mp (by linarith)
      ext i
      fin_cases i <;> assumption
    · rintro rfl
      simp
  · intro x y z
    unfold D
    have t0 := dist_triangle (x 0) (y 0) (z 0)
    have t1 := dist_triangle (x 1) (y 1) (z 1)
    have t2 := dist_triangle (x 2) (y 2) (z 2)
    have t3 := dist_triangle (x 3) (y 3) (z 3)
    linarith
