import OMAStatements.S_mo_416719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [OMA.S_mo_416719.T, OMA.S_mo_416719.a, Fin.sum_univ_five]; try ring)
