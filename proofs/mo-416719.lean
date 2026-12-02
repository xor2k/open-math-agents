import OMAStatements.S_mo_416719
import Mathlib.Tactic.Ring

open scoped BigOperators
open OMA.S_mo_416719

/-- Each pairing of distinct rows is a sum of five terms that cancel as polynomials in (q). -/
theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [Fin.sum_univ_five, a, T] <;> ring
