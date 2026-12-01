import OMAStatements.S_mo_284972

open Polynomial OMA.S_mo_284972

theorem OMA.solution : type_of% @OMA.S_mo_284972.main := by
  intro hmono
  have hzero : (1 : ℂ[X]) ∈ exactDegree 0 := by
    simp [exactDegree]
  have hone : (1 : ℂ[X]) ∈ exactDegree 1 :=
    hmono (show (0 : ℤ) ≤ 1 by decide) hzero
  simp [exactDegree] at hone
