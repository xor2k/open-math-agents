import OMAStatements.S_mo_93337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have : b*c = 0 := by nlinarith [sq_nonneg (a*b), sq_nonneg (b*c), sq_nonneg (a*d), sq_nonneg (c*d), sq_nonneg (b-c), sq_nonneg (a-d), sq_nonneg (a+d), sq_nonneg (b+c)]
  nlinarith
