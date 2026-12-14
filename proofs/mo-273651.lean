import OMAStatements.S_mo_273651
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_273651

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_273651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ e1 e2 a0 a1 b0 b1 M N
    repeat' apply And.intro
    all_goals
      try funext i j; fin_cases i <;> fin_cases j
    all_goals
      simp [matTrace, matMul, matSub, matAdd, matSmul, nhY1, nhY2, nhPsi1,
        matOne, matZero, mat2] <;> ring
  · intro B _ e1 e2
    constructor
    · intro r s
      fin_cases r <;> fin_cases s <;>
        simp [nhPBW, nhDualPBW, matTrace, matMul, matSub, matAdd, matSmul,
          nhY1, nhPsi1, matOne, mat2] <;> ring
    · intro A
      refine ⟨?_, ?_, ?_⟩
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [nhPBW, nhDualPBW, matTrace, matMul, matSub, matAdd, matSmul,
            nhY1, nhPsi1, matOne, mat2] <;> ring
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [nhPBW, nhDualPBW, matTrace, matMul, matSub, matAdd, matSmul,
            nhY1, nhPsi1, matOne, mat2] <;> ring
      · intro h
        have h0 := h ⟨0, by decide⟩
        have h1 := h ⟨1, by decide⟩
        have h2 := h ⟨2, by decide⟩
        have h3 := h ⟨3, by decide⟩
        simp [nhPBW, matTrace, matMul, nhY1, nhPsi1, matOne, mat2] at h2 h3
        simp [nhPBW, matTrace, matMul, nhY1, matOne, mat2, h2, h3] at h0 h1
        funext i j
        fin_cases i <;> fin_cases j <;> simp [matZero, mat2, h0, h1, h2, h3]
  · intro B _ e1 e2 M N
    repeat' apply And.intro
    all_goals
      try funext i j; fin_cases i <;> fin_cases j
    all_goals
      simp [klrAntiInv, klrJ, klrJInv, matTranspose, matTrace, matMul,
        nhY1, nhY2, nhPsi1, matOne, mat2] <;> ring
  · intro B _ x1 x2 pij pji M N
    repeat' apply And.intro
    all_goals
      try funext i j; fin_cases i <;> fin_cases j
    all_goals
      simp [colEij, colEji, colPsi1, colY1, colY2, signGauge, matTranspose,
        matTrace, matMul, matAdd, matSmul, matOne, matZero, mat2] <;> ring
