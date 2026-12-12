import OMAStatements.S_mo_334171
import Mathlib

open OMA.S_mo_334171

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_334171.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ z w s hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [matDet, bundleTrans]
    all_goals
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, bundleTrans, bundleTransInv, matOne, matDiag] <;> grind
  · intro R _ k z w t u hz ht
    have hs : t ^ k * u ^ k = 1 := by rw [← mul_pow, ht, one_pow]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, gaugeInf]
    case refine_3 => simp [matDet, gaugeZero]
    all_goals
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, gaugeInf, gaugeInfInv, gaugeZero, gaugeZeroInv,
          bundleTrans, matOne, matDiag] <;> grind
  · intro R _ h
    rintro ⟨p00, p01, p10, p11, b00, b01, b10, b11, q00, q01, q10, q11,
      _, e, _, f, g⟩
    have x : 0 = b01 0 := congrFun e 1
    have y : 0 = b11 0 := congrFun f 1
    have a := congrFun (congrFun g 0) 0
    have b := congrFun (congrFun g 0) 1
    have c := congrFun (congrFun g 1) 0
    have d := congrFun (congrFun g 1) 1
    simp [matMul, matOne, ← x, ← y] at a b c d
    apply h
    calc
      0 = (b00 0 * q01 0) * (b10 0 * q00 0) := by rw [b, zero_mul]
      _ = (b00 0 * q00 0) * (b10 0 * q01 0) := by ring
      _ = 1 := by rw [a, d, one_mul]
