import OMAStatements.S_mo_307791
import Mathlib.Tactic.NormNum

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  rintro ⟨p, q, hq, he⟩
  let f : ℂ[X] := (X + 3) ^ 3 * (X + 27)
  have hf : ¬ IsRoot f 0 := by
    change evalRingHom (0 : ℂ) f ≠ 0
    norm_num [f, map_add, map_mul, map_pow, map_ofNat]
  have hn : f ≠ 0 := fun h => hf (by rw [h]; simp [IsRoot])
  have hl := mul_ne_zero hn (pow_ne_zero 3 hq)
  have hr : X * p ^ 3 ≠ 0 := he ▸ hl
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hr
  have cube (r : ℂ[X]) (h : r ≠ 0) :
      rootMultiplicity 0 (r ^ 3) = 3 * rootMultiplicity 0 r := by
    have h2 := mul_ne_zero h h
    rw [pow_succ, pow_two, rootMultiplicity_mul (mul_ne_zero h2 h),
      rootMultiplicity_mul h2]
    omega
  have hx : rootMultiplicity (0 : ℂ) X = 1 := by
    simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) 1
  have hm := congrArg (rootMultiplicity (0 : ℂ)) he
  rw [rootMultiplicity_mul hl, rootMultiplicity_eq_zero hf, cube q hq,
    rootMultiplicity_mul hr, hx, cube p hp] at hm
  omega
