import OMAStatements.S_mo_245324
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_245324.main := by
  intro A _ _ _ _ F hstar hsq
  have half (x : A) : (1 / 2 : ℂ) • (x + x) = x := by
    rw [← two_smul ℂ x, smul_smul]
    norm_num
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm,
      show (1 + F) * (1 + F) = (1 + F) + (1 + F) by
        simp only [add_mul, mul_add, one_mul, mul_one, hsq]
        abel, half]
  · rw [smul_mul_assoc, mul_smul_comm,
      show (1 - F) * (1 - F) = (1 - F) + (1 - F) by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hsq]
        abel, half]
  · rw [star_smul, star_add, star_one, hstar, star_div₀, star_one, star_ofNat]
  · rw [star_smul, star_sub, star_one, hstar, star_div₀, star_one, star_ofNat]
  · rw [← smul_add, show (1 + F) + (1 - F) = 1 + 1 by abel, half]
  · rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_sub, mul_one, hsq,
      show (1 - F) + (F - 1) = 0 by abel, smul_zero, smul_zero]
  · rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_add, mul_one, hsq,
      show (1 + F) - (F + 1) = 0 by abel, smul_zero, smul_zero]
  · rw [← smul_sub, show (1 + F) - (1 - F) = F + F by abel, half]
  · intro a
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [← smul_sub, ← smul_sub, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num,
      one_smul, show (1 + F) * a * (1 - F) - (1 - F) * a * (1 + F) =
        (F * a - a * F) + (F * a - a * F) by
          simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one]
          abel, half]
