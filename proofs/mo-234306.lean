import OMAStatements.S_mo_234306

open Polynomial

-- Shadow of Felipe's MathOverflow comment (question 234306) gives E × E as
-- a counterexample for a = 1. Its reciprocal Frobenius polynomial is a square.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro h
  obtain ⟨p, hp, hdegree⟩ := (h 0 1 (by norm_num)).nonempty
  let _ : NeZero p := ⟨hp.1.ne_zero⟩
  let f : Polynomial (ZMod p) := 1 - C (OMA.S_mo_234306.trace 0 1 p : ZMod p) * X
  change 4 - (f ^ 2).natDegree = 1 at hdegree
  have hlinear : f.natDegree ≤ 1 := by
    calc
      f.natDegree ≤ max (0 : ℕ) 1 :=
        natDegree_sub_le_of_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = 1 := zero_max _
  have hsquare : (f ^ 2).natDegree ≤ 2 := natDegree_pow_le_of_le 2 hlinear
  omega
