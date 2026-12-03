import OMAStatements.S_mo_445547

open Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  let P : ℝ[X] := ∏ i ∈ univ.erase k, (X - C (t i))
  have hdeg : P.natDegree < n + 1 := by
    calc P.natDegree ≤ ∑ i ∈ univ.erase k, (X - C (t i)).natDegree := natDegree_prod_le _ _
      _ = ∑ _i ∈ univ.erase k, 1 := by simp
      _ = (univ.erase k).card := by simp
      _ = n := by simp
      _ < n + 1 := Nat.lt_succ_self n
  have hsum : ∑ i : Fin (n + 1), c i * P.eval (t i) = 0 := by
    have hP : ∀ x, P.eval x = ∑ j ∈ range (n + 1), P.coeff j * x ^ j :=
      fun x => eval_eq_sum_range' hdeg x
    simp_rw [hP, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j hj_mem => ?_
    have hj : (∑ i : Fin (n + 1), c i • (fun j : Fin (n + 1) => (t i) ^ j.val))
        ⟨j, mem_range.mp hj_mem⟩ = 0 := by
      rw [hc]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    calc ∑ i : Fin (n + 1), c i * P.coeff j * t i ^ j
        = P.coeff j * ∑ i : Fin (n + 1), c i * t i ^ j := by
          rw [mul_sum]; congr 1; ext i; ring
      _ = 0 := by rw [hj, mul_zero]
  have hsingle : ∑ i : Fin (n + 1), c i * P.eval (t i) = c k * P.eval (t k) := by
    refine sum_eq_single k ?_ (fun hk => absurd (mem_univ k) hk)
    intro i _ hik
    have hzero : P.eval (t i) = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero (mem_erase.mpr ⟨hik, mem_univ i⟩) (sub_self (t i))
    rw [hzero, mul_zero]
  have hne : P.eval (t k) ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    rw [prod_ne_zero_iff]
    intro i hi
    exact sub_ne_zero.mpr (ht.ne (mem_erase.mp hi).1.symm)
  rw [hsingle] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hne
