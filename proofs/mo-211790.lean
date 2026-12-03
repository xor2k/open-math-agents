import OMAStatements.S_mo_211790
open OMA.S_mo_211790

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  classical
  intro n w m i₀ hm hw hmin
  constructor
  · intro x hx hnorm
    have hsquare (i : Fin n) : x i ^ 2 ≤ 1 := by
      rw [← hnorm]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hunit (i : Fin n) : x i ≤ 1 := by
      nlinarith [hsquare i, sq_nonneg (x i - 1)]
    have hsum : 1 ≤ ∑ i, x i := by
      calc
        1 = ∑ i, x i ^ 2 := hnorm.symm
        _ ≤ ∑ i, x i := by
          apply Finset.sum_le_sum
          intro i _
          nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr (hunit i))]
    calc
      m = m * 1 := by rw [mul_one]
      _ ≤ m * (∑ i, x i) := mul_le_mul_of_nonneg_left hsum hm
      _ = ∑ i, m * x i := by rw [Finset.mul_sum]
      _ ≤ ∑ i, w i * x i := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (hx i)
  · let x : Fin n → ℝ := fun i => if i = i₀ then 1 else 0
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = i₀ <;> simp [x, hi]
    · have h (i : Fin n) : x i ^ 2 = x i := by
        by_cases hi : i = i₀ <;> simp [x, hi]
      simp [h, x, Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [x, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', hw]
