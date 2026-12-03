import OMAStatements.S_mo_424042
open OMA.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  let d : Fin n → ℝ := fun i =>
    (u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2
  have hd_nonneg (i : Fin n) : 0 ≤ d i := by
    dsimp [d]
    positivity
  have hd_sum : (∑ i, d i) = 0 := by
    calc
      (∑ i, d i) =
          ∑ i, (3 * ((u i)^2 + (v i)^2 + (w i)^2) - (u i + v i + w i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [d]
        ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib, hu, hv, hw, hsum]
        norm_num
  have hpoint (i : Fin n) : u i = v i ∧ v i = w i := by
    have hi : d i ≤ 0 := hd_sum ▸
      Finset.single_le_sum (fun j _ => hd_nonneg j) (Finset.mem_univ i)
    dsimp [d] at hi
    have eq_of_sq_zero (a b : ℝ) (h : (a - b)^2 = 0) : a = b := by
      have hm : (a - b) * (a - b) = 0 := by simpa only [pow_two] using h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).elim id id)
    constructor
    · apply eq_of_sq_zero
      nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i),
        sq_nonneg (w i - u i)]
    · apply eq_of_sq_zero
      nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i),
        sq_nonneg (w i - u i)]
  exact ⟨funext fun i => (hpoint i).1, funext fun i => (hpoint i).2⟩
