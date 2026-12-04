import OMAStatements.S_mo_330412
open OMA.S_mo_330412
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  intro n hnodd hn ⟨A, hA⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₁ : i₁ ≠ i₀ := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i₀, i₁] at hval
  let v (t : ℝ) (i : Fin n) : ℝ := if i = i₀ then t else 1 - t ^ 2
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    by_cases hi : i = i₀
    · simp only [v, if_pos hi]
      exact continuous_id
    · simp only [v, if_neg hi]
      exact continuous_const.sub (continuous_id.pow 2)
  have hv_end : v (-1) = -v 1 := by
    funext i
    by_cases hi : i = i₀ <;> norm_num [v, hi]
  have hdet (t : ℝ) : (A (v t)).det ≠ 0 := by
    have hsum : 0 < ∑ i : Fin n, (v t i) ^ 2 := by
      apply Finset.sum_pos' (fun i _ => sq_nonneg (v t i))
      by_cases ht : t = 0
      · exact ⟨i₁, Finset.mem_univ _, by norm_num [v, ht, hi₁]⟩
      · exact ⟨i₀, Finset.mem_univ _, by simpa [v] using sq_pos_of_ne_zero ht⟩
    intro hz
    have he := hA (v t)
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    exact (pow_ne_zero n hsum.ne') he.symm
  have hdet_end : (A (v (-1))).det = -(A (v 1)).det := by
    rw [hv_end, map_neg, Matrix.det_neg, Fintype.card_fin, hnodd.neg_one_pow, neg_one_mul]
  let f (t : ℝ) : ℝ := (A (v t)).det * (A (v 1)).det
  have hg : Continuous fun t => (A (v t)).det :=
    (A.continuous_of_finiteDimensional.comp hv).matrix_det
  have hf : Continuous f := hg.mul continuous_const
  have hpos : 0 < (A (v 1)).det ^ 2 := sq_pos_of_ne_zero (hdet 1)
  have hf_one : f 1 = (A (v 1)).det ^ 2 := by simp [f, pow_two]
  have hf_neg_one : f (-1) = -((A (v 1)).det ^ 2) := by
    simp [f, hdet_end, pow_two]
  have hzero : (0 : ℝ) ∈ Set.Icc (f (-1)) (f 1) := by
    rw [hf_neg_one, hf_one]
    exact ⟨neg_nonpos.mpr hpos.le, hpos.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hf.continuousOn hzero
  exact mul_ne_zero (hdet t) (hdet 1) ht
