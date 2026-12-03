import OMAStatements.S_mse_1726236

open OMA.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have prime_gt_one (p : ℕ) (hp : p.Prime) : (1 : ℚ) < (p : ℚ) := by
    exact_mod_cast hp.one_lt
  have product_step (n : ℕ) (hn : 0 < n) :
      product n = product (n - 1) *
        (if n.Prime then (1 - 1 / (n : ℚ))⁻¹ else 1) := by
    have hs : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    unfold product
    rw [hs, Finset.prod_range_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have h := prime_gt_one p hp
      have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
      exact inv_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hp0).2 (by simpa using h)))
    · exact zero_lt_one
  · intro p hp
    have h := prime_gt_one p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
    have hm : 0 < (p : ℚ) - 1 := sub_pos.mpr h
    have hfactor : (1 - 1 / (p : ℚ))⁻¹ = (p : ℚ) / ((p : ℚ) - 1) := by
      have hdiv : 1 - 1 / (p : ℚ) = ((p : ℚ) - 1) / (p : ℚ) := by
        field_simp [ne_of_gt hp0] <;> ring
      rw [hdiv, inv_div]
    rw [product_step p hp.pos, if_pos hp, hfactor]
    field_simp [ne_of_gt hm] <;> ring
  · intro n hn hnp
    rw [product_step n hn, if_neg hnp, mul_one]
