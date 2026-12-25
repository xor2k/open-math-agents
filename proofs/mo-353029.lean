import OMAStatements.S_mo_353029

theorem OMA.solution : type_of% @OMA.S_mo_353029.main := by
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnorm : ∀ k : ℕ, ‖(p : ℚ_[p]) ^ k‖ = ((p : ℝ) ^ k)⁻¹ := by
    intro k
    have hpn : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
    rw [norm_pow, hpn, inv_pow]
  refine ⟨?_, ?_⟩
  · intro k
    refine ⟨k + 1, ?_⟩
    rw [norm_mul, norm_inv, hnorm, hnorm, inv_inv, pow_succ, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hp0 k).ne', one_mul]
    exact hp1
  · intro ι _ x
    have hbound : ∀ i, ∃ N : ℕ, ‖x i‖ < (p : ℝ) ^ N := fun i =>
      pow_unbounded_of_one_lt _ hp1
    choose N hN using hbound
    refine ⟨∑ i, N i, ?_⟩
    intro i
    have hle : N i ≤ ∑ j, N j := Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
      (Finset.mem_univ i)
    have hpow : (p : ℝ) ^ N i ≤ (p : ℝ) ^ (∑ j, N j) := pow_le_pow_right₀ hp1.le hle
    rw [norm_mul, hnorm, inv_mul_le_iff₀ (pow_pos hp0 _), mul_one]
    exact (hN i).le.trans hpow
