import OMAStatements.S_mo_287773

open Polynomial OMA.S_mo_287773

private theorem roundDistance_neg (x : ℝ) :
    |-x - (round (-x) : ℝ)| = |x - (round x : ℝ)| := by
  have nearest (y : ℝ) : |-y - (round (-y) : ℝ)| ≤ |y - (round y : ℝ)| := by
    calc
      |-y - (round (-y) : ℝ)| ≤ |-y - ((-round y : ℤ) : ℝ)| :=
        round_le (-y) (-round y)
      _ = |y - (round y : ℝ)| := by
        rw [Int.cast_neg, show -y - -(round y : ℝ) = -(y - (round y : ℝ)) by ring,
          abs_neg]
  exact le_antisymm (nearest x) (by simpa using nearest (-x))

-- adapted from `OMA.solution` in proofs/oeis-a265739.lean
private theorem dirichletBound (x : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ |x * k - (round (x * k) : ℝ)| ≤ 1 / (N : ℝ) := by
  obtain ⟨k, hk, hkN, h⟩ := Real.exists_nat_abs_mul_sub_round_le x hN
  refine ⟨k, hk, hkN, ?_⟩
  rw [mul_comm x]
  exact h.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 hN) (by linarith))

theorem OMA.solution : type_of% @OMA.S_mo_287773.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hquad : (X - C (√(2 : ℝ))) * (X - C (-√(2 : ℝ))) = X ^ 2 - 2 := by
      simp only [map_neg, sub_neg_eq_add]
      calc
        (X - C (√(2 : ℝ))) * (X + C (√(2 : ℝ))) =
            X ^ 2 - (C (√(2 : ℝ))) ^ 2 := by ring
        _ = X ^ 2 - 2 := by rw [← map_pow, hs, map_ofNat]
    rw [Fin.prod_univ_four, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    change (X - C (√(2 : ℝ))) * (X - C (√(2 : ℝ))) *
      (X - C (-√(2 : ℝ))) * (X - C (-√(2 : ℝ))) = (X ^ 2 - 2) ^ 2
    rw [← hquad]
    ring
  · intro i
    fin_cases i <;> first | exact irrational_sqrt_two | exact irrational_sqrt_two.neg
  · refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) ?_
    exact Finset.prod_eq_zero (i := (1 : Fin 4)) (by decide) (sub_self _)
  · rintro ⟨c, hc, h⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (max (4 / c) 1)
    have hM1 : (1 : ℝ) < M := (le_max_right _ _).trans_lt hM
    have hM0 : 0 < (M : ℝ) := zero_lt_one.trans hM1
    have hMnat : 0 < M := Nat.cast_pos.mp hM0
    obtain ⟨k, hk, hkM, happrox⟩ := dirichletBound (√(2 : ℝ)) (pow_pos hMnat 3)
    have hsum : (∑ i, |rts i * (k : ℝ) - (round (rts i * k) : ℝ)|) =
        4 * |√(2 : ℝ) * k - (round (√(2 : ℝ) * k) : ℝ)| := by
      let d (x : ℝ) : ℝ := |x - (round x : ℝ)|
      let x : ℝ := √(2 : ℝ) * k
      rw [Fin.sum_univ_four]
      change d x + d x + d (-√(2 : ℝ) * k) + d (-√(2 : ℝ) * k) = 4 * d x
      have hneg : d (-√(2 : ℝ) * k) = d x := by
        dsimp [d, x]
        rw [neg_mul, roundDistance_neg]
      rw [hneg]
      ring
    have hpow : (M : ℝ)⁻¹ ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hcast : (k : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hkM
      calc
        (M : ℝ)⁻¹ = ((M : ℝ) ^ 3) ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast_mul hM0.le]
          norm_num [Real.rpow_neg_one]
        _ ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk) hcast (by norm_num)
    have hlarge : 4 / c < (M : ℝ) := (le_max_left _ _).trans_lt hM
    have hsmall : 4 / (M : ℝ) ^ 3 < c * (M : ℝ)⁻¹ := by
      have hcube : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hM1.le
      calc
        4 / (M : ℝ) ^ 3 ≤ 4 / (M : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hcube
        _ = (4 / (M : ℝ)) / M := by rw [div_div, pow_two]
        _ < c * (M : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]
          exact div_lt_div_of_pos_right (by rwa [div_lt_iff₀ hM0, mul_comm, ← div_lt_iff₀ hc]) hM0
    have hupper : (∑ i, |rts i * (k : ℝ) - (round (rts i * k) : ℝ)|) ≤
        4 / (M : ℝ) ^ 3 := by
      rw [hsum, ← mul_one_div, ← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left happrox (by norm_num)
    exact (h k hk).not_gt (hupper.trans_lt (hsmall.trans_le
      (mul_le_mul_of_nonneg_left hpow hc.le)))
