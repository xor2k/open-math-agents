import OMAStatements.S_mo_202051

open OMA.S_mo_202051

theorem OMA.solution : type_of% @OMA.S_mo_202051.main := by
  intro X Y Z P _ _ _ _ _ _ _ _ n k _ _ piPull inc j p dx dy dz push E u C
    hDegree hRestrict hE hDivisor hProjection hNormalize hRelation D q
  have hPush (a : ℕ) : push (u ^ a) = coeff k C a := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases ha : a < k
      · rw [coeff, dif_pos ha]
        exact hNormalize a ha
      · have hk : k ≤ a := Nat.le_of_not_gt ha
        have hPow : u ^ a = -∑ i : Fin k, p (C i) * u ^ (a - k + i.val) := by
          calc
            u ^ a = u ^ k * u ^ (a - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
            _ = _ := by
              rw [hRelation, neg_mul, Finset.sum_mul]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_assoc, ← pow_add, Nat.add_comm i.val]
        rw [hPow, map_neg, map_sum, coeff, dif_neg ha]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hProjection, ih _ (by have := i.isLt; omega)]
  have hMixed (b a : ℕ) :
      dy ((piPull D) ^ b * E ^ (a + 1)) =
        (-1 : ℚ) ^ a * dz ((inc D) ^ b * coeff k C a) := by
    rw [pow_succ, ← mul_assoc, hDivisor, map_mul, map_pow, map_pow, hRestrict, hE,
      ← map_pow p, ← neg_one_smul ℚ u, smul_pow, mul_smul_comm, map_smul,
      hProjection, hPush, map_smul, smul_eq_mul]
  have hBase : dy ((piPull D) ^ n) = dx (D ^ n) := by
    rw [← map_pow piPull, hDegree]
  rw [add_comm (piPull D), add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    map_add, map_sum, hBase]
  rw [add_comm (dx _)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm ((q • E) ^ (a + 1)), mul_comm _ (↑(n.choose (a + 1)) : Y), ← nsmul_eq_mul,
    map_nsmul, smul_pow, mul_smul_comm, map_smul, hMixed, nsmul_eq_mul, smul_eq_mul]
  ring
