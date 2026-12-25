import OMAStatements.S_mo_514279

open OMA.S_mo_514279

namespace OMA.P_mo_514279

lemma abs_le_add_dist (a x : ℝ) : |x| ≤ |a| + |a - x| := by
  calc
    |x| = |a + (x - a)| := by rw [add_sub_left_comm, sub_self, add_zero]
    _ ≤ |a| + |x - a| := abs_add_le _ _
    _ = |a| + |a - x| := by rw [abs_sub_comm x a]

lemma eval_distance (P : Polynomial ℤ) (a x : ℝ) (h : |a - x| ≤ 1) :
    |Polynomial.aeval a P - Polynomial.aeval x P| ≤
      |a - x| * liouvilleConst P a := by
  have hm : max |a| |x| ≤ |a| + 1 :=
    max_le (by linarith) ((abs_le_add_dist a x).trans (add_le_add_right h _))
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, algebraMap_int_eq,
    Int.coe_castRingHom, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold liouvilleConst
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  have hk : |a ^ k - x ^ k| ≤ |a - x| * k * (|a| + 1) ^ (k - 1) :=
    (abs_pow_sub_pow_le (a := a) (b := x) (n := k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hm _)
        (by positivity))
  calc
    |(P.coeff k : ℝ)| * |a ^ k - x ^ k| ≤
        |(P.coeff k : ℝ)| * (|a - x| * k * (|a| + 1) ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by ring

end OMA.P_mo_514279

open OMA.P_mo_514279

theorem OMA.solution : type_of% @OMA.S_mo_514279.main := by
  intro P a ha hroot
  let C := liouvilleConst P a
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have lower (p : ℤ) (q : ℕ) (hq : 0 < q) :
      1 / (C * (q : ℝ) ^ P.natDegree) ≤ |a - (p : ℝ) / q| := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hd : 0 < (q : ℝ) ^ P.natDegree := pow_pos hqpos _
    by_cases h : |a - (p : ℝ) / q| ≤ 1
    · have hne : (P.map (algebraMap ℤ ℝ)).eval ((p : ℝ) / (q : ℤ)) ≠ 0 := by
        simpa only [Polynomial.eval_map_algebraMap, Int.cast_natCast] using hroot p q hq
      have he : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree *
          |Polynomial.aeval ((p : ℝ) / q) P| := by
        simpa only [Polynomial.eval_map_algebraMap, Int.cast_natCast] using
          one_le_pow_mul_abs_eval_div (Int.natCast_pos.mpr hq) hne
      have hb := eval_distance P a ((p : ℝ) / q) h
      rw [ha, zero_sub, abs_neg] at hb
      apply (div_le_iff₀ (mul_pos hCpos hd)).mpr
      calc
        1 ≤ (q : ℝ) ^ P.natDegree * |Polynomial.aeval ((p : ℝ) / q) P| := he
        _ ≤ (q : ℝ) ^ P.natDegree * (|a - (p : ℝ) / q| * C) :=
          mul_le_mul_of_nonneg_left hb hd.le
        _ = _ := by ring
    · exact ((div_le_one (mul_pos hCpos hd)).mpr
        (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hq1))).trans (le_of_lt (lt_of_not_ge h))
  refine ⟨hC, lower, ?_⟩
  intro A hA p q hq happrox
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd : 0 < (q : ℝ) ^ P.natDegree := pow_pos hqpos _
  have hqBound : (q : ℝ) ≤ A * C := by
    have h := (div_le_div_iff₀ (mul_pos hCpos hd) (pow_pos hqpos _)).mp
      ((lower p q hq).trans happrox)
    rw [one_mul, pow_succ] at h
    exact (mul_le_mul_iff_of_pos_right hd).mp (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
  have hdist : |a - (p : ℝ) / q| ≤ A :=
    happrox.trans (div_le_self hA.le (one_le_pow₀ hq1))
  have hpDiv : |(p : ℝ)| / (q : ℝ) ≤ |a| + A := by
    simpa only [abs_div, abs_of_pos hqpos] using
      (abs_le_add_dist a ((p : ℝ) / q)).trans (add_le_add_right hdist _)
  have hpBound : |(p : ℝ)| ≤ (A * C) * (|a| + A) :=
    ((div_le_iff₀ hqpos).mp hpDiv).trans (by
      rw [mul_comm (|a| + A) (q : ℝ)]
      exact mul_le_mul_of_nonneg_right hqBound (by positivity))
  have hpFloor : p.natAbs ≤ ⌊(A * C) * (|a| + A)⌋₊ := by
    apply Nat.le_floor
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hpBound
  have hpInt : |p| ≤ (⌊(A * C) * (|a| + A)⌋₊ : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hpFloor
  unfold explicitSolutionBox
  exact Finset.mk_mem_product (Finset.mem_Icc.mpr (abs_le.mp hpInt))
    (Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqBound⟩)
