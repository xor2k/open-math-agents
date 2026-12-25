import OMAStatements.S_mo_240231

namespace OMA.S_mo_240231_Disproof

open OMA.S_mo_240231

/-! ### Part 1: Refutation of `OrdinaryCasimirHopf` via an `N = 15` homometric pair -/

private def vecA : Fin 15 → ℕ :=
  ![24, 22, 20, 19, 18, 17, 13, 11, 9, 8, 7, 6, 5, 1, 0]

private def vecB : Fin 15 → ℕ :=
  ![25, 21, 20, 19, 17, 15, 14, 13, 12, 8, 6, 4, 3, 2, 1]

private lemma strictAnti_vecA : StrictAnti vecA := by
  intro i j h
  revert i j h
  decide

private lemma strictAnti_vecB : StrictAnti vecB := by
  intro i j h
  revert i j h
  decide

private lemma powerSum_vecA_eq_vecB :
    ∀ r ≤ 4, powerSum vecA r = powerSum vecB r := by
  intro r hr
  interval_cases r <;> decide

private lemma vecA_le_25 : ∀ i : Fin 15, vecA i ≤ 25 := by decide

private lemma vecB_le_25 : ∀ i : Fin 15, vecB i ≤ 25 := by decide

private lemma count_gapMultiset_eq_fin :
    ∀ k : Fin 26,
      Multiset.count k.val (gapMultiset vecA) =
        Multiset.count k.val (gapMultiset vecB) := by
  decide

private lemma not_mem_gapMultiset_of_gt {a : Fin 15 → ℕ} (ha : ∀ i, a i ≤ 25)
    {k : ℕ} (hk : 26 ≤ k) : k ∉ gapMultiset a := by
  intro hmem
  unfold gapMultiset at hmem
  rw [Multiset.mem_map] at hmem
  rcases hmem with ⟨p, _, hp⟩
  have hle : a p.1 - a p.2 ≤ 25 := le_trans (Nat.sub_le _ _) (ha p.1)
  omega

private lemma gapMultiset_vecA_eq_vecB :
    gapMultiset vecA = gapMultiset vecB := by
  ext k
  by_cases hk : k < 26
  · exact count_gapMultiset_eq_fin ⟨k, hk⟩
  · have hk26 : 26 ≤ k := Nat.le_of_not_lt hk
    rw [Multiset.count_eq_zero.mpr (not_mem_gapMultiset_of_gt vecA_le_25 hk26),
      Multiset.count_eq_zero.mpr (not_mem_gapMultiset_of_gt vecB_le_25 hk26)]

private def matLa : Matrix (Fin 15) (Fin 15) (ZMod 53) := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![44, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![36, 13, 29, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![15, 34, 22, 14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![46, 25, 24, 42, 35, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![10, 15, 31, 48, 7, 34, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 34, 3, 28, 38, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0],
  ![16, 13, 26, 26, 16, 4, 41, 7, 1, 0, 0, 0, 0, 0, 0],
  ![42, 35, 16, 29, 49, 1, 12, 41, 41, 1, 0, 0, 0, 0, 0],
  ![44, 5, 32, 16, 47, 29, 46, 26, 34, 25, 1, 0, 0, 0, 0],
  ![36, 45, 10, 3, 25, 27, 18, 5, 36, 48, 37, 1, 0, 0, 0],
  ![15, 52, 8, 30, 13, 19, 5, 5, 7, 47, 1, 2, 1, 0, 0],
  ![24, 24, 7, 51, 17, 8, 9, 25, 23, 30, 14, 18, 52, 1, 0],
  ![10, 7, 49, 31, 7, 47, 0, 18, 22, 50, 16, 2, 27, 19, 1]
]

private def matUa : Matrix (Fin 15) (Fin 15) (ZMod 53) := ![
  ![16, 44, 15, 46, 28, 47, 1, 16, 44, 36, 15, 46, 28, 13, 1],
  ![0, 13, 38, 10, 18, 7, 36, 18, 10, 31, 12, 2, 40, 47, 38],
  ![0, 0, 11, 1, 30, 52, 23, 33, 21, 17, 34, 4, 35, 24, 9],
  ![0, 0, 0, 7, 45, 29, 18, 37, 23, 44, 6, 21, 51, 39, 5],
  ![0, 0, 0, 0, 25, 27, 16, 49, 29, 6, 9, 42, 7, 1, 16],
  ![0, 0, 0, 0, 0, 21, 25, 21, 31, 21, 26, 37, 28, 9, 33],
  ![0, 0, 0, 0, 0, 0, 15, 30, 32, 21, 1, 5, 22, 29, 0],
  ![0, 0, 0, 0, 0, 0, 0, 7, 49, 22, 23, 35, 35, 16, 20],
  ![0, 0, 0, 0, 0, 0, 0, 0, 11, 27, 3, 25, 24, 41, 30],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 42, 34, 9, 8, 31],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 14, 19, 1, 39],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 9, 28, 9],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 43, 5],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 52],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21]
]

private def matLb : Matrix (Fin 15) (Fin 15) (ZMod 53) := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![21, 14, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![11, 43, 50, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![44, 40, 41, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![17, 36, 28, 8, 20, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![19, 43, 30, 30, 19, 51, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![15, 50, 0, 18, 5, 18, 12, 1, 0, 0, 0, 0, 0, 0, 0],
  ![23, 0, 8, 36, 3, 20, 25, 34, 1, 0, 0, 0, 0, 0, 0],
  ![50, 23, 51, 27, 40, 8, 11, 49, 9, 1, 0, 0, 0, 0, 0],
  ![41, 35, 7, 36, 12, 45, 16, 14, 18, 15, 1, 0, 0, 0, 0],
  ![5, 19, 16, 18, 9, 21, 21, 5, 35, 6, 25, 1, 0, 0, 0],
  ![43, 49, 7, 50, 52, 15, 49, 45, 21, 17, 50, 46, 1, 0, 0],
  ![20, 33, 42, 34, 5, 18, 33, 33, 10, 34, 0, 25, 5, 1, 0],
  ![13, 35, 51, 48, 43, 11, 26, 48, 49, 9, 0, 33, 29, 33, 1]
]

private def matUb : Matrix (Fin 15) (Fin 15) (ZMod 53) := ![
  ![2, 32, 42, 22, 35, 34, 38, 30, 46, 47, 29, 10, 33, 40, 26],
  ![0, 44, 33, 37, 11, 47, 37, 27, 0, 5, 3, 41, 36, 21, 3],
  ![0, 0, 17, 2, 8, 52, 33, 0, 30, 19, 13, 7, 13, 25, 19],
  ![0, 0, 0, 48, 48, 13, 9, 16, 32, 24, 32, 16, 15, 42, 25],
  ![0, 0, 0, 0, 21, 49, 28, 52, 10, 45, 40, 30, 32, 52, 2],
  ![0, 0, 0, 0, 0, 16, 21, 23, 2, 22, 31, 18, 28, 23, 17],
  ![0, 0, 0, 0, 0, 0, 11, 26, 10, 15, 17, 19, 9, 45, 21],
  ![0, 0, 0, 0, 0, 0, 0, 30, 13, 39, 49, 44, 25, 36, 9],
  ![0, 0, 0, 0, 0, 0, 0, 0, 14, 20, 40, 13, 29, 34, 50],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 12, 26, 3, 6, 39],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 23, 46, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 32, 22, 46],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 12, 6],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 50],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13]
]

private lemma two_pow_52 : (2 : ZMod 53) ^ 52 = 1 := by decide

private lemma two_pow_mod_52 (n : ℕ) : (2 : ZMod 53) ^ n = (2 : ZMod 53) ^ (n % 52) := by
  conv_lhs => rw [← Nat.div_add_mod n 52]
  rw [pow_add, pow_mul, two_pow_52, one_pow, one_mul]

private def matMod53 (a : Fin 15 → ℕ) : Matrix (Fin 15) (Fin 15) (ZMod 53) :=
  Matrix.of fun i j => (2 : ZMod 53) ^ ((a i * a j) % 52)

private lemma map_hopfMat_eq (a : Fin 15 → ℕ) :
    (Int.castRingHom (ZMod 53)).mapMatrix (Matrix.of fun i j => (2 : ℤ) ^ (a i * a j)) =
      matMod53 a := by
  ext i j
  simp [RingHom.mapMatrix_apply, matMod53, two_pow_mod_52]

private lemma matLa_lower_check :
    (List.finRange 15).all (fun i =>
      (List.finRange 15).all (fun j =>
        if i.val < j.val then (matLa i j).val == 0 else true)) = true := by
  decide

private lemma matLa_lower : matLa.BlockTriangular OrderDual.toDual := by
  intro i j h
  have hij : i.val < j.val := h
  have h1 := List.all_eq_true.mp matLa_lower_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [if_pos hij] at h2
  exact Fin.ext (beq_iff_eq.mp h2)

private lemma matUa_upper_check :
    (List.finRange 15).all (fun i =>
      (List.finRange 15).all (fun j =>
        if j.val < i.val then (matUa i j).val == 0 else true)) = true := by
  decide

private lemma matUa_upper : matUa.BlockTriangular id := by
  intro i j h
  have hji : j.val < i.val := h
  have h1 := List.all_eq_true.mp matUa_upper_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [if_pos hji] at h2
  exact Fin.ext (beq_iff_eq.mp h2)

private lemma matLb_lower_check :
    (List.finRange 15).all (fun i =>
      (List.finRange 15).all (fun j =>
        if i.val < j.val then (matLb i j).val == 0 else true)) = true := by
  decide

private lemma matLb_lower : matLb.BlockTriangular OrderDual.toDual := by
  intro i j h
  have hij : i.val < j.val := h
  have h1 := List.all_eq_true.mp matLb_lower_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [if_pos hij] at h2
  exact Fin.ext (beq_iff_eq.mp h2)

private lemma matUb_upper_check :
    (List.finRange 15).all (fun i =>
      (List.finRange 15).all (fun j =>
        if j.val < i.val then (matUb i j).val == 0 else true)) = true := by
  decide

private lemma matUb_upper : matUb.BlockTriangular id := by
  intro i j h
  have hji : j.val < i.val := h
  have h1 := List.all_eq_true.mp matUb_upper_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [if_pos hji] at h2
  exact Fin.ext (beq_iff_eq.mp h2)

private lemma matLa_mul_matUa_check :
    (List.finRange 15).all (fun i =>
      (List.finRange 15).all (fun j =>
        ((matLa * matUa) i j).val == (matMod53 vecA i j).val)) = true := by
  decide

private lemma matLa_mul_matUa : matLa * matUa = matMod53 vecA := by
  ext i j
  have h1 := List.all_eq_true.mp matLa_mul_matUa_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact Fin.ext (beq_iff_eq.mp h2)

private lemma matLb_mul_matUb_check :
    (List.finRange 15).all (fun i =>
      (List.finRange 15).all (fun j =>
        ((matLb * matUb) i j).val == (matMod53 vecB i j).val)) = true := by
  decide

private lemma matLb_mul_matUb : matLb * matUb = matMod53 vecB := by
  ext i j
  have h1 := List.all_eq_true.mp matLb_mul_matUb_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact Fin.ext (beq_iff_eq.mp h2)

private lemma prod_diag_La : (∏ i : Fin 15, matLa i i) = 1 := by decide
private lemma prod_diag_Ua : (∏ i : Fin 15, matUa i i) = 48 := by decide
private lemma prod_diag_Lb : (∏ i : Fin 15, matLb i i) = 1 := by decide
private lemma prod_diag_Ub : (∏ i : Fin 15, matUb i i) = 25 := by decide

private lemma hopfDet_vecA_mod53 :
    (Int.castRingHom (ZMod 53)) (hopfDet vecA 2) = 48 := by
  unfold hopfDet
  rw [RingHom.map_det, map_hopfMat_eq, ← matLa_mul_matUa, Matrix.det_mul,
    Matrix.det_of_lowerTriangular matLa matLa_lower,
    Matrix.det_of_upperTriangular matUa_upper,
    prod_diag_La, prod_diag_Ua, one_mul]

private lemma hopfDet_vecB_mod53 :
    (Int.castRingHom (ZMod 53)) (hopfDet vecB 2) = 25 := by
  unfold hopfDet
  rw [RingHom.map_det, map_hopfMat_eq, ← matLb_mul_matUb, Matrix.det_mul,
    Matrix.det_of_lowerTriangular matLb matLb_lower,
    Matrix.det_of_upperTriangular matUb_upper,
    prod_diag_Lb, prod_diag_Ub, one_mul]

private lemma not_ordinaryCasimirHopf : ¬ OrdinaryCasimirHopf := by
  intro h
  have heq := h 15 (by decide) vecA vecB strictAnti_vecA strictAnti_vecB
    powerSum_vecA_eq_vecB gapMultiset_vecA_eq_vecB 2
  have hmod := congrArg (Int.castRingHom (ZMod 53)) heq
  rw [hopfDet_vecA_mod53, hopfDet_vecB_mod53] at hmod
  exact (by decide : (48 : ZMod 53) ≠ 25) hmod

/-! ### Part 2: Refutation of `QuantumCasimirHopfSL2` via growth rate at `v = 2` -/

private lemma abs_qdimSL2_two_le (m : ℕ) (hm : 1 ≤ m) :
    |qdimSL2 2 m| ≤ (2 : ℝ) ^ (m + 1) := by
  unfold qdimSL2
  have hden : (2 : ℝ) - (2 : ℝ) ^ (-1 : ℤ) = 3 / 2 := by norm_num
  rw [hden, zpow_neg, zpow_natCast]
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr hpos
  have hinv_le : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hpos]
    linarith
  have hnum_nonneg : 0 ≤ ((2 : ℝ) ^ m - ((2 : ℝ) ^ m)⁻¹) / (3 / 2) := by
    have : 0 ≤ (2 : ℝ) ^ m - ((2 : ℝ) ^ m)⁻¹ := by linarith
    positivity
  rw [abs_of_nonneg hnum_nonneg]
  have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ (2 : ℝ) m
  linarith

private lemma abs_qcasSL2_two_le (m : ℕ) (hm : 1 ≤ m) :
    |qcasSL2 2 m| ≤ (2 : ℝ) ^ (m + 1) := by
  unfold qcasSL2
  rw [zpow_neg, zpow_natCast]
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr hpos
  have hinv_le : ((2 : ℝ) ^ m)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hpos]
    linarith
  have hnonneg : 0 ≤ (2 : ℝ) ^ m + ((2 : ℝ) ^ m)⁻¹ := by linarith
  rw [abs_of_nonneg hnonneg]
  have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ (2 : ℝ) m
  linarith

private lemma hopfSL2_two_ge (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (m ^ 2) ≤ hopfSL2 2 m := by
  unfold hopfSL2
  have hden : (2 : ℝ) - (2 : ℝ) ^ (-1 : ℤ) = 3 / 2 := by norm_num
  rw [hden, zpow_neg, zpow_natCast]
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have h2m2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m ^ 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (m ^ 2) := pow_le_pow_right₀ (by norm_num) hm2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m ^ 2) := by positivity
  have hinv_le : ((2 : ℝ) ^ (m ^ 2))⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    exact h2m2
  linarith

private lemma abs_mvPoly_eval_le (P : MvPolynomial (Fin 2) ℝ) {x y B : ℝ}
    (hB : 1 ≤ B) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |P.eval ![x, y]| ≤ (∑ d ∈ P.support, |P.coeff d|) * B ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine Finset.sum_le_sum ?_
  intro d hd
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hprod : (∏ i : Fin 2, (![x, y] i) ^ d i) = x ^ d 0 * y ^ d 1 := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod, abs_mul, abs_pow, abs_pow]
  have hdeg : d 0 + d 1 ≤ P.totalDegree := by
    have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [← hsum]
    exact MvPolynomial.le_totalDegree hd
  calc |x| ^ d 0 * |y| ^ d 1
      ≤ B ^ d 0 * B ^ d 1 :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _)
          (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) (by positivity)
    _ = B ^ (d 0 + d 1) := (pow_add B (d 0) (d 1)).symm
    _ ≤ B ^ P.totalDegree := pow_le_pow_right₀ hB hdeg

private lemma not_quantumCasimirHopfSL2 : ¬ QuantumCasimirHopfSL2 := by
  intro h
  rcases h 2 (by norm_num) with ⟨P, hP⟩
  set D : ℕ := P.totalDegree
  set C : ℝ := ∑ d ∈ P.support, |P.coeff d|
  set K : ℕ := Nat.ceil (2 * C) + 1
  set m : ℕ := 2 * D + K + 3
  have hm : 1 ≤ m := by omega
  have hB : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hlow : (1 / 2 : ℝ) * (2 : ℝ) ^ (m ^ 2) ≤ hopfSL2 2 m := hopfSL2_two_ge m hm
  have hup : |P.eval ![qdimSL2 2 m, qcasSL2 2 m]| ≤ C * ((2 : ℝ) ^ (m + 1)) ^ D :=
    abs_mvPoly_eval_le P hB (abs_qdimSL2_two_le m hm) (abs_qcasSL2_two_le m hm)
  have hcomb : (1 / 2 : ℝ) * (2 : ℝ) ^ (m ^ 2) ≤ C * (2 : ℝ) ^ (D * (m + 1)) := by
    have heq := hP m hm
    have hle : hopfSL2 2 m ≤ |P.eval ![qdimSL2 2 m, qcasSL2 2 m]| := by
      rw [← heq]
      exact le_abs_self _
    have hpow : ((2 : ℝ) ^ (m + 1)) ^ D = (2 : ℝ) ^ (D * (m + 1)) := by
      rw [← pow_mul, mul_comm]
    rw [hpow] at hup
    linarith
  have h2C_lt_K : 2 * C < (K : ℝ) := by
    have hceil : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    have hK : (K : ℝ) = (Nat.ceil (2 * C) : ℝ) + 1 := by
      simp [K]
    linarith
  have hK_lt_pow : (K : ℝ) < (2 : ℝ) ^ K := by
    have hnat : K < 2 ^ K := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have h2C_lt_pow : 2 * C < (2 : ℝ) ^ K := lt_trans h2C_lt_K hK_lt_pow
  have hexp : D * (m + 1) + K < m ^ 2 := by
    have : m = 2 * D + K + 3 := rfl
    nlinarith
  have hpow_lt : (2 : ℝ) ^ (D * (m + 1) + K) < (2 : ℝ) ^ (m ^ 2) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hexp
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (D * (m + 1)) := by positivity
  have hmul_lt : 2 * C * (2 : ℝ) ^ (D * (m + 1)) < (2 : ℝ) ^ (D * (m + 1) + K) := by
    rw [pow_add, mul_comm ((2 : ℝ) ^ (D * (m + 1))) ((2 : ℝ) ^ K)]
    exact mul_lt_mul_of_pos_right h2C_lt_pow hpos_pow
  linarith

end OMA.S_mo_240231_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240231.main) := by
  rintro (h1 | h2)
  · exact OMA.S_mo_240231_Disproof.not_ordinaryCasimirHopf h1
  · exact OMA.S_mo_240231_Disproof.not_quantumCasimirHopfSL2 h2
