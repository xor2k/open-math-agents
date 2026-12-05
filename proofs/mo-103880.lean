import OMAStatements.S_mo_103880

open OMA.S_mo_103880
open Matrix Finset

private lemma mo103880_cofactor (n : ℕ) (A : Mat n) (hA : A.det ≠ 0) :
    dominant A⁻¹ ↔ ∀ i, (∑ j ∈ univ.erase i, |A.adjugate i j|) ≤ |A.adjugate i i| := by
  classical
  have hc : 0 < |A.det⁻¹| := abs_pos.mpr (inv_ne_zero hA)
  have he (i j : Fin n) : |A⁻¹ i j| = |A.det⁻¹| * |A.adjugate i j| := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul]
  simp only [dominant, margin, sub_nonneg, he, ← Finset.mul_sum]
  apply forall_congr'
  intro i
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hc)) h
  · intro h
    exact mul_le_mul_of_nonneg_left h hc.le

private lemma mo103880_unit {n : ℕ} (F : Mat n) (r : ℝ)
    (hr : r < 1) (hF : ∀ i, rowSize F i ≤ r) : IsUnit (1 - F) := by
  classical
  have kernel (v : Fin n → ℝ) (hv : (1 - F) *ᵥ v = 0) : v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    funext i
    obtain ⟨k, _, hk⟩ :=
      (univ : Finset (Fin n)).exists_max_image (fun j => |v j|) ⟨i, mem_univ i⟩
    have hbound : |v k| ≤ r * |v k| := calc
      |v k| = |(F *ᵥ v) k| := congrArg (fun w : Fin n → ℝ => |w k|) hv
      _ ≤ ∑ j, |F k j * v j| := by
        rw [Matrix.mulVec, dotProduct]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |F k j| * |v k| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hk j hj) (abs_nonneg _)
      _ = rowSize F k * |v k| := by rw [rowSize, Finset.sum_mul]
      _ ≤ r * |v k| := mul_le_mul_of_nonneg_right (hF k) (abs_nonneg _)
    have hz : |v k| = 0 := by
      by_contra hn
      have hp : 0 < |v k| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
      have := mul_lt_mul_of_pos_right hr hp
      linarith
    have hi := hk i (mem_univ i)
    rw [hz] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  apply sub_eq_zero.mp
  apply kernel
  rw [Matrix.mulVec_sub, he, sub_self]

private lemma mo103880_row_mul {n : ℕ} (B F : Mat n) (r : ℝ)
    (hF : ∀ i, rowSize F i ≤ r) (i : Fin n) :
    rowSize (B * F) i ≤ r * rowSize B i := by
  classical
  calc
    rowSize (B * F) i = ∑ j, |∑ k, B i k * F k j| := by simp only [rowSize, Matrix.mul_apply]
    _ ≤ ∑ j, ∑ k, |B i k * F k j| := by
      exact Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k, |B i k| * rowSize F k := by
      rw [Finset.sum_comm]
      simp only [abs_mul, rowSize, Finset.mul_sum]
    _ ≤ ∑ k, r * |B i k| := by
      apply Finset.sum_le_sum
      intro k _
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left (hF k) (abs_nonneg _)
    _ = r * rowSize B i := by rw [rowSize, Finset.mul_sum]

private lemma mo103880_bound (n : ℕ) (F : Mat n) (r : ℝ)
    (h₀ : 0 ≤ r) (h₁ : r < 1) (hF : ∀ i, rowSize F i ≤ r) :
    IsUnit (1 - F) ∧
      (∀ i, (1 - 2 * r) / (1 - r) ≤ margin (1 - F)⁻¹ i) ∧
      (r ≤ 1 / 2 → dominant (1 - F)⁻¹) := by
  classical
  have hu := mo103880_unit F r h₁ hF
  let B : Mat n := (1 - F)⁻¹
  have hB : B - B * F = 1 := by
    rw [← mul_one_sub]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hsum : B = 1 + B * F := eq_add_of_sub_eq hB
  have hdiff : B - 1 = B * F := sub_eq_of_eq_add (by simpa only [add_comm] using hsum)
  have hd : 0 < 1 - r := sub_pos.mpr h₁
  have hm (i : Fin n) : (1 - 2 * r) / (1 - r) ≤ margin B i := by
    have hrow₁ : rowSize (1 : Mat n) i = 1 := by
      rw [rowSize, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have htriangle : rowSize B i ≤ 1 + rowSize (B * F) i := calc
      rowSize B i = rowSize (1 + B * F) i := congrArg (fun M => rowSize M i) hsum
      _ ≤ rowSize (1 : Mat n) i + rowSize (B * F) i := by
        simp only [rowSize, Matrix.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun j _ => abs_add_le _ _)
      _ = 1 + rowSize (B * F) i := by rw [hrow₁]
    have hmul := mo103880_row_mul B F r hF i
    have hrow : rowSize B i ≤ 1 / (1 - r) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [htriangle, hmul, show rowSize B i * (1-r) =
        rowSize B i - r * rowSize B i by ring]
    have hdiffrow : rowSize (B - 1) i ≤ r * (1 / (1 - r)) := by
      rw [hdiff]
      exact hmul.trans (mul_le_mul_of_nonneg_left hrow h₀)
    have hsplit : rowSize (B - 1) i = |B i i - 1| + ∑ j ∈ univ.erase i, |B i j| := by
      unfold rowSize
      rw [← Finset.sum_erase_add univ (fun j => |(B - 1) i j|) (mem_univ i), add_comm]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [(Finset.ne_of_mem_erase hj).symm]
    have hdiag : 1 ≤ |B i i| + |B i i - 1| := by
      simpa only [show B i i - (B i i - 1) = 1 by ring, abs_one, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (B i i) 0 (B i i - 1))
    have hfrac : (1 - 2 * r) / (1 - r) = 1 - r * (1 / (1 - r)) := by
      field_simp [hd.ne']
      <;> ring
    rw [hfrac, margin]
    linarith
  refine ⟨hu, hm, fun hr i => ?_⟩
  exact (div_nonneg (by linarith) hd.le).trans (hm i)

private lemma mo103880_sharp (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    (∀ i, rowSize (sharp r) i = r) ∧
    IsUnit (1 - sharp r) ∧ margin (1 - sharp r)⁻¹ 0 = (1 - 2 * r) / (1 - r) := by
  classical
  have hrow (i : Fin 3) : rowSize (sharp r) i = r := by
    fin_cases i <;> simp [rowSize, sharp, Fin.sum_univ_three, abs_of_nonneg h₀]
  have hu := mo103880_unit (sharp r) r h₁ (fun i => (hrow i).le)
  refine ⟨hrow, hu, ?_⟩
  have hp : 0 < 1 - r * r := by
    have he : 1 - r * r = (1 - r) * (1 + r) := by ring
    rw [he]
    exact mul_pos (by linarith) (by linarith)
  set d : ℝ := 1 - r * r with hd
  have hd0 : d ≠ 0 := hp.ne'
  let B : Mat 3 :=
    !![1, r / d, (r * r) / d;
       0, 1 / d, r / d;
       0, r / d, 1 / d]
  have hmul : B * (1 - sharp r) = 1 := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have h22 : (2 : Fin 3) = ⟨2, by decide⟩ := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, sharp, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.cons_val_two, Fin.reduceEq, Fin.reduceFinMk, h20, h21, if_pos h22] <;>
      (try field_simp [hd0]) <;> (try rw [hd]) <;> ring
  have hB : (1 - sharp r)⁻¹ = B := by
    calc
      (1 - sharp r)⁻¹ = (B * (1 - sharp r)) * (1 - sharp r)⁻¹ := by rw [hmul, one_mul]
      _ = B := by
        rw [mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), mul_one]
  rw [hB, margin]
  have hset : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [hset]
  have ha : 0 ≤ r / d := div_nonneg h₀ hp.le
  have hb : 0 ≤ (r * r) / d := div_nonneg (mul_nonneg h₀ h₀) hp.le
  calc
    _ = 1 - (r / d + (r * r) / d) := by
      simp [B, Matrix.cons_val_two, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = _ := by
      field_simp [hd0, show 1 - r ≠ 0 by linarith]
      rw [hd]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_103880.main := by
  exact ⟨mo103880_cofactor, mo103880_bound, mo103880_sharp⟩
