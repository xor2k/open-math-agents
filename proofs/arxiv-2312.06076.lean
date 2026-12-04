import OMAStatements.S_arxiv_2312_06076

open OMA.S_arxiv_2312_06076

namespace OMA

lemma kaplan_swap {m : ℕ} (f : Fin m → Fin m → ℝ) :
    (∑ p : Fin m × Fin m, f p.2 p.1) = ∑ p : Fin m × Fin m, f p.1 p.2 := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma kaplan_pair {m : ℕ} (f g : Fin m → ℝ) :
    (∑ p : Fin m × Fin m, f p.1 * g p.2) = (∑ i, f i) * (∑ j, g j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

lemma kaplan_wedge {m : ℕ} (x y : Fin m → ℝ) :
    (∑ p : Fin m × Fin m, (y p.1 * x p.2 - y p.2 * x p.1) ^ 2) =
      2 * (∑ i, y i ^ 2) * (∑ i, x i ^ 2) - 2 * (∑ i, y i * x i) ^ 2 := by
  calc
    _ = ∑ p : Fin m × Fin m,
        (y p.1 ^ 2 * x p.2 ^ 2 + y p.2 ^ 2 * x p.1 ^ 2 -
            2 * ((y p.1 * x p.1) * (y p.2 * x p.2))) := by
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [kaplan_swap (fun i j => y i ^ 2 * x j ^ 2)]
      simp only [kaplan_pair (fun i => y i ^ 2) (fun i => x i ^ 2),
        kaplan_pair (fun i => y i * x i) (fun i => y i * x i)]
      ring

lemma kaplan_action {m : ℕ} (A : Mat m) (hA : ∀ i j, A i j = -A j i)
    (x y : Fin m → ℝ) :
    (∑ p : Fin m × Fin m, A p.1 p.2 * (y p.1 * x p.2 - y p.2 * x p.1)) =
      2 * ∑ i, y i * (∑ j, A i j * x j) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [kaplan_swap (fun i j => A j i * (y i * x j))]
  have h : (∑ p : Fin m × Fin m, A p.2 p.1 * (y p.1 * x p.2)) =
      -(∑ p : Fin m × Fin m, A p.1 p.2 * (y p.1 * x p.2)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hA p.2 p.1, neg_mul]
  have h' : (∑ p : Fin m × Fin m, A p.1 p.2 * (y p.1 * x p.2)) =
      ∑ i : Fin m, y i * (∑ j : Fin m, A i j * x j) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h, h']
  ring

lemma kaplan_vector_bound {m : ℕ} (A : Mat m)
    (hA : ∀ i j, A i j = -A j i) (x : Fin m → ℝ) :
    (∑ i, (∑ j, A i j * x j) ^ 2) ≤ (hsSq A / 2) * (∑ i, x i ^ 2) := by
  let y : Fin m → ℝ := fun i => ∑ j, A i j * x j
  change (∑ i, y i ^ 2) ≤ _
  have hs : 0 ≤ hsSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs :
      (∑ p : Fin m × Fin m, A p.1 p.2 * (y p.1 * x p.2 - y p.2 * x p.1)) ^ 2 ≤
        hsSq A * (∑ p : Fin m × Fin m, (y p.1 * x p.2 - y p.2 * x p.1) ^ 2) := by
    unfold hsSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin m × Fin m => A p.1 p.2)
      (fun p : Fin m × Fin m => y p.1 * x p.2 - y p.2 * x p.1)
  rw [kaplan_action A hA, kaplan_wedge] at hcs
  change (2 * ∑ i, y i * y i) ^ 2 ≤ _ at hcs
  simp only [← pow_two] at hcs
  have hb : (2 * ∑ i, y i ^ 2) ^ 2 ≤
      hsSq A * (2 * (∑ i, y i ^ 2) * (∑ i, x i ^ 2)) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ?_) hs)
    positivity
  by_cases hz : (∑ i, y i ^ 2) = 0
  · rw [hz]
    exact mul_nonneg (div_nonneg hs (by norm_num)) hx
  · by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_left hbad (lt_of_le_of_ne hy (Ne.symm hz))
    nlinarith only [hb, hbad']

lemma kaplan_square_bound {m : ℕ} (A : Mat m)
    (hA : ∀ i j, A i j = -A j i) :
    hsSq (A * A) ≤ (hsSq A / 2) * hsSq A := by
  calc
    hsSq (A * A) = ∑ j : Fin m, ∑ i : Fin m, ((A * A) i j) ^ 2 := by
      rw [hsSq, Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ j : Fin m, (hsSq A / 2) * (∑ i : Fin m, (A i j) ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [Matrix.mul_apply] using kaplan_vector_bound A hA (fun i => A i j)
    _ = _ := by
      rw [← Finset.mul_sum, hsSq, Fintype.sum_prod_type, Finset.sum_comm]

lemma kaplan_diagonal {m : ℕ} (A : Mat m) (hA : ∀ i j, A i j = -A j i) :
    (∑ i, (A * A) i i) = -hsSq A := by
  rw [hsSq, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hA j i]
  ring

lemma kaplan_add_one {m : ℕ} (B : Mat m) :
    hsSq (B + 1) = hsSq B + 2 * (∑ i, B i i) + m := by
  have hcross : (∑ p : Fin m × Fin m, B p.1 p.2 * (1 : Mat m) p.1 p.2) =
      ∑ i, B i i := by
    simp [Fintype.sum_prod_type, Matrix.one_apply, mul_ite]
  have hone : (∑ p : Fin m × Fin m, ((1 : Mat m) p.1 p.2) ^ 2) = (m : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.one_apply, apply_ite (fun x : ℝ => x ^ 2)]
  calc
    hsSq (B + 1) = ∑ p : Fin m × Fin m,
        ((B p.1 p.2) ^ 2 + 2 * (B p.1 p.2 * (1 : Mat m) p.1 p.2) +
          ((1 : Mat m) p.1 p.2) ^ 2) := by
      unfold hsSq
      apply Finset.sum_congr rfl
      intro p hp
      rw [Matrix.add_apply]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hcross, hone, ← hsSq]

end OMA

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06076.main := by
  classical
  intro m k hm hk J hJ hskew
  let g : (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun x y => (∑ p : Fin m × Fin m, J x p.1 p.2 * J y p.1 p.2) / 2
  have hg_sq (x : Fin k → ℝ) : g x x = hsSq (J x) / 2 := by
    simp only [g, hsSq, pow_two]
  have hg : vertical g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [g, mul_comm (J x _ _) (J y _ _)]
    · intro x y z
      simp only [g, map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    · intro c x y
      simp only [g, map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rw [← Finset.mul_sum]
      ring
    · intro x hx
      rw [hg_sq]
      apply div_pos _ (by norm_num)
      by_contra! h
      apply hx
      apply hJ
      rw [map_zero]
      ext i j
      have hb : (J x i j) ^ 2 ≤ hsSq (J x) := by
        exact Finset.single_le_sum (fun p _ => sq_nonneg (J x p.1 p.2))
          (Finset.mem_univ (i, j))
      simp only [Matrix.zero_apply]
      nlinarith [sq_nonneg (J x i j)]
  unfold deviation
  apply csInf_le
  · exact ⟨0, fun r hr => hr.1⟩
  refine ⟨?_, g, hg, ?_⟩
  · exact Real.sqrt_nonneg _
  · intro x hx
    have hnorm : hsSq (J x) = 2 := by
      rw [hg_sq] at hx
      linarith
    have hsq := OMA.kaplan_square_bound (J x) (hskew x)
    rw [hnorm] at hsq
    have herr : hsSq (J x * J x + 1) ≤ (m : ℝ) - 2 := by
      rw [OMA.kaplan_add_one, OMA.kaplan_diagonal (J x) (hskew x), hnorm]
      linarith
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right herr (Nat.cast_nonneg m))
