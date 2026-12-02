import OMAStatements.S_mo_416732

open OMA.S_mo_416732
open scoped BigOperators

private def extend {n : ℕ} (v : Fin (n + 1) → ℂ) (k : ℕ) : ℂ :=
  if h : k < n + 1 then v ⟨k, h⟩ else 0

private def backward {n : ℕ} (v : Fin (n + 1) → ℂ) (k d : ℕ) : ℂ :=
  if d ≤ k then extend v (k - d) else 0

private lemma extend_val {n : ℕ} (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    extend v i.val = v i := by
  simp [extend, i.isLt]

private lemma sum_at {n : ℕ} (v : Fin (n + 1) → ℂ) (k : ℕ) :
    (∑ j : Fin (n + 1), if j.val = k then v j else 0) = extend v k := by
  classical
  by_cases hk : k < n + 1
  · let i : Fin (n + 1) := ⟨k, hk⟩
    have h (j : Fin (n + 1)) : j.val = k ↔ j = i := by
      change j.val = i.val ↔ j = i
      exact Fin.ext_iff.symm
    simp [h, extend, hk, i]
  · have h (j : Fin (n + 1)) : j.val ≠ k := fun he => hk (he ▸ j.isLt)
    simp [h, extend, hk]

private lemma sum_backward {n : ℕ} (v : Fin (n + 1) → ℂ) (k d : ℕ) :
    (∑ j : Fin (n + 1), if j.val + d = k then v j else 0) = backward v k d := by
  by_cases hd : d ≤ k
  · have h (j : Fin (n + 1)) : j.val + d = k ↔ j.val = k - d := by omega
    simp only [h, backward, if_pos hd, sum_at]
  · have h (j : Fin (n + 1)) : j.val + d ≠ k := by omega
    simp [h, backward, hd]

private lemma weighted_sum {n : ℕ} (a : ℝ) (v : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) :
    (∑ j, edgeWeight a i j * v j) =
      (extend v (i.val + 1) + (a : ℂ) * extend v (i.val + 2)) +
        (backward v i.val 1 + (a : ℂ) * backward v i.val 2) := by
  have h (j : Fin (n + 1)) :
      edgeWeight a i j * v j =
        ((if j.val = i.val + 1 then v j else 0) +
          (a : ℂ) * (if j.val = i.val + 2 then v j else 0)) +
        ((if j.val + 1 = i.val then v j else 0) +
          (a : ℂ) * (if j.val + 2 = i.val then v j else 0)) := by
    simp only [edgeWeight, eq_comm (a := i.val + 1), eq_comm (a := i.val + 2)]
    split_ifs <;> first | omega | simp
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_at, sum_backward]

private noncomputable def diagonal {n : ℕ} (a : ℝ) (i : Fin (n + 1)) : ℂ :=
  ∑ j, edgeWeight a i j

private lemma row_formula {n : ℕ} (a : ℝ) (v : Fin (n + 1) → ℂ)
    (i : Fin (n + 1)) :
    (A n a).mulVec v i =
      diagonal a i * v i -
        ((extend v (i.val + 1) + (a : ℂ) * extend v (i.val + 2)) +
          (backward v i.val 1 + (a : ℂ) * backward v i.val 2)) := by
  classical
  have hdiag : (∑ j : Fin (n + 1), if j = i then diagonal a i * v i else 0) =
      diagonal a i * v i := by simp
  rw [← weighted_sum, ← hdiag, ← Finset.sum_sub_distrib]
  change (∑ j, A n a i j * v j) = _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [A, diagonal, edgeWeight]
  · simp [A, h, Ne.symm h, neg_mul]

private lemma norm_extend_le {n : ℕ} {v : Fin (n + 1) → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) (k : ℕ) : ‖extend v k‖ ≤ M := by
  unfold extend
  split
  · exact h _
  · simpa

private lemma norm_backward_le {n : ℕ} {v : Fin (n + 1) → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i, ‖v i‖ ≤ M) (k d : ℕ) : ‖backward v k d‖ ≤ M := by
  unfold backward
  split
  · exact norm_extend_le hM h _
  · simpa

private lemma norm_weighted_le {a M : ℝ} (ha : 0 ≤ a) {x y z w : ℂ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖(x + (a : ℂ) * y) + (z + (a : ℂ) * w)‖ ≤ (2 + 2 * a) * M := by
  have hy' := mul_le_mul_of_nonneg_left hy ha
  have hw' := mul_le_mul_of_nonneg_left hw ha
  calc
    _ ≤ (‖x‖ + a * ‖y‖) + (‖z‖ + a * ‖w‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha] using
          norm_add_le x ((a : ℂ) * y)
      · simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha] using
          norm_add_le z ((a : ℂ) * w)
    _ ≤ _ := by linarith

private lemma norm_diagonal_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (i : Fin (n + 1)) :
    ‖diagonal a i‖ ≤ 2 + 2 * a := by
  have h (j : Fin (n + 1)) : ‖(1 : ℂ)‖ ≤ (1 : ℝ) := by simp
  have hb := norm_weighted_le ha (norm_extend_le zero_le_one h (i.val + 1))
    (norm_extend_le zero_le_one h (i.val + 2)) (norm_backward_le zero_le_one h i.val 1)
    (norm_backward_le zero_le_one h i.val 2)
  rw [← weighted_sum] at hb
  simpa [diagonal] using hb

private lemma norm_eigenvalue_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) {μ : ℂ}
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (he : (A n a).mulVec v = μ • v) :
    ‖μ‖ ≤ 4 + 4 * a := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    Finset.univ_nonempty
  have hmax (j : Fin (n + 1)) : ‖v j‖ ≤ ‖v i‖ := hi j (Finset.mem_univ _)
  have hpos : 0 < ‖v i‖ := by
    by_contra! h
    apply hv
    funext j
    simpa using (hmax j).trans h
  have hrow := congrFun he i
  rw [row_formula] at hrow
  change _ = μ * v i at hrow
  have hsum := norm_weighted_le ha
    (norm_extend_le (norm_nonneg _) hmax (i.val + 1))
    (norm_extend_le (norm_nonneg _) hmax (i.val + 2))
    (norm_backward_le (norm_nonneg _) hmax i.val 1)
    (norm_backward_le (norm_nonneg _) hmax i.val 2)
  have hmul := mul_le_mul_of_nonneg_right (norm_diagonal_le ha i) (norm_nonneg (v i))
  have hb : ‖μ‖ * ‖v i‖ ≤ (4 + 4 * a) * ‖v i‖ := calc
    _ = ‖μ * v i‖ := (norm_mul _ _).symm
    _ ≤ _ := by
      rw [← hrow]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      linarith
  exact le_of_mul_le_mul_right hb hpos

private lemma first_ne_zero {n : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 64)
    {μ : ℂ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (he : (A n a).mulVec v = μ • v) : v 0 ≠ 0 := by
  intro hzero
  have ha1 : a ≤ 1 := by linarith
  have hμ := norm_eigenvalue_le ha.le hv he
  -- With a zero first entry, each new entry dominates the entire preceding segment.
  have hgrow (k : ℕ) (hk : k ≤ n) :
      ∀ l ≤ k, ‖extend v l‖ ≤ ‖extend v (k + 1)‖ / 32 := by
    induction k with
    | zero =>
      intro l hl
      have hl' : l = 0 := by omega
      subst l
      rw [show extend v 0 = v 0 from extend_val v 0, hzero, norm_zero]
      positivity
    | succ k ih =>
      let i : Fin (n + 1) := ⟨k, by omega⟩
      have hprev : ∀ l ≤ k, ‖extend v l‖ ≤ ‖extend v (k + 1)‖ / 32 :=
        ih (by omega)
      have hback (d : ℕ) : ‖backward v k d‖ ≤ ‖extend v (k + 1)‖ / 32 := by
        unfold backward
        split
        · exact hprev _ (Nat.sub_le _ _)
        · rw [norm_zero]
          positivity
      have hi : ‖v i‖ ≤ ‖extend v (k + 1)‖ / 32 := by
        rw [← extend_val v i]
        exact hprev k le_rfl
      have hrow := congrFun he i
      rw [row_formula] at hrow
      change diagonal a i * v i -
        ((extend v (k + 1) + (a : ℂ) * extend v (k + 2)) +
          (backward v k 1 + (a : ℂ) * backward v k 2)) = μ * v i at hrow
      have hx : extend v (k + 1) =
          (diagonal a i - μ) * v i - (backward v k 1 + (a : ℂ) * backward v k 2) -
            (a : ℂ) * extend v (k + 2) := by
        linear_combination -hrow
      have hd : ‖diagonal a i - μ‖ ≤ 12 := by
        apply (norm_sub_le _ _).trans
        have hdi := norm_diagonal_le ha.le i
        linarith
      have hprod : ‖(diagonal a i - μ) * v i‖ ≤ 12 * (‖extend v (k + 1)‖ / 32) := by
        rw [norm_mul]
        exact mul_le_mul hd hi (norm_nonneg _) (by norm_num)
      have hb : ‖backward v k 1 + (a : ℂ) * backward v k 2‖ ≤
          2 * (‖extend v (k + 1)‖ / 32) := by
        apply (norm_add_le _ _).trans
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        have h₂ := mul_le_of_le_one_left (norm_nonneg (backward v k 2)) ha1
        linarith [hback 1, hback 2]
      have hf : ‖(a : ℂ) * extend v (k + 2)‖ ≤ ‖extend v (k + 2)‖ / 64 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      have hstep : ‖extend v (k + 1)‖ ≤ ‖extend v (k + 2)‖ / 32 := by
        have htriangle :
            ‖extend v (k + 1)‖ ≤
              ‖(diagonal a i - μ) * v i‖ + ‖backward v k 1 + (a : ℂ) * backward v k 2‖ +
                ‖(a : ℂ) * extend v (k + 2)‖ := by
          rw [hx]
          exact (norm_sub_le _ _).trans
            (add_le_add_left (norm_sub_le _ _) _)
        linarith [norm_nonneg (extend v (k + 2))]
      intro l hl
      by_cases hl' : l ≤ k
      · calc
          ‖extend v l‖ ≤ ‖extend v (k + 1)‖ / 32 := hprev l hl'
          _ ≤ ‖extend v (k + 1)‖ := by linarith [norm_nonneg (extend v (k + 1))]
          _ ≤ ‖extend v (k + 2)‖ / 32 := hstep
      · have : l = k + 1 := by omega
        simpa [this] using hstep
  apply hv
  funext i
  have h := hgrow n le_rfl i.val (by have := i.isLt; omega)
  rw [extend_val, extend, dif_neg (lt_irrefl _), norm_zero, zero_div] at h
  simpa using h

private lemma edgeWeight_rev {n : ℕ} (a : ℝ) (i j : Fin (n + 1)) :
    edgeWeight a i.rev j.rev = edgeWeight a i j := by
  have hi := Fin.add_rev_cast i
  have hj := Fin.add_rev_cast j
  have h (d : ℕ) :
      i.rev.val + d = j.rev.val ∨ j.rev.val + d = i.rev.val ↔
        i.val + d = j.val ∨ j.val + d = i.val := by omega
  simp only [edgeWeight, h]

private lemma matrix_rev {n : ℕ} (a : ℝ) (i j : Fin (n + 1)) :
    A n a i.rev j.rev = A n a i j := by
  have hd : (∑ k, edgeWeight a i.rev k) = ∑ k, edgeWeight a i k := by
    calc
      _ = ∑ k : Fin (n + 1), edgeWeight a i.rev k.rev :=
        (Equiv.sum_comp Fin.revPerm (edgeWeight a i.rev)).symm
      _ = _ := by simp only [edgeWeight_rev]
  simp only [A, Fin.rev_injective.eq_iff, hd, edgeWeight_rev]

theorem OMA.solution : type_of% @OMA.S_mo_416732.main := by
  refine ⟨1 / 64, by norm_num, ?_⟩
  intro n a ha ha' μ v hv he
  refine ⟨first_ne_zero ha ha' hv he, ?_⟩
  let w : Fin (n + 1) → ℂ := fun i => v i.rev
  have hw : w ≠ 0 := by
    intro h
    apply hv
    funext j
    simpa [w] using congrFun h j.rev
  have hew : (A n a).mulVec w = μ • w := by
    funext i
    calc
      (A n a).mulVec w i = ∑ j : Fin (n + 1), A n a i.rev j.rev * v j.rev := by
        simp only [Matrix.mulVec, dotProduct, matrix_rev, w]
      _ = (A n a).mulVec v i.rev :=
        Equiv.sum_comp Fin.revPerm (fun j => A n a i.rev j * v j)
      _ = (μ • w) i := congrFun he i.rev
  simpa [w] using first_ne_zero ha ha' hw hew
