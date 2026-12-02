import OMAStatements.S_arxiv_1906_02623
import Mathlib

namespace OMA.S_arxiv_1906_02623.Proof

private def lowerStep (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -1 else 0

private def upperStep (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0

private lemma det_lowerStep (n : ℕ) : (lowerStep n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [lowerStep]
  · intro i j hij
    simp only [lowerStep, Matrix.of_apply]
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hne : i ≠ j := Fin.ne_of_lt hij
    have hne1 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp [hne, hne1]

private lemma det_upperStep (n : ℕ) : (upperStep n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [upperStep]
  · intro i j hij
    simp only [upperStep, Matrix.of_apply]
    have hlt : (j : ℕ) < (i : ℕ) := hij
    have hne : i ≠ j := Fin.ne_of_gt hij
    have hne1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [hne, hne1]

private lemma binomMatrix_mul_upperStep_zero (n : ℕ) (i : Fin (n + 1)) :
    (binomMatrix (n + 1) * upperStep (n + 1)) i 0 = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [binomMatrix, upperStep]
  · intro k _ hk
    simp [upperStep, hk]
  · simp

private lemma binomMatrix_mul_upperStep_succ (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (binomMatrix (n + 1) * upperStep (n + 1)) i j.succ =
      (((i : ℕ) + 1 + (j : ℕ)).choose (i : ℕ) : ℤ) := by
  rw [Matrix.mul_apply]
  have hsum :
      ∑ k : Fin (n + 1), binomMatrix (n + 1) i k * upperStep (n + 1) k j.succ =
        binomMatrix (n + 1) i j.succ * 1 + binomMatrix (n + 1) i j.castSucc * (-1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ)]
    have hmem : j.castSucc ∈ Finset.univ.erase j.succ := by
      simp [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest :
        ∑ k ∈ (Finset.univ.erase j.succ).erase j.castSucc,
            binomMatrix (n + 1) i k * upperStep (n + 1) k j.succ = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hk1 : k ≠ j.succ := hk.2
      have hk2 : (k : ℕ) ≠ (j : ℕ) := by
        intro h
        apply hk.1
        ext
        simpa [Fin.val_castSucc] using h
      simp [upperStep, hk1, hk2]
    rw [hrest, add_zero]
    have hne : j.castSucc ≠ j.succ := by
      simp [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    simp [upperStep, hne]
  rw [hsum]
  simp only [binomMatrix, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, mul_one, mul_neg]
  have hchoose := Nat.choose_succ_succ ((i : ℕ) + 1 + (j : ℕ)) (i : ℕ)
  have h1 : ((i : ℕ) + 1 + ((j : ℕ) + 1)) = ((i : ℕ) + 1 + (j : ℕ)) + 1 := by omega
  rw [h1, hchoose]
  push_cast
  ring

private lemma lowerStep_mul_step_zero_zero (n : ℕ) :
    (lowerStep (n + 1) * (binomMatrix (n + 1) * upperStep (n + 1))) 0 0 = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [lowerStep, binomMatrix_mul_upperStep_zero]
  · intro k _ hk
    simp [lowerStep, hk.symm]
  · simp

private lemma lowerStep_mul_step_succ (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    (lowerStep (n + 1) * (binomMatrix (n + 1) * upperStep (n + 1))) i.succ j =
      (binomMatrix (n + 1) * upperStep (n + 1)) i.succ j -
        (binomMatrix (n + 1) * upperStep (n + 1)) i.castSucc j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
  have hmem : i.castSucc ∈ Finset.univ.erase i.succ := by
    simp [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i.succ).erase i.castSucc,
          lowerStep (n + 1) i.succ k * (binomMatrix (n + 1) * upperStep (n + 1)) k j = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    have hk1 : i.succ ≠ k := hk.2.symm
    have hk2 : (i : ℕ) ≠ (k : ℕ) := by
      intro h
      apply hk.1
      ext
      simpa [Fin.val_castSucc] using h.symm
    simp [lowerStep, hk1, hk2]
  rw [hrest, add_zero]
  have hne : i.succ ≠ i.castSucc := by
    simp [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  have heq : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := by
    simp [Fin.val_castSucc, Fin.val_succ]
  simp only [lowerStep, Matrix.of_apply, ↓reduceIte, hne, heq, one_mul, neg_mul]
  ring

private lemma lowerStep_mul_step_succ_zero (n : ℕ) (i : Fin n) :
    (lowerStep (n + 1) * (binomMatrix (n + 1) * upperStep (n + 1))) i.succ 0 = 0 := by
  rw [lowerStep_mul_step_succ, binomMatrix_mul_upperStep_zero, binomMatrix_mul_upperStep_zero,
    sub_self]

private lemma lowerStep_mul_step_succ_succ (n : ℕ) (i j : Fin n) :
    (lowerStep (n + 1) * (binomMatrix (n + 1) * upperStep (n + 1))) i.succ j.succ =
      binomMatrix n i j := by
  rw [lowerStep_mul_step_succ, binomMatrix_mul_upperStep_succ, binomMatrix_mul_upperStep_succ]
  simp only [Fin.val_succ, Fin.val_castSucc, binomMatrix, Matrix.of_apply]
  have hchoose := Nat.choose_succ_succ ((i : ℕ) + 1 + (j : ℕ)) (i : ℕ)
  have h1 : ((i : ℕ) + 1 + 1 + (j : ℕ)) = ((i : ℕ) + 1 + (j : ℕ)) + 1 := by omega
  rw [h1, hchoose]
  push_cast
  ring

private lemma det_binomMatrix_succ (n : ℕ) :
    (binomMatrix (n + 1)).det = (binomMatrix n).det := by
  let C := lowerStep (n + 1) * (binomMatrix (n + 1) * upperStep (n + 1))
  have hCdet : C.det = (binomMatrix (n + 1)).det := by
    simp [C, Matrix.det_mul, det_lowerStep, det_upperStep]
  rw [← hCdet, Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ]
  have hrest :
      ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * C i.succ 0 *
          (C.submatrix i.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [C, lowerStep_mul_step_succ_zero]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rw [show C 0 0 = 1 from lowerStep_mul_step_zero_zero n, one_mul]
  congr 1
  ext i j
  exact lowerStep_mul_step_succ_succ n i j

private lemma det_binomMatrix (n : ℕ) : (binomMatrix n).det = 1 := by
  induction n with
  | zero => simp [binomMatrix]
  | succ n ih => rw [det_binomMatrix_succ, ih]

end OMA.S_arxiv_1906_02623.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  exact OMA.S_arxiv_1906_02623.Proof.det_binomMatrix n
