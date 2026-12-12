import OMAStatements.S_mo_331595
import Mathlib

open OMA.S_mo_331595 Finset

namespace GrassProof

variable {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)

lemma degree (k : ℕ) (U : Finset (Fin (2 * m))) (h : U.card ≠ 2 * k) :
    grassmannPow (quadForm A) k U = 0 := by
  induction k generalizing U with
  | zero =>
    simp [grassmannPow, grassmannOne, show U ≠ ∅ from by intro e; simp [e] at h]
  | succ k ih =>
    rw [grassmannPow, wedge]
    apply sum_eq_zero
    intro S _
    apply sum_eq_zero
    intro T _
    split
    · rename_i p
      by_cases ht : T.card = 2 * k
      · have hs : quadForm A S = 0 := by
          apply sum_eq_zero
          intro i _
          apply sum_eq_zero
          intro j _
          split
          · rename_i q
            exfalso
            apply h
            rw [← p.2, card_union_of_disjoint p.1, q.2, card_pair q.1.ne, ht]
            omega
          · rfl
        rw [hs, mul_zero, zero_mul]
      · rw [ih T ht, mul_zero]
    · rfl

lemma top :
    berezin (grassmannExp (quadForm A)) =
      (1 / (Nat.factorial m : ℝ)) * berezin (grassmannPow (quadForm A) m) := by
  unfold berezin grassmannExp
  apply sum_eq_single_of_mem m (mem_range.mpr (by omega))
  intro k _ h
  rw [degree A k _ (by simp; omega), mul_zero]

lemma first {n : ℕ} (f : Grassmann n) : grassmannPow f 1 = f := by
  funext U
  rw [grassmannPow, grassmannPow, wedge]
  rw [sum_comm, sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [grassmannOne, signST]
  · intro T _ ht
    simp [grassmannOne, ht]

lemma weighted (f : Grassmann (2 * m)) :
    ∑ S, quadForm A S * f S =
      ∑ i, ∑ j, if i < j then A i j * f {i,j} else 0 := by
  simp only [quadForm, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h, ite_mul]

lemma second :
    berezin (grassmannPow (quadForm A) 2) =
      ∑ i, ∑ j, if i < j then
        A i j * (signST {i,j} {i,j}ᶜ * quadForm A {i,j}ᶜ) else 0 := by
  rw [grassmannPow, first, berezin, wedge, ← weighted A
    (fun S => signST S Sᶜ * quadForm A Sᶜ)]
  apply sum_congr rfl
  intro S _
  rw [sum_eq_single_of_mem Sᶜ (mem_univ _)]
  · simp [disjoint_compl_right, mul_left_comm, mul_assoc]
  · intro T _ ht
    split
    · rename_i h
      exact (ht (compl_unique h.1.eq_bot h.2).symm).elim
    · rfl

lemma diag {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (h : B.transpose = -B) (i : Fin n) :
    B i i = 0 := by
  have e : B i i = -B i i := congrArg (fun M => M i i) h
  linarith

lemma flip {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (h : B.transpose = -B) (i j : Fin n) :
    B j i = -B i j := congrArg (fun M => M i j) h

set_option maxHeartbeats 1000000 in
lemma det4 (B : Matrix (Fin 4) (Fin 4) ℝ) (h : B.transpose = -B) :
    (B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2)^2 = B.det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, diag h, flip h 0 1, flip h 0 2, flip h 0 3,
    flip h 1 2, flip h 1 3, flip h 2 3]
  ring

lemma two (B : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) :
    berezin (grassmannExp (quadForm B)) = B 0 1 := by
  rw [top, first]
  change 1 / (Nat.factorial 1 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2,
    if i < j ∧ (univ : Finset (Fin 2)) = {i,j} then B i j else 0) = _
  simp +decide [Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
lemma four (B : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) :
    berezin (grassmannExp (quadForm B)) =
      B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2 := by
  rw [top, second]
  simp +decide [Fin.sum_univ_succ]
  simp +decide [quadForm, Fin.sum_univ_succ]
  have signs (i j : Fin (2 * 2)) (h : i < j) :
      signST {i,j} (({j}ᶜ : Finset (Fin (2 * 2))).erase i) =
        (-1 : ℝ) ^ (i.val + j.val - 1) := by
    unfold signST
    congr 1
    revert i j
    decide
  simp +decide [signs]
  ring

end GrassProof

open GrassProof

theorem OMA.solution : type_of% @OMA.S_mo_331595.main := by
  refine ⟨?_, fun _ A => top A, ?_, ?_, ?_⟩
  · intro m A
    funext U
    apply degree
    have h := card_le_univ U
    rw [Fintype.card_fin] at h
    omega
  · intro n i f
    simp [berezin, oddDeriv]
  · intro A h
    refine ⟨two A, ?_⟩
    rw [two, Matrix.det_fin_two, diag h, flip h 0 1]
    ring
  · intro A h
    exact ⟨four A, by rw [four]; exact det4 A h⟩
