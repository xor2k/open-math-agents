import OMAStatements.S_mo_452066
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_452066

open Finset
open scoped BigOperators

namespace Helpers

private lemma fold_range (n : ℕ) (f : ℕ → ℚ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      sum_range_succ]

private lemma qInt_succ (q : ℚ) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n := by
  simp only [qInt, fold_range, sum_range_succ]

private lemma qInt_zero (q : ℚ) : qInt q 0 = 0 := rfl

private lemma qInt_add (q : ℚ) (m n : ℕ) :
    qInt q (m + n) = qInt q m + q ^ m * qInt q n := by
  induction n with
  | zero => simp [qInt_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, qInt_succ, ih, qInt_succ, pow_add]
    ring

private lemma qInt_mul_sub (q : ℚ) (n : ℕ) : (q - 1) * qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp [qInt_zero]
  | succ n ih =>
    rw [qInt_succ, mul_add, ih, pow_succ]
    ring

private lemma qInt_one (n : ℕ) : qInt 1 n = (n : ℚ) := by
  simp [qInt, fold_range]

private lemma qInt_neg_one_even (k : ℕ) : qInt (-1) (2 * k) = 0 := by
  have h := qInt_mul_sub (-1) (2 * k)
  rw [pow_mul] at h
  norm_num at h
  exact h

private lemma qInt_pos {q : ℚ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) : 0 < qInt q n := by
  rw [qInt, fold_range]
  apply sum_pos'
  · intro i hi
    positivity
  · exact ⟨0, mem_range.mpr (by omega), by simp⟩

private lemma polyMul_sum (f g : ℕ → ℚ) (k : ℕ) :
    polyMul f g k = ∑ i ∈ range (k + 1), f i * g (k - i) :=
  fold_range _ _

private lemma polyMul_monom_left (n : ℕ) (c : ℚ) (f : ℕ → ℚ) (k : ℕ) :
    polyMul (polyMonom n c) f k = if n ≤ k then c * f (k - n) else 0 := by
  simp only [polyMul_sum, polyMonom, ite_mul, zero_mul, sum_ite_eq',
    mem_range, Nat.lt_succ_iff]

private lemma qDeriv_monom_one (q : ℚ) (n k : ℕ) :
    qDeriv q (polyMonom (n + 1) 1) k = polyMonom n (qInt q (n + 1)) k := by
  by_cases h : k = n
  · subst k
    simp [qDeriv, polyMonom]
  · simp [qDeriv, polyMonom, h]

private lemma qDeriv_polyMul (q : ℚ) (f g : ℕ → ℚ) (k : ℕ) :
    qDeriv q (polyMul f g) k =
      polyAdd (polyMul (qDeriv q f) g) (polyMul (qDilate q f) (qDeriv q g)) k := by
  simp only [qDeriv, polyAdd, polyMul_sum, qDilate, mul_sum]
  have hsplit :
      (∑ i ∈ range (k + 2), qInt q (k + 1) * (f i * g (k + 1 - i))) =
        ∑ i ∈ range (k + 2),
          ((qInt q i * f i) * g (k + 1 - i) +
          (q ^ i * f i) * (qInt q (k + 1 - i) * g (k + 1 - i))) := by
    apply sum_congr rfl
    intro i hi
    have hle : i ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hq := qInt_add q i (k + 1 - i)
    rw [Nat.add_sub_of_le hle] at hq
    rw [hq]
    ring
  rw [hsplit, sum_add_distrib]
  congr 1
  · rw [sum_range_succ']
    simp [qInt_zero, Nat.add_sub_add_right]
  · rw [sum_range_succ]
    simp only [Nat.sub_self, qInt_zero, zero_mul, mul_zero, add_zero]
    apply sum_congr rfl
    intro i hi
    have hle : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsub : k + 1 - i = k - i + 1 := by omega
    rw [hsub]

private lemma qFact_pos {q : ℚ} (hq : 0 < q) (d : ℕ) : 0 < qFact q d := by
  induction d with
  | zero => simp [qFact]
  | succ d ih =>
    exact mul_pos (qInt_pos hq (Nat.succ_pos d)) ih

private lemma qDerivIter_succ_right (q : ℚ) (m : ℕ) (f : ℕ → ℚ) :
    qDerivIter q (m + 1) f = qDerivIter q m (qDeriv q f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change qDeriv q (qDerivIter q (m + 1) f) =
      qDeriv q (qDerivIter q m (qDeriv q f))
    rw [ih]

private lemma qDerivIter_deg (q : ℚ) (d : ℕ) (f : ℕ → ℚ)
    (hzero : ∀ k, d < k → f k = 0) :
    ∀ k, qDerivIter q d f k = polyMonom 0 (qFact q d * f d) k := by
  induction d generalizing f with
  | zero =>
    intro k
    cases k with
    | zero => simp [qDerivIter, qFact, polyMonom]
    | succ k => simp [qDerivIter, polyMonom, hzero _ (Nat.succ_pos k)]
  | succ d ih =>
    have hgzero (k : ℕ) (hk : d < k) : qDeriv q f k = 0 := by
      simp [qDeriv, hzero (k + 1) (by omega)]
    intro k
    rw [qDerivIter_succ_right, ih _ hgzero k]
    simp only [qFact, qDeriv]
    congr 1 <;> ring

private lemma qDerivIter_two_neg_one (f : ℕ → ℚ) (k : ℕ) :
    qDerivIter (-1) 2 f k = 0 := by
  simp only [qDerivIter, qDeriv]
  by_cases h : (k + 1) % 2 = 0
  · have he : k + 1 = 2 * ((k + 1) / 2) := by omega
    rw [he, qInt_neg_one_even, zero_mul]
  · have he : k + 1 + 1 = 2 * ((k + 1) / 2 + 1) := by omega
    rw [he, qInt_neg_one_even, zero_mul, mul_zero]

end Helpers

end OMA.S_mo_452066

open OMA.S_mo_452066 OMA.S_mo_452066.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_452066.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨qInt_mul_sub, qInt_one, qInt_neg_one_even,
      fun q n hq hn => qInt_pos hq hn, qDeriv_monom_one, qDeriv_polyMul⟩
  · intro q
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k
      rcases j with _ | _ | _ | j <;>
        rcases k with _ | _ | _ | k <;>
        norm_num [qOpAdd, qOpMul, qOpScale, qOpLeftD, polyAdd, polyMul_monom_left,
          qDeriv, qDilate, polyMonom, qInt_succ, qInt_zero] <;> ring
    · intro f k
      cases k with
      | zero =>
        norm_num [qOpApply, polyAdd, polyMul_monom_left, qDeriv, qDilate, polyMonom]
      | succ k =>
        simp [qOpApply, polyAdd, polyMul_monom_left, qDeriv, qDilate, polyMonom]
        linear_combination f (k + 1) * qInt_mul_sub q (k + 1)
    · intro j k
      rcases j with _ | _ | _ | j <;>
        rcases k with _ | _ | _ | _ | k <;>
        norm_num [qOpMul, qOpAdd, qOpScale, qOpLeftD, polyAdd, polyMul_monom_left,
          qDeriv, qDilate, polyMonom, qInt_succ, qInt_zero] <;> ring
    · intro j k
      rcases j with _ | _ | _ | j <;>
        rcases k with _ | _ | _ | k <;>
        norm_num [qOpMul, qOpAdd, qOpScale, qOpLeftD, polyAdd, polyMul_monom_left,
          qDeriv, qDilate, polyMonom, qInt_succ, qInt_zero] <;> ring
  · refine ⟨?_, ?_⟩
    · rintro ⟨x, d, h⟩
      simp [mul_comm d x] at h
    · intro q hq
      have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      refine ⟨1, (1 - q)⁻¹, ?_, ?_⟩ <;> field_simp <;> ring
  · intro q hq
    refine ⟨qFact_pos hq, ?_⟩
    intro d f hf hzero
    exact ⟨qDerivIter_deg q d f hzero, mul_ne_zero (ne_of_gt (qFact_pos hq d)) hf⟩
  · refine ⟨⟨?_, ?_⟩, qDerivIter_two_neg_one, ?_⟩
    · intro j k
      rcases j with _ | _ | _ | j <;>
        rcases k with _ | _ | _ | _ | k <;>
        norm_num [qOpMul, qOpAdd, qOpScale, qOpLeftD, polyAdd, polyMul_monom_left,
          qDeriv, qDilate, polyMonom, qInt_succ, qInt_zero] <;>
        first | omega | (split_ifs <;> first | rfl | omega) | ring
    · intro j k
      rcases j with _ | _ | _ | _ | j <;>
        rcases k with _ | _ | _ | k <;>
        norm_num [qOpMul, qOpAdd, qOpScale, qOpLeftD, polyAdd, polyMul_monom_left,
          qDeriv, qDilate, polyMonom, qInt_succ, qInt_zero] <;> ring
    · intro k f hf
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [polyMul_monom_left]
        split_ifs with h
        · rw [hf (i - 1) (by omega), mul_zero]
        · rfl
      · intro i hi
        simp only [qDeriv]
        by_cases h : i + 1 < 2 * k
        · rw [hf (i + 1) h, mul_zero]
        · have he : i + 1 = 2 * k := by omega
          rw [he, qInt_neg_one_even, zero_mul]
