import OMAStatements.S_mo_504078
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_504078

namespace ChernExpansion

open Polynomial

variable {A : Type} [CommRing A] [Algebra ℚ A]

private lemma sum_range (n : ℕ) (f : ℕ → A) :
    sumFin n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Finset.sum_range_succ]

private lemma to_evalPoly (p : A[X]) {n : ℕ} (h : p.natDegree ≤ n) (q : ℚ) :
    p.eval (algebraMap ℚ A q) = evalPoly p.coeff n q := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), evalPoly, sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def, map_pow, mul_comm]

variable (D : GRRDatum A)

private noncomputable def P (j : ℕ) : A[X] :=
  (fact j : ℚ) • ∑ r ∈ Finset.range (D.relDim + j + 1),
    monomial r (((1 : ℚ) / fact r) • D.alpha j r)

private lemma degP (j : ℕ) : (P D j).natDegree ≤ D.relDim + j := by
  unfold P
  refine (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
  intro r hr
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

private lemma evalP (j : ℕ) (q : ℚ) :
    (P D j).eval (algebraMap ℚ A q) = powerSum D j q := by
  rw [P, eval_smul, eval_finsetSum, powerSum, chernChar, sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [eval_monomial, mul_comm, ← map_pow, ← Algebra.smul_def, smul_smul,
    ← mul_div_assoc, mul_one]

private lemma topP :
    (P D 1).coeff (D.relDim + 1) =
      ((1 : ℚ) / fact (D.relDim + 1)) • D.alpha 1 (D.relDim + 1) := by
  rw [P, coeff_smul, finsetSum_coeff, Finset.sum_eq_single_of_mem (D.relDim + 1)
    (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · rw [coeff_monomial_same, show fact 1 = 1 by rfl, Nat.cast_one, one_smul]
  · intro r _ h
    rw [coeff_monomial, if_neg h]

private noncomputable def Ck : ℕ → A[X]
  | 0 => 1
  | k + 1 =>
    ((1 : ℚ) / (↑(k + 1 : ℕ) : ℚ)) •
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℚ) ^ i) • (Ck (k - i) * P D (i + 1))

private lemma evalCk (k : ℕ) (q : ℚ) :
    (Ck D k).eval (algebraMap ℚ A q) = chernClass D k q := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [Ck, eval_one, chernClass]
    | succ k =>
      rw [Ck, eval_smul, eval_finsetSum, chernClass, sum_range]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_smul, eval_mul, ih (k - i) (by omega), evalP]

private lemma degree_gap (k i d : ℕ) (hi : i ≤ k) :
    (k - i) * (d + 1) + (d + (i + 1)) + i * d = (k + 1) * (d + 1) := by
  calc
    _ = (k - i + i + 1) * (d + 1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hi]

private lemma degCk (k : ℕ) : (Ck D k).natDegree ≤ k * (D.relDim + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [Ck]
    | succ k =>
      rw [Ck]
      refine (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ ?_)
      intro i hi
      have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      refine (natDegree_smul_le _ _).trans
        ((natDegree_mul_le_of_le (ih (k - i) (by omega)) (degP D (i + 1))).trans ?_)
      exact (Nat.le_add_right _ (i * D.relDim)).trans_eq (degree_gap k i D.relDim hik)

private lemma topCk (k : ℕ) (hd : 0 < D.relDim) :
    (Ck D k).coeff (k * (D.relDim + 1)) =
      ((1 : ℚ) / fact k) •
        (((1 : ℚ) / fact (D.relDim + 1)) • D.alpha 1 (D.relDim + 1)) ^ k := by
  induction k with
  | zero => simp [Ck, fact]
  | succ k ih =>
    rw [Ck, coeff_smul, finsetSum_coeff, Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
    · rw [pow_zero, one_smul, Nat.sub_zero, Nat.succ_mul,
        coeff_mul_add_eq_of_natDegree_le (degCk D k) (degP D 1),
        ih, topP, smul_mul_assoc, ← pow_succ, smul_smul, one_div_mul_one_div,
        show fact (k + 1) = (k + 1) * fact k by rfl, Nat.cast_mul]
    · intro i hi hne
      have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hgap := degree_gap k i D.relDim hik
      have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hne) hd
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt ((natDegree_smul_le _ _).trans
        (natDegree_mul_le_of_le (degCk D (k - i)) (degP D (i + 1)))) ?_
      omega

private lemma expansion (k : ℕ) (q : ℚ) :
    chernClass D k q = evalPoly (Ck D k).coeff (k * (D.relDim + 1)) q :=
  (evalCk D k q).symm.trans (to_evalPoly _ (degCk D k) q)

private lemma second (q : ℚ) :
    chernClass D 2 q =
      ((1 : ℚ) / 2) • (chernChar D 1 q * chernChar D 1 q) - chernChar D 2 q := by
  norm_num [chernClass, sumFin, powerSum, fact, smul_add, smul_smul, sub_eq_add_neg]

private lemma fact_pos : ∀ n : ℕ, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

end ChernExpansion

open ChernExpansion

theorem OMA.solution : type_of% @OMA.S_mo_504078.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ D k
    exact ⟨(Ck D k).coeff, expansion D k, topCk D k⟩
  · intro A _ _ D q
    exact second D q
  · intro d k hd _
    let D : GRRDatum ℚ := ⟨d, fun _ _ => 1⟩
    refine ⟨D, rfl, (Ck D k).coeff, expansion D k, ?_⟩
    change (Ck D k).coeff (k * (D.relDim + 1)) ≠ 0
    rw [topCk D k hd]
    have hn (n : ℕ) : (fact n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fact_pos n).ne'
    simp only [D, smul_eq_mul, mul_one]
    exact mul_ne_zero (div_ne_zero one_ne_zero (hn k))
      (pow_ne_zero k (div_ne_zero one_ne_zero (hn (d + 1))))
