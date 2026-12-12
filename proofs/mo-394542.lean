import OMAStatements.S_mo_394542
import Mathlib.Tactic

open OMA.S_mo_394542 Finset

namespace ClusterProof

variable {n : ℕ} {K : Type} [Field K] {B : Fin n → Fin n → ℤ}

lemma diag (h : IsSkewSymm B) (k : Fin n) : B k k = 0 := by
  have := h k k
  omega

lemma flip (a : ℤ) : intPos (-a) = intNeg a ∧ intNeg (-a) = intPos a := by
  unfold intPos intNeg
  split_ifs <;> omega

lemma diff (a : ℤ) : intPos a - intNeg a = a := by
  unfold intPos intNeg
  split_ifs <;> omega

lemma mat (k : Fin n) (h : IsSkewSymm B) :
    IsSkewSymm (mutMat B k) ∧ mutMat (mutMat B k) k = B := by
  constructor
  · intro i j
    unfold mutMat
    rw [h i j, h k j, h i k, (flip _).1, (flip _).1, (flip _).2, (flip _).2]
    simp only [or_comm (a := j = k)]
    split <;> ring
  · funext i j
    simp only [mutMat, true_or, or_true, if_true]
    simp only [(flip _).1, (flip _).2]
    split <;> ring

lemma powers {a : K} (ha : a ≠ 0) (f : Fin n → ℤ) :
    (∏ i, a ^ f i) = a ^ (∑ i, f i) := by
  suffices ∀ s : Finset (Fin n), (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ ha]

lemma gauge (B : Fin n → Fin n → ℤ) (u : Fin n → ℤ) (t : K) (l : Fin n → K)
    (hu : ∀ i, ∑ j, B i j * u j = 0) (ht : t ≠ 0) :
    ensembleMap B (fun j => t ^ u j * l j) = ensembleMap B l := by
  funext i
  simp only [ensembleMap, mul_zpow, ← zpow_mul', prod_mul_distrib, powers ht, hu, zpow_zero, one_mul]

lemma imageOne (B : Fin n → Fin n → ℤ) (v : Fin n → ℤ) (l : Fin n → K)
    (hv : ∀ j, ∑ i, v i * B i j = 0) (hl : ∀ j, l j ≠ 0) :
    (∏ i, ensembleMap B l i ^ v i) = 1 := by
  simp only [ensembleMap, ← prod_zpow, ← zpow_mul']
  rw [prod_comm]
  exact prod_eq_one fun j _ => by rw [powers (hl j), hv, zpow_zero]

lemma nullMut (k : Fin n) (v : Fin n → ℤ) (h : IsSkewSymm B)
    (hv : ∀ j, ∑ i, v i * B i j = 0) (j : Fin n) :
    ∑ i, mutCasimir B k v i * mutMat B k i j = 0 := by
  let S := ∑ i, v i * intPos (B i k)
  by_cases hj : j = k
  · subst j
    calc
      _ = ∑ i, -(v i * B i k) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i = k <;> simp [mutCasimir, mutMat, hi, diag h k]
      _ = 0 := by rw [sum_neg_distrib, hv, neg_zero]
  have e (i : Fin n) :
      mutCasimir B k v i * mutMat B k i j =
      v i * B i j + v i * intPos (B i k) * B k j +
      v i * B i k * intNeg (B k j) - (if i = k then S * B k j else 0) := by
    by_cases hi : i = k
    · simp [mutCasimir, mutMat, hi, diag h k, intPos, S]
      ring
    simp only [mutCasimir, mutMat, hi, hj, false_or, if_false]
    rw [show intNeg (B i k) = intPos (B i k) - B i k by have := diff (B i k); omega,
        show intPos (B k j) = B k j + intNeg (B k j) by have := diff (B k j); omega]
    ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, hv, sum_ite_eq', mem_univ,
    if_true, zero_mul, zero_add, add_zero, S, sub_self]

lemma xform (k i : Fin n) (x : Fin n → K) (hi : i ≠ k) (hx : x k ≠ 0) :
    mutX B k x i = x i * x k ^ intPos (B i k) * (1 + x k) ^ (-B i k) := by
  simp only [mutX, hi, if_false, intPos]
  split
  · rw [show 1 + (x k)⁻¹ = (1 + x k) / x k by field_simp; ring,
        div_zpow, div_eq_mul_inv, zpow_neg, zpow_neg, inv_inv]
    ring
  · simp

lemma casProd (k : Fin n) (v : Fin n → ℤ) (x : Fin n → K) (h : IsSkewSymm B)
    (hv : ∀ j, ∑ i, v i * B i j = 0) (hx : ∀ i, x i ≠ 0) (ha : 1 + x k ≠ 0) :
    (∏ i, mutX B k x i ^ mutCasimir B k v i) = ∏ i, x i ^ v i := by
  let S := ∑ i, v i * intPos (B i k)
  have e (i : Fin n) :
      mutX B k x i ^ mutCasimir B k v i =
      x i ^ v i * x k ^ (v i * intPos (B i k)) * (1 + x k) ^ (-(v i * B i k)) *
      (if i = k then x k ^ (-S) else 1) := by
    by_cases hi : i = k
    · subst i
      simp only [mutX, mutCasimir, if_true, diag h k, show intPos 0 = 0 by rfl,
        mul_zero, neg_zero, zpow_zero, mul_one, inv_zpow, ← zpow_neg]
      rw [neg_add, neg_neg, zpow_add₀ (hx k)]
    rw [xform k i x hi (hx k)]
    simp only [mutCasimir, hi, if_false, mul_one, mul_zpow, ← zpow_mul', mul_neg]
  simp only [e, prod_mul_distrib, powers (hx k), powers ha, sum_neg_distrib, hv,
    neg_zero, zpow_zero, mul_one, prod_ite_eq', mem_univ, if_true]
  rw [mul_assoc, ← zpow_add₀ (hx k), show (∑ i, v i * intPos (B i k)) + -S = 0 from
    add_neg_cancel S, zpow_zero, mul_one]

lemma row (k i : Fin n) (l : Fin n → K) (hl : ∀ j, l j ≠ 0)
    (c : Fin n → ℤ) (hc : c k = 0)
    (hm : ∀ j, j ≠ k → mutMat B k i j = B i j + c j * B i k) :
    ensembleMap (mutMat B k) (mutA B k l) i =
    ensembleMap B l i *
      (((∏ j, l j ^ intPos (B k j)) + (∏ j, l j ^ intNeg (B k j))) /
        (∏ j, l j ^ c j)) ^ (-B i k) := by
  let T := (∏ j, l j ^ intPos (B k j)) + (∏ j, l j ^ intNeg (B k j))
  have e (j : Fin n) :
      mutA B k l j ^ mutMat B k i j =
      l j ^ B i j * (l j ^ c j) ^ B i k * (if j = k then T ^ (-B i k) else 1) := by
    by_cases hj : j = k
    · subst j
      simp only [mutA, mutMat, or_true, if_true, hc, zpow_zero, one_zpow, mul_one]
      rw [div_zpow, div_eq_mul_inv, zpow_neg (l k), inv_inv, mul_comm]
    rw [hm j hj]
    simp only [mutA, hj, if_false, mul_one, zpow_add₀ (hl j), zpow_mul]
  simp only [ensembleMap, e, prod_mul_distrib, prod_zpow, prod_ite_eq', mem_univ, if_true]
  rw [div_zpow, div_eq_mul_inv, zpow_neg (∏ j, l j ^ c j), inv_inv, mul_assoc,
    mul_comm ((∏ j, l j ^ c j) ^ B i k)]

lemma equivMut (k : Fin n) (l : Fin n → K) (h : IsSkewSymm B) (hl : ∀ j, l j ≠ 0) :
    ensembleMap (mutMat B k) (mutA B k l) = mutX B k (ensembleMap B l) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp only [mutX, if_true, ensembleMap, ← prod_inv_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hj : j = k <;> simp [mutA, mutMat, hj, diag h k, zpow_neg]
  let P := ∏ j, l j ^ intPos (B k j)
  let N := ∏ j, l j ^ intNeg (B k j)
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hl j)
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hl j)
  have ex : ensembleMap B l k = P / N := by
    unfold P N ensembleMap
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro j _
    rw [← zpow_sub₀ (hl j), diff]
  simp only [mutX, hi, if_false, ex]
  split
  next hb =>
    rw [row k i l hl (fun j => intPos (B k j)) (by rw [diag h k]; rfl)
      (by
        intro j hj
        simp [mutMat, hi, hj, intPos, intNeg, hb, not_lt.mpr hb.le, mul_comm])]
    rw [inv_div, add_div, div_self hp]
  next hb =>
    rw [row k i l hl (fun j => intNeg (B k j)) (by rw [diag h k]; rfl)
      (by
        intro j hj
        have en : intNeg (B i k) = -B i k := by unfold intNeg; split <;> omega
        simp [mutMat, hi, hj, en, show intPos (B i k) = 0 by simp [intPos, hb], mul_comm])]
    rw [add_div, div_self hn, add_comm (P / N)]

end ClusterProof

open ClusterProof

theorem OMA.solution : type_of% @OMA.S_mo_394542.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n B k h
    exact mat k h
  · intro n K inst B k l h hl
    exact equivMut k l h hl
  · intro n K inst B v l hv hl
    exact imageOne B v l hv hl
  · intro n K inst B k v x h hv hx ha
    exact ⟨nullMut k v h hv, casProd k v x h hv hx ha⟩
  · intro n K inst B u t l hu ht
    exact gauge B u t l hu ht
