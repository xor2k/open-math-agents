import OMAStatements.S_mo_47690
import Mathlib

open OMA.S_mo_47690
namespace QuiverProof

variable {n : ℕ} (Q : LoopFreeQuiver n) (v w : Fin n → ℤ)

lemma sums (m : ℕ) (f : Fin m → ℤ) : sumFin m f = ∑ i, f i := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma symmC (i j : Fin n) : cartanMatrix Q i j = cartanMatrix Q j i := by
  unfold cartanMatrix
  rw [Q.adj_symm i j]
  split <;> rename_i h <;> simp_all [eq_comm]

lemma pairing (M : Fin n → Fin n → ℤ) :
    dot (matVec M v) w = dot v (matVec (langlandsDual M) w) := by
  simp only [dot, matVec, langlandsDual, sums, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma act (i : Fin n) :
    matVec (cartanMatrix Q) v i = 2 * v i - matVec (adjInt Q) v i := by
  have h (j : Fin n) : cartanMatrix Q i j * v j =
      (if i = j then 2 * v j else 0) - adjInt Q i j * v j := by
    by_cases e : i = j <;> simp [cartanMatrix, adjInt, e, Q.adj_diag]
  simp [matVec, sums, h, Finset.sum_sub_distrib]

lemma update (k : Fin n) (u : Fin n → ℤ) :
    dot u (reflectDimVec Q k v w) =
    dot u v + u k * nakajimaWeight Q v w k := by
  have h (i : Fin n) : u i * reflectDimVec Q k v w i =
      u i * v i + if i = k then u i * nakajimaWeight Q v w k else 0 := by
    by_cases e : i = k
    · subst i
      simp [reflectDimVec, nakajimaWeight, act]
      ring
    · simp [reflectDimVec, e]
  simp [dot, sums, h, Finset.sum_add_distrib]

lemma commD : dot v w = dot w v := by simp [dot, mul_comm]

lemma invariant (k : Fin n) :
    nakajimaDim Q (reflectDimVec Q k v w) w = nakajimaDim Q v w := by
  let r := reflectDimVec Q k v w
  let C := cartanMatrix Q
  have dual : langlandsDual C = C := funext fun i => funext fun j => symmC Q j i
  have h : dot v (matVec C r) = dot (matVec C v) r := by
    rw [pairing, dual]
  have hk : matVec C r k = matVec C v k + 2 * nakajimaWeight Q v w k := by
    change dot (C k) (reflectDimVec Q k v w) = dot (C k) v + _
    rw [update]
    simp [C, cartanMatrix]
  change 2 * dot r w - dot r (matVec C r) = 2 * dot v w - dot v (matVec C v)
  rw [commD r w, commD r (matVec C r)]
  unfold r
  rw [update, update, hk, commD (matVec C r) v, h, update,
    commD w v, commD (matVec C v) v]
  unfold nakajimaWeight C
  ring

lemma leftJ (i : Fin n) : joinVec v w (Fin.castAdd n i) = v i := by
  simp [joinVec, i.isLt]

lemma rightJ (i : Fin n) : joinVec v w (Fin.natAdd n i) = w i := by
  simp [joinVec]

lemma leftS (i : Fin n) : swapIdx (Fin.castAdd n i) = Fin.natAdd n i := by
  ext
  simp [swapIdx, i.isLt, Nat.add_comm]

lemma rightS (i : Fin n) : swapIdx (Fin.natAdd n i) = Fin.castAdd n i := by
  ext
  simp [swapIdx]

lemma ll (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (Fin.castAdd n i) (Fin.castAdd n j) =
      cartanMatrix Q i j := by
  simp [cartanMatrix, doubledCopyQuiver, i.isLt, j.isLt, Fin.ext_iff]

lemma rr (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (Fin.natAdd n i) (Fin.natAdd n j) =
      cartanMatrix Q i j := by
  simp [cartanMatrix, doubledCopyQuiver, Fin.ext_iff]

lemma lr (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (Fin.castAdd n i) (Fin.natAdd n j) =
      if i = j then -1 else 0 := by
  have ne : i.val ≠ j.val + n := by omega
  simp [cartanMatrix, doubledCopyQuiver, i.isLt, Fin.ext_iff, ne]
  split <;> simp_all

lemma rl (i j : Fin n) :
    cartanMatrix (doubledCopyQuiver Q) (Fin.natAdd n i) (Fin.castAdd n j) =
      if i = j then -1 else 0 := by
  rw [symmC, lr]
  simp [eq_comm]

lemma swap (i j : Fin (n + n)) :
    cartanMatrix (doubledCopyQuiver Q) (swapIdx i) (swapIdx j) =
    cartanMatrix (doubledCopyQuiver Q) i j := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leftS, rightS, ll, rr, lr, rl]

lemma block :
    quadForm (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) =
    quadForm (cartanMatrix Q) w - nakajimaDim Q v w := by
  simp only [nakajimaDim, quadForm, dot, matVec, sums, Fin.sum_univ_add,
    leftJ, rightJ, ll, rr, lr, rl, ite_mul, zero_mul, neg_one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_add, Finset.sum_add_distrib,
    mul_neg, Finset.sum_neg_distrib]
  simp only [mul_comm (w _) (v _)]
  ring

lemma positive (x : Fin (1 + 1) → ℤ) (hx : ∃ i, x i ≠ 0) :
    0 < quadForm (cartanMatrix (doubledCopyQuiver quiverA1)) x := by
  change 0 < 0 + x 0 * (0 + 2 * x 0 + (-1) * x 1) +
    x 1 * (0 + (-1) * x 0 + 2 * x 1)
  obtain ⟨i, hi⟩ := hx
  change Fin 2 at i
  fin_cases i
  · have h : x 0 ≠ 0 := hi
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]
  · have h : x 1 ≠ 0 := hi
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 0 - x 1)]

end QuiverProof

open QuiverProof

theorem OMA.solution : type_of% @OMA.S_mo_47690.main := by
  refine ⟨?_, ?_, ?_, by decide, positive, by decide, by decide, by decide, ?_⟩
  · intro n Q v w
    refine ⟨?_, ?_, ?_⟩
    · simp only [repSpaceDim, gaugeGroupDim, nakajimaDim, quadForm, dot, sums,
        act, mul_sub, Finset.sum_sub_distrib, mul_left_comm (v _) 2, ← Finset.mul_sum]
      ring
    · rw [commD _ v]
      simp only [nakajimaDim, quadForm, dot, sums, nakajimaWeight, mul_add,
        mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    · intro k
      refine ⟨?_, invariant Q v w k⟩
      intro i
      unfold weylReflect
      change w i - dot (cartanMatrix Q i) (reflectDimVec Q k v w) = _
      rw [update]
      unfold nakajimaWeight
      unfold matVec dot
      ring
  · intro n Q
    exact ⟨fun i j => symmC Q j i, fun v w => pairing v w _⟩
  · intro n Q
    exact ⟨swap Q, block Q⟩
  · rw [block]
    decide
