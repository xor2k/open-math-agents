import OMAStatements.S_mo_402619
import Mathlib

open OMA.S_mo_402619

namespace WeylProof

lemma coord {x y : RatC} (a : x.re = y.re) (b : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

set_option maxHeartbeats 4000000 in
lemma brackets (m : ℕ) (v : Fin (m + 1) → RatC) :
    opBracket (sl2H m) (sl2E m) v = vecSmul (ratCOfInt 2) (sl2E m v) ∧
    opBracket (sl2H m) (sl2F m) v = vecSmul (ratCOfInt (-2)) (sl2F m v) ∧
    opBracket (sl2E m) (sl2F m) v = sl2H m v ∧
    opBracket (su2X1 m) (su2X2 m) v = vecSmul (ratCOfInt 2) (su2X3 m v) ∧
    opBracket (su2X2 m) (su2X3 m) v = vecSmul (ratCOfInt 2) (su2X1 m v) ∧
    opBracket (su2X3 m) (su2X1 m) v = vecSmul (ratCOfInt 2) (su2X2 m v) := by
  have back (k : Fin (m + 1)) (h : k.val - 1 + 1 < m + 1) (hp : 0 < k.val) :
      (⟨k.val - 1 + 1, h⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
  repeat' apply And.intro
  all_goals
    funext k
    by_cases hl : k.val < m <;> by_cases hp : 0 < k.val
    all_goals
      have top : ¬ k.val < m → (m : ℚ) = k.val := by intro h; exact_mod_cast (show m = k.val by omega)
      have bot : ¬ 0 < k.val → (k.val : ℚ) = 0 := by intro h; exact_mod_cast (show k.val = 0 by omega)
      simp (disch := omega) only [opBracket, su2X1, su2X2, su2X3, vecSmul, vecAdd,
        vecSub, sl2E, sl2F, sl2H, sl2Weight, dif_pos, dif_neg, back, Nat.add_sub_cancel]
      apply coord <;>
        simp (disch := omega) [ratCSub, ratCAdd, ratCMul, ratCI, ratCOfInt,
          Nat.cast_sub, top, bot] <;> ring

lemma splitReal (m : ℕ) (v : Fin (m + 1) → RatC) :
    splitConj m (sl2H m v) = sl2H m (splitConj m v) ∧
    splitConj m (sl2E m v) = sl2E m (splitConj m v) ∧
    splitConj m (sl2F m v) = sl2F m (splitConj m v) ∧
    splitConj m (splitConj m v) = v := by
  repeat' apply And.intro
  all_goals
    funext k
    simp only [splitConj, sl2E, sl2F, sl2H]
    try split
    all_goals apply coord <;> simp [ratCConj, ratCMul, ratCOfInt]

set_option maxHeartbeats 3000000 in
lemma compact (m : ℕ) (v : Fin (m + 1) → RatC) :
    su2Struct m (su2X1 m v) = su2X1 m (su2Struct m v) ∧
    su2Struct m (su2X2 m v) = su2X2 m (su2Struct m v) ∧
    su2Struct m (su2X3 m v) = su2X3 m (su2Struct m v) := by
  repeat' apply And.intro
  all_goals
    funext k
    have top : ¬ k.val < m → (m : ℚ) = k.val := by
      intro h
      exact_mod_cast (show m = k.val by omega)
    have e : m - (m - k.val) = k.val := by omega
    have a : m - (k.val + 1) = m - k.val - 1 := by omega
    have b : 0 < k.val → m - (k.val - 1) = m - k.val + 1 := by omega
    by_cases hl : k.val < m <;> by_cases hp : 0 < k.val
    all_goals
      simp (disch := omega) only [su2Struct, su2X1, su2X2, su2X3, vecSmul, vecAdd,
        vecSub, sl2E, sl2F, sl2H, sl2Weight, dif_pos, dif_neg, e, a, b]
      apply coord <;>
        simp (disch := omega) [ratCSub, ratCAdd, ratCMul, ratCI, ratCOfInt,
          ratCConj, Nat.cast_sub, top] <;>
        split_ifs <;> first | omega | ring

lemma square (m : ℕ) (v : Fin (m + 1) → RatC) :
    su2Struct m (su2Struct m v) =
      if m % 2 = 0 then v else vecSmul (ratCOfInt (-1)) v := by
  funext k
  have e (h : m - (m - k.val) < m + 1) :
      (⟨m - (m - k.val), h⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
  simp only [su2Struct, e]
  split_ifs <;> first | omega | (apply coord <;> simp [vecSmul, ratCMul, ratCOfInt, ratCConj])

lemma countSum {n : ℕ} (p : Fin n → Bool) :
    (finCount p : ℤ) = ∑ i, if p i then (1 : ℤ) else 0 := by
  induction n with
  | zero => simp [finCount]
  | succ n ih =>
    rw [finCount, Fin.sum_univ_castSucc, Nat.cast_add, ih]
    simp [Fin.last]

lemma sumEq {n : ℕ} (f : Fin n → ℤ) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, Fin.sum_univ_castSucc, ih]; rfl

lemma mult (m : ℕ) (k : ℤ) :
    weightMult m k = if -(m : ℤ) ≤ k ∧ k ≤ m ∧ ((m : ℤ) - k) % 2 = 0 then 1 else 0 := by
  unfold weightMult
  rw [countSum]
  simp only [decide_eq_true_eq]
  unfold sl2Weight
  split
  · let j : Fin (m + 1) := ⟨(((m : ℤ) - k) / 2).toNat, by omega⟩
    have e (i : Fin (m + 1)) : ((m : ℤ) - 2 * i.val = k) ↔ i = j := by
      rw [Fin.ext_iff]
      dsimp [j]
      omega
    simp [e]
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by omega)]

lemma dim (m B : ℕ) (h : m ≤ B) :
    evalOne B (weightMult m) = (m : ℤ) + 1 := by
  simp only [evalOne, sumEq, weightMult, countSum, decide_eq_true_eq]
  unfold sl2Weight
  rw [Finset.sum_comm]
  have aux (i : Fin (m + 1)) :
      (∑ j : Fin (2 * B + 1), if (m : ℤ) - 2 * i.val = (j.val : ℤ) - B then (1 : ℤ) else 0) = 1 := by
    let l : Fin (2 * B + 1) := ⟨m + B - 2 * i.val, by omega⟩
    have e (j : Fin (2 * B + 1)) :
        ((m : ℤ) - 2 * i.val = (j.val : ℤ) - B) ↔ j = l := by
      rw [Fin.ext_iff]
      dsimp [l]
      omega
    simp [e]
  simp only [aux]
  simp

lemma conv (g : ℤ → ℤ) (k : ℤ) :
    laurentMul 1 weylDenom g k = g (k - 1) - g (k + 1) := by
  norm_num [laurentMul, finSumInt, Fin.castSucc, weylDenom]
  ring

lemma formula (m : ℕ) (k : ℤ) :
    laurentMul 1 weylDenom (weightMult m) k = weylNum m k := by
  rw [conv, mult, mult]
  unfold weylNum
  split_ifs <;> omega

lemma pairDim (a b : ℕ) :
    evalOne2D (Nat.max a b) (complexPairChar a b) =
      2 * (((a : ℤ) + 1) * ((b : ℤ) + 1)) := by
  have ha := dim a (Nat.max a b) (Nat.le_max_left _ _)
  have hb := dim b (Nat.max a b) (Nat.le_max_right _ _)
  simp only [evalOne, sumEq] at ha hb
  simp only [evalOne2D, sumEq, complexPairChar, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ha, hb]
  ring

lemma pairConv (a b : ℕ) (k l : ℤ) :
    laurentMul2D 1 weylDenom weylDenom (complexPairChar a b) k l =
      weylNum a k * weylNum b l + weylNum b k * weylNum a l := by
  simp only [← formula, conv]
  norm_num [laurentMul2D, finSumInt, Fin.castSucc, weylDenom, complexPairChar]
  ring

end WeylProof

open WeylProof

theorem OMA.solution : type_of% @OMA.S_mo_402619.main := by
  refine ⟨brackets, ⟨splitReal, WeylProof.compact, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro r v
    rw [square, if_pos (by omega)]
  · intro r v
    have hs := square (2 * r + 1) v
    rw [if_neg (by omega)] at hs
    refine ⟨hs, ?_⟩
    intro h k
    rw [h, h] at hs
    have hr := congrArg RatC.re (congrFun hs k)
    have hi := congrArg RatC.im (congrFun hs k)
    simp [vecSmul, ratCMul, ratCOfInt] at hr hi
    apply coord <;> simp [ratCOfInt] <;> linarith
  · intro m
    refine ⟨?_, dim m m le_rfl, formula m⟩
    intro k
    rw [mult, mult]
    split_ifs <;> omega
  · intro m
    refine ⟨dim m m le_rfl, formula m, ?_, ?_⟩
    · have h := dim m m le_rfl
      simp only [evalOne, sumEq] at h
      simp only [evalOne, selfConjRealChar, sumEq, ← Finset.mul_sum, h]
    · intro k
      rw [conv, ← formula, conv]
      simp only [selfConjRealChar]
      ring
  · intro a b
    refine ⟨?_, ?_, pairDim a b, pairConv a b⟩
    · intro k l
      unfold complexPairChar
      ring
    · intro h
      refine ⟨a, b, ?_⟩
      simp only [mult]
      split_ifs <;> norm_num <;> omega
