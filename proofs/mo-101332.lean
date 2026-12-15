import OMAStatements.S_mo_101332
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Cast.Basic

open OMA.S_mo_101332

namespace OMA.WronskianProof

variable {k : Type} [Field k]

private lemma sumZero (m : Nat) (g : Nat → k) (h : ∀ i, i < m → g i = 0) :
    sumFin m g = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumFin, ih (fun i hi => h i (by omega)), h m (by omega), add_zero]

private lemma sumSingle (m j : Nat) (g : Nat → k) (hj : j < m)
    (h : ∀ i, i < m → i ≠ j → g i = 0) : sumFin m g = g j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sumFin]
    by_cases he : j = m
    · subst j
      rw [sumZero m g (fun i hi => h i (by omega) (by omega)), zero_add]
    · rw [ih (by omega) (fun i hi => h i (by omega)), h m (by omega) (by omega), add_zero]

private lemma leading (P Q : Nat → k) (d q : Nat) (hqd : q < d)
    (hP : HasDeg P d) (hQ : HasDeg Q q) :
    wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q) := by
  have left : polyMul (polyDeriv P) Q (d + q - 1) = (d : k) * (P d * Q q) := by
    unfold polyMul
    rw [sumSingle _ (d - 1) _ (by omega)]
    · unfold polyDeriv
      rw [show d - 1 + 1 = d by omega, show d + q - 1 - (d - 1) = q by omega, mul_assoc]
    · intro i hi hne
      by_cases h : i < d - 1
      · rw [hQ.2 _ (by omega), mul_zero]
      · unfold polyDeriv
        rw [hP.2 _ (by omega), mul_zero, zero_mul]
  have right : polyMul P (polyDeriv Q) (d + q - 1) = (q : k) * (P d * Q q) := by
    unfold polyMul
    by_cases hq : q = 0
    · subst q
      rw [Nat.cast_zero, zero_mul]
      apply sumZero
      intro i hi
      unfold polyDeriv
      rw [hQ.2 _ (by omega), mul_zero, mul_zero]
    · rw [sumSingle _ d _ (by omega)]
      · unfold polyDeriv
        rw [show d + q - 1 - d + 1 = q by omega, mul_left_comm]
      · intro i hi hne
        by_cases h : i < d
        · unfold polyDeriv
          rw [hQ.2 _ (by omega), mul_zero, mul_zero]
        · rw [hP.2 _ (by omega), zero_mul]
  unfold wronskian polySub
  rw [left, right, Nat.cast_sub hqd.le, sub_mul]

private lemma mulOne (P : Nat → k) (n : Nat) : polyMul P (polyOne k) n = P n := by
  unfold polyMul
  rw [sumSingle (n + 1) n _ (by omega)]
  · simp [polyOne]
  · intro i hi hne
    simp [polyOne, show n - i ≠ 0 by omega]

private lemma wrOne (P : Nat → k) (n : Nat) :
    wronskian P (polyOne k) n = ((n + 1 : Nat) : k) * P (n + 1) := by
  have hz : polyMul P (polyDeriv (polyOne k)) n = 0 := by
    apply sumZero
    intro i hi
    simp [polyDeriv, polyOne]
  unfold wronskian polySub
  rw [mulOne, hz, sub_zero]
  rfl

private lemma wrX (P : Nat → k) (n : Nat) :
    wronskian P (polyX k) n = ((n : k) - 1) * P n := by
  have dx : polyDeriv (polyX k) = polyOne k := by
    funext i
    cases i <;> simp [polyDeriv, polyX, polyOne]
  have hx : polyMul (polyDeriv P) (polyX k) n = (n : k) * P n := by
    unfold polyMul
    cases n with
    | zero => simp [sumFin, polyX]
    | succ m =>
      rw [sumSingle (m + 2) m _ (by omega)]
      · simp [polyX, polyDeriv, show m + 1 - m = 1 by omega]
      · intro i hi hne
        simp [polyX, show m + 1 - i ≠ 1 by omega]
  unfold wronskian polySub
  rw [hx, dx, mulOne, sub_mul, one_mul]

end OMA.WronskianProof

open OMA.WronskianProof

theorem OMA.solution : type_of% @OMA.S_mo_101332.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k inst
    exact leading
  · intro k inst p hp P Q d q hd hqd hP hQ hW
    have hz := hW.2 (d + q - 1) (by omega)
    rw [leading P Q d q hqd hP hQ] at hz
    exact (hp.2 _).mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero hP.1 hQ.1))
  · intro k inst p hp
    constructor
    · intro d hd hdiv
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [polyZeroModP]
      · intro i hi
        simp [polyZeroModP, hi.ne', show i ≠ 1 by omega]
      · simp [polyOne]
      · intro i hi
        simp [polyOne, hi.ne']
      · rw [wrOne]
        simp [polyZeroModP, hd.ne]
      · intro i hi
        rw [wrOne]
        by_cases he : i + 1 = d
        · rw [he, (hp.2 d).mpr hdiv, zero_mul]
        · simp only [polyZeroModP, if_neg he, if_neg (show i + 1 ≠ 1 by omega), mul_zero]
    · intro d hd hdiv
      have h0 : polyOneModP k d 0 = 1 := by
        simp [polyOneModP, show 0 ≠ d by omega]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h0, ⟨?_, ?_⟩⟩
      · simp [polyOneModP]
      · intro i hi
        simp [polyOneModP, hi.ne', show i ≠ 0 by omega]
      · simp [polyX]
      · intro i hi
        simp [polyX, hi.ne']
      · rw [wrX, h0]
        simp
      · intro i hi
        rw [wrX]
        by_cases he : i = d
        · have hz := (hp.2 (d - 1)).mpr hdiv
          rw [Nat.cast_sub hd.le, Nat.cast_one] at hz
          rw [he, hz, zero_mul]
        · simp [polyOneModP, he, hi.ne']
  · intro g d e w hg hd he hrh
    omega
