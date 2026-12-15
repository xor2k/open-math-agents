import OMAStatements.S_mo_237703
import Mathlib.Tactic.Ring

open OMA.S_mo_237703

namespace OMA.GenusProof

private lemma sum_head (f : Nat → Int) (n : Nat) :
    natSumInt (n + 1) f = f 0 + natSumInt n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [natSumInt]
  | succ n ih =>
    change natSumInt (n + 1) f + f (n + 1) =
      f 0 + (natSumInt n (fun k => f (k + 1)) + f (n + 1))
    rw [ih, add_assoc]

private lemma sum_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ k, k < n → f k = g k) : natSumInt n f = natSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSumInt, natSumInt, ih (fun k hk => h k (by omega)), h n (by omega)]

private lemma unique_inverse (p a b : Nat → Int) (hp : p 0 = 1)
    (ha : IsFpsInverse p a) (hb : IsFpsInverse p b) (n : Nat) : a n = b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := (ha n).trans (hb n).symm
    unfold fpsMul at h
    rw [sum_head, sum_head, hp, Nat.sub_zero, one_mul, one_mul] at h
    have e : natSumInt n (fun k => p (k + 1) * a (n - (k + 1))) =
        natSumInt n (fun k => p (k + 1) * b (n - (k + 1))) := by
      apply sum_congr
      intro k hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [e] at h
    exact add_right_cancel h

private lemma symmetric (y : Int) (i j : Nat) : fglChiY y i j = fglChiY y j i := by
  by_cases h : i = j
  · rw [h]
  unfold fglChiY
  split_ifs <;> first | rfl | omega

private lemma unit_right (y : Int) (i : Nat) :
    fglChiY y i 0 = if i = 1 then 1 else 0 := by
  cases i <;> simp [fglChiY, intPow]

private lemma associative (y x z w : Int) :
    chiYAssocNumL y x z w = chiYAssocNumR y x z w ∧
    chiYAssocDenL y x z w = chiYAssocDenR y x z w := by
  unfold chiYAssocNumL chiYAssocNumR chiYAssocDenL chiYAssocDenR chiYNum chiYDen
  constructor <;> ring

private lemma mul_zero_coeff (p g : Nat → Int) : fpsMul p g 0 = p 0 * g 0 := by
  simp [fpsMul, natSumInt]

private lemma mul_succ (p g : Nat → Int) (n : Nat) :
    fpsMul p g (n + 1) = p 0 * g (n + 1) + fpsMul (fun k => p (k + 1)) g n := by
  unfold fpsMul
  rw [sum_head]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

private lemma zero_mul_series (g : Nat → Int) (n : Nat) :
    fpsMul (fun _ => 0) g n = 0 := by
  induction n with
  | zero => simp [mul_zero_coeff]
  | succ n ih => rw [mul_succ, ih, zero_mul, zero_add]

private lemma additive : IsFpsInverse (fglPartial2 fglAdd) fpsOne := by
  intro n
  cases n <;> simp [mul_zero_coeff, mul_succ, fglPartial2, fglAdd, zero_mul_series]

private lemma multiplicative (β : Int) :
    IsFpsInverse (fglPartial2 (fglMul β)) (intPow β) := by
  intro n
  match n with
  | 0 => simp [mul_zero_coeff, fglPartial2, fglMul, fpsOne, intPow]
  | 1 => simp [mul_succ, mul_zero_coeff, fglPartial2, fglMul, fpsOne, intPow]
  | m + 2 =>
    simp [mul_succ, fglPartial2, fglMul, fpsOne, zero_mul_series, intPow]

private lemma proj_succ (y : Int) (n : Nat) :
    chiYProj y (n + 1) = 1 - y * chiYProj y n := by
  induction n with
  | zero => simp [chiYProj, natSumInt, intPow, sub_eq_add_neg]
  | succ n ih =>
    have step (k : Nat) : chiYProj y (k + 1) = chiYProj y k + intPow (-y) (k + 1) := rfl
    rw [step (n + 1), intPow]
    conv_lhs => rw [ih]
    rw [step n]
    ring

private lemma hirzebruch (y : Int) :
    IsFpsInverse (fglPartial2 (fglChiY y)) (chiYProj y) := by
  intro n
  have base : chiYProj y 0 = 1 := rfl
  match n with
  | 0 => simp [mul_zero_coeff, fglPartial2, fglChiY, fpsOne, intPow, base]
  | 1 =>
    simp [mul_succ, mul_zero_coeff, fglPartial2, fglChiY, fpsOne, intPow, proj_succ, base]
  | 2 =>
    simp [mul_succ, mul_zero_coeff, fglPartial2, fglChiY, fpsOne, intPow, proj_succ, base]
    ring
  | m + 3 =>
    simp [mul_succ, fglPartial2, fglChiY, fpsOne, zero_mul_series, intPow, proj_succ]
    ring

private lemma pow_zero_base (n : Nat) : intPow 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [intPow]

private lemma todd_law (i j : Nat) : fglChiY 0 i j = fglMul 1 i j := by
  unfold fglChiY fglMul
  simp only [Int.neg_zero, pow_zero_base]
  split_ifs <;> first | rfl | omega

private lemma todd (n : Nat) : chiYProj 0 n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [proj_succ]

private lemma signature (n : Nat) : chiYProj 1 n = if n % 2 = 0 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [proj_succ, ih, one_mul]
    split_ifs <;> omega

private lemma euler (n : Nat) : chiYProj (-1) n = (n + 1 : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [proj_succ, ih, neg_one_mul]
    omega

end OMA.GenusProof

open OMA.GenusProof in
theorem OMA.solution : type_of% @OMA.S_mo_237703.main := by
  exact ⟨unique_inverse, fun y => ⟨symmetric y, unit_right y, associative y⟩,
    additive, multiplicative, hirzebruch, ⟨todd_law, todd⟩, signature, euler⟩
