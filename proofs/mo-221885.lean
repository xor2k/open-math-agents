import OMAStatements.S_mo_221885

open OMA.S_mo_221885

namespace Unknot

private lemma sum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → f k = g k) :
    natSumInt n f = natSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSumInt, natSumInt, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h n (Nat.lt_succ_self n)]

private lemma sum_add (n : Nat) (f g : Nat → Int) :
    natSumInt n (fun k => f k + g k) = natSumInt n f + natSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSumInt, ih]
    omega

private lemma count_step (m : Nat) (a d : Int) :
    natSumInt m (fun k => if 2 * (k : Int) - a = d then 1 else 0) =
      if -a ≤ d ∧ d ≤ 2 * (m : Int) - 2 - a ∧ (d + a) % 2 = 0 then 1 else 0 := by
  induction m with
  | zero =>
    rw [natSumInt]
    split <;> omega
  | succ m ih =>
    rw [natSumInt, ih]
    repeat' split
    all_goals omega

private lemma coeff (M : Nat) (hM : M ≥ 2) (d : Int) :
    kauffmanSOCoeff M d =
      (if d = 0 then 1 else 0) +
      (if -((M - 2 : Nat) : Int) ≤ d ∧ d ≤ ((M - 2 : Nat) : Int) ∧
          (d + ((M - 2 : Nat) : Int)) % 2 = 0 then 1 else 0) := by
  unfold kauffmanSOCoeff
  rw [count_step, show 2 * ((M - 1 : Nat) : Int) - 2 - ((M - 2 : Nat) : Int) =
    ((M - 2 : Nat) : Int) by omega]

private lemma count_single (m a : Nat) :
    natSumInt m (fun j => if j = a then 1 else 0) = if a < m then 1 else 0 := by
  induction m with
  | zero => simp [natSumInt]
  | succ m ih =>
    rw [natSumInt, ih]
    repeat' split
    all_goals omega

private lemma count_even (n : Nat) :
    natSumInt (2 * n + 1) (fun j => if (j : Int) % 2 = 0 then 1 else 0) =
      (n : Int) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      natSumInt, natSumInt, ih]
    repeat' split
    all_goals omega

private lemma dimension (M : Nat) (hM : M ≥ 2) :
    kauffmanSOTotalDim M = (M : Int) := by
  unfold kauffmanSOTotalDim
  rw [show 2 * M - 3 = 2 * (M - 2) + 1 by omega]
  refine Eq.trans (b := natSumInt (2 * (M - 2) + 1)
    (fun j => (if j = M - 2 then 1 else 0) + (if (j : Int) % 2 = 0 then 1 else 0))) ?_ ?_
  · apply sum_congr
    intro j hj
    rw [coeff M hM, Int.sub_add_cancel]
    repeat' split
    all_goals omega
  · rw [sum_add, count_single, count_even]
    split <;> omega

end Unknot

open Unknot

theorem OMA.solution : type_of% @OMA.S_mo_221885.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, dimension, ?_, ?_⟩
  · intro i j k
    cases j <;> simp [mulOneMinusQ, homflyUnknotCoeff]
    repeat' split
    all_goals omega
  · intro N j
    simp [homflyEulerSpec, homflyUnknotCoeff]
    repeat' split
    all_goals omega
  · intro i j k
    cases j <;> simp [mulOneMinusQ, kauffmanUnknotCoeff, homflyUnknotCoeff]
    all_goals repeat' split
    all_goals omega
  · intro M hM d
    simp only [mulQMinusQInv, coeff M hM, show d - 1 = 0 ↔ d = 1 by omega,
      show d + 1 = 0 ↔ d = -1 by omega]
    repeat' first | omega | split
  · intro M hM d
    simp only [coeff M hM, show -d = 0 ↔ d = 0 by omega]
    repeat' split
    all_goals omega
  · intro N hN
    have hM : 2 * N ≥ 2 := by omega
    constructor
    · rw [coeff _ hM]
      repeat' split
      all_goals omega
    · intro d hd
      rw [coeff _ hM]
      repeat' split
      all_goals omega
  · intro N hN
    have hM : 2 * N + 1 ≥ 2 := by omega
    constructor
    · rw [coeff _ hM]
      repeat' split
      all_goals omega
    · intro d hd he
      rw [coeff _ hM]
      repeat' split
      all_goals omega
