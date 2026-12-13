import OMAStatements.S_mo_242645
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Algebra.Group.Fin.Basic

namespace OMA.Shift

open scoped Fin.NatCast

variable {K : Type} [Field K] {n : ℕ} [NeZero n] (p : K)

def shift (n : ℕ) [NeZero n] (p : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = i + 1 then (if i.val + 1 = n then p else 1) else 0

def back (n : ℕ) [NeZero n] (p : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = j + 1 then (if j.val + 1 = n then p⁻¹ else 1) else 0

lemma mul_left (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (shift n p * A) i j = (if i.val + 1 = n then p else 1) * A (i + 1) j := by
  simp [Matrix.mul_apply, shift, ite_mul]

lemma mul_right (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (A * back n p) i j = A i (j + 1) * (if j.val + 1 = n then p⁻¹ else 1) := by
  simp [Matrix.mul_apply, back, mul_ite]

lemma shift_back (hp : p ≠ 0) : shift n p * back n p = 1 := by
  ext i j
  rw [mul_left, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [back, Matrix.of_apply]
    split <;> simp [hp]
  · simp [back, h]

lemma advance (i : Fin n) :
    (i + 1).val = if i.val + 1 = n then 0 else i.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split
  · rename_i h
    rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma pow_entry (k : ℕ) (hk : k ≤ n) (i j : Fin n) :
    (shift n p ^ k) i j =
      if j = i + (k : Fin n) then (if n ≤ i.val + k then p else 1) else 0 := by
  induction k generalizing i with
  | zero =>
    simp [Matrix.one_apply, Nat.not_le.mpr i.isLt, eq_comm]
  | succ k ih =>
    rw [pow_succ', mul_left, ih (by omega), Nat.cast_succ, add_assoc i,
      add_comm (1 : Fin n) (k : Fin n), advance]
    by_cases h : i.val + 1 = n
    · have h₁ : ¬ n ≤ k := by omega
      have h₂ : n ≤ i.val + (k + 1) := by omega
      simp only [if_pos h, zero_add, if_neg h₁, if_pos h₂]
      split <;> simp
    · have he : i.val + 1 + k = i.val + (k + 1) := by omega
      simp only [if_neg h, he, one_mul]

lemma shift_pow : shift n p ^ n = p • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  rw [pow_entry p n le_rfl, Fin.natCast_self, add_zero, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, if_pos (Nat.le_add_left n i.val)]
  by_cases h : i = j <;> simp [h, eq_comm]

def good (O : Subring K) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, A i j ∈ O) ∧ (∀ i j, j < i → ∃ r ∈ O, A i j = p * r)

lemma conjugate (O : Subring K) (hpO : p ∈ O) (hp : p ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) (hA : good p O A) :
    good p O (shift n p * A * back n p) := by
  have cancel (x : K) : p * x * p⁻¹ = x := by
    rw [mul_comm p x, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  constructor
  · intro i j
    rw [mul_right, mul_left]
    by_cases hi : i.val + 1 = n <;> by_cases hj : j.val + 1 = n
    · rw [if_pos hi, if_pos hj, cancel]
      exact hA.1 _ _
    · rw [if_pos hi, if_neg hj, mul_one]
      exact O.mul_mem hpO (hA.1 _ _)
    · have hlt : j + 1 < i + 1 := by
        rw [Fin.lt_def, advance, advance, if_pos hj, if_neg hi]
        omega
      obtain ⟨r, hr, he⟩ := hA.2 _ _ hlt
      rw [if_neg hi, if_pos hj, one_mul, he, cancel]
      exact hr
    · rw [if_neg hi, if_neg hj, mul_one, one_mul]
      exact hA.1 _ _
  · intro i j hij
    have hj : j.val + 1 ≠ n := by omega
    rw [mul_right, mul_left, if_neg hj, mul_one]
    by_cases hi : i.val + 1 = n
    · rw [if_pos hi]
      exact ⟨_, hA.1 _ _, rfl⟩
    · rw [if_neg hi, one_mul]
      apply hA.2
      rw [Fin.lt_def, advance, advance, if_neg hj, if_neg hi]
      omega

lemma no_scalar (O : Subring K) (hpinv : p⁻¹ ∉ O) (hn : 2 ≤ n)
    (hback : back n p * shift n p = 1) (c : K)
    (A : Matrix.GeneralLinearGroup (Fin n) K)
    (hA : good p O A.1) (hB : good p O A⁻¹.1) (he : c • shift n p = A.1) :
    False := by
  have hc : c ∈ O := by
    have h := hA.1 0 1
    have hn' : 1 ≠ n := by omega
    rw [← he, Matrix.smul_apply, smul_eq_mul] at h
    simpa [shift, hn'] using h
  have hinv : back n p = c • A⁻¹.1 := by
    calc
      back n p = back n p * (A.1 * A⁻¹.1) := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = (back n p * (c • shift n p)) * A⁻¹.1 := by rw [he, mul_assoc]
      _ = c • A⁻¹.1 := by rw [Matrix.mul_smul, Matrix.smul_mul, hback, one_mul]
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : l.val + 1 = n := by dsimp [l]; omega
  have h := O.mul_mem hc (hB.1 (l + 1) l)
  have he' : back n p (l + 1) l = p⁻¹ := by simp [back, hl]
  rw [hinv, Matrix.smul_apply, smul_eq_mul] at he'
  exact hpinv (he' ▸ h)

end OMA.Shift

open OMA.Shift

theorem OMA.solution : type_of% @OMA.S_mo_242645.main := by
  intro K _ O p hpO hp hpinv n hn
  have : NeZero n := ⟨by omega⟩
  have h₁ : shift n p * back n p = 1 := shift_back p hp
  have h₂ : back n p * shift n p = 1 := mul_eq_one_comm.mp h₁
  let P : Matrix.GeneralLinearGroup (Fin n) K := ⟨shift n p, back n p, h₁, h₂⟩
  refine ⟨P, shift_pow p, ?_, ?_⟩
  · intro A hA
    constructor
    · exact conjugate p O hpO hp A.1 hA.1
    · have e : (P * A * P⁻¹)⁻¹ = P * A⁻¹ * P⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc]
      rw [e]
      exact conjugate p O hpO hp A⁻¹.1 hA.2
  · intro c A hA he
    exact no_scalar p O hpinv hn h₂ c A hA.1 hA.2 he
