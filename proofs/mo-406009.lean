import OMAStatements.S_mo_406009
import Mathlib

namespace OMA.P406009

lemma rot_val (j : ℕ) (i : Fin (j + 1)) : (finRotate (j + 1) i : ℕ) = (i + 1) % (j + 1) := by
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp
  · have : (i : ℕ) < j := by
      have := i.isLt
      have hne : (i : ℕ) ≠ j := fun e => h (Fin.ext (by simpa using e))
      omega
    rw [Nat.mod_eq_of_lt (by omega)]

lemma rot_pow_val (j m : ℕ) (i : Fin (j + 1)) :
    (((finRotate (j + 1)) ^ m) i : ℕ) = (i + m) % (j + 1) := by
  induction m generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, rot_val, Nat.mod_add_mod]
    congr 1; ring

lemma flip_val (n m : ℕ) (i : Fin (n + m)) :
    ((((finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n))) i : Fin (n + m)) : ℕ)
      = (i + m) % (n + m) := by
  induction i using Fin.addCases with
  | left k =>
    simp [finAddFlip_apply_castAdd]
    rw [Nat.mod_eq_of_lt (by omega)]
  | right k =>
    simp [finAddFlip_apply_natAdd]
    have : (n + k + m) = (n + m) + k := by ring
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma sign_of_rot (k j m : ℕ) (hk : k = j + 1) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i : Fin k, (σ i : ℕ) = (i + m) % k) :
    Equiv.Perm.sign σ = ((-1 : ℤˣ) ^ j) ^ m := by
  subst hk
  have : σ = (finRotate (j + 1)) ^ m := by
    ext i
    rw [hσ, rot_pow_val]
  rw [this, map_pow, sign_finRotate]
  simp

lemma parity (n m j : ℕ) (hj : n + m = j + 1) : (-1 : ℤˣ) ^ (j * m) = (-1) ^ (n * m) := by
  rw [Int.units_pow_eq_pow_mod_two (-1) (j * m), Int.units_pow_eq_pow_mod_two (-1) (n * m)]
  congr 1
  rw [Nat.mul_mod, Nat.mul_mod n]
  have hj2 : j % 2 = (n % 2 + m % 2 + 1) % 2 := by omega
  rw [hj2]
  rcases Nat.mod_two_eq_zero_or_one n with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one m with h2 | h2 <;> simp [h1, h2]

end OMA.P406009

theorem OMA.solution : type_of% @OMA.S_mo_406009.main := by
  intro n m
  by_cases h0 : n + m = 0
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    have : ((finAddFlip : Fin (0 + 0) ≃ Fin (0 + 0)).trans (finCongr (Nat.add_comm 0 0))) = 1 := by
      ext i
      exact absurd i.isLt (by simp)
    rw [this]
    simp
  · obtain ⟨j, hj⟩ : ∃ j, n + m = j + 1 := ⟨n + m - 1, by omega⟩
    rw [OMA.P406009.sign_of_rot (n + m) j m hj _ (OMA.P406009.flip_val n m), ← pow_mul,
      OMA.P406009.parity n m j hj]
