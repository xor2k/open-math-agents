import OMAStatements.S_mo_487465
import Mathlib

open Polynomial

namespace OMA.S_mo_487465.Aux

lemma alt_sum (d : ℕ) (hd : Odd d) : ∑ i ∈ Finset.range (d+1), ((-1:ℤ)^i * (d.choose i : ℤ)^2) = 0 := by
  have h := Finset.sum_range_reflect (fun i => ((-1:ℤ)^i * (d.choose i : ℤ)^2)) (d+1)
  have h2 : ∑ i ∈ Finset.range (d+1), ((-1:ℤ)^(d+1-1-i) * (d.choose (d+1-1-i) : ℤ)^2) = - ∑ i ∈ Finset.range (d+1), ((-1:ℤ)^i * (d.choose i : ℤ)^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
    have : d + 1 - 1 - i = d - i := by omega
    rw [this, Nat.choose_symm hi']
    have : (-1:ℤ)^(d-i) = - (-1)^i := by
      have e : (-1:ℤ)^d = -1 := hd.neg_one_pow
      have : (-1:ℤ)^d = (-1)^(d-i) * (-1)^i := by rw [← pow_add]; congr 1; omega
      have h3 : ((-1:ℤ)^i)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      have h4 : (-1:ℤ)^(d-i) = (-1)^(d-i) * ((-1)^i * (-1)^i) := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      rw [h4, ← mul_assoc, ← this, e]; ring
    rw [this]; ring
  rw [h2] at h; linarith

end OMA.S_mo_487465.Aux

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y₁ y₂ d hd
  have key := OMA.S_mo_487465.Aux.alt_sum d hd
  have keyR : ∑ i ∈ Finset.range (d+1), ((-1:R)^i * ((d.choose i : ℕ) : R)^2) = 0 := by
    have := congrArg (Int.cast : ℤ → R) key
    simpa using this
  constructor
  · have : X + C y₂ = X - C (-y₂) := by simp
    rw [this, dvd_iff_isRoot, IsRoot, OMA.S_mo_487465.P]
    simp [eval_finsetSum]
    have : ∀ x ∈ Finset.range (d+1), ((d.choose x : ℕ) : R) * (d.choose x) * y₂ ^ (d - x) * (-y₂) ^ x
        = y₂ ^ d * ((-1:R)^x * ((d.choose x : ℕ) : R)^2) := by
      intro x hx
      have hx' : x ≤ d := by simpa [Nat.lt_succ_iff] using hx
      have : y₂ ^ d = y₂^(d-x) * y₂^x := by rw [← pow_add]; congr 1; omega
      rw [this, neg_pow]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, keyR, mul_zero]
  · have : X + C y₁ = X - C (-y₁) := by simp
    rw [this, dvd_iff_isRoot, IsRoot, OMA.S_mo_487465.P]
    simp [eval_finsetSum]
    have : ∀ x ∈ Finset.range (d+1), ((d.choose x : ℕ) : R) * (d.choose x) * y₁ ^ (d - x) * (-y₁) ^ x
        = y₁ ^ d * ((-1:R)^x * ((d.choose x : ℕ) : R)^2) := by
      intro x hx
      have hx' : x ≤ d := by simpa [Nat.lt_succ_iff] using hx
      have : y₁ ^ d = y₁^(d-x) * y₁^x := by rw [← pow_add]; congr 1; omega
      rw [this, neg_pow]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, keyR, mul_zero]
