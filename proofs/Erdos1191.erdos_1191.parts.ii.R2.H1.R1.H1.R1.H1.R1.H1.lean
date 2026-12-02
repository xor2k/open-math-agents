import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! The Erdős–Turán quadratic-residue construction gives finite Sidon rulers.
Bertrand's postulate provides a prime of the required size for each dyadic block. -/

namespace Erdos1191DyadicRulers

open Finset

/-- Encode each index and its square residue as two digits in base `2 * p`.
The sum of two residue digits is smaller than the base, so an equality of
encoded sums gives equal sums and equal sums of squares in `ZMod p`. -/
private theorem quadraticRuler (start p : ℕ) (hp : p.Prime) (hp₂ : 2 < p) :
    ∃ B : Finset ℕ, B ⊆ Ico start (start + 2 * p ^ 2) ∧
      IsSidon (B : Set ℕ) ∧ B.card = p := by
  let r (i : ℕ) := i ^ 2 % p
  let point (i : ℕ) := start + (2 * p) * i + r i
  have hbase : 0 < 2 * p := by omega
  have hr (i : ℕ) : r i < p := Nat.mod_lt _ hp.pos
  have hsingle (i : ℕ) : r i < 2 * p := by
    have := hr i
    omega
  have hpair (i k : ℕ) : r i + r k < 2 * p := by
    have := hr i
    have := hr k
    omega
  have recover (n digit : ℕ) (h : digit < 2 * p) :
      ((2 * p) * n + digit) / (2 * p) = n := by
    rw [Nat.mul_add_div hbase, Nat.div_eq_of_lt h, Nat.add_zero]
  have hinj : Function.Injective point := by
    intro a b hab
    have hd : (2 * p) * a + r a = (2 * p) * b + r b := by
      dsimp [point] at hab
      omega
    simpa only [recover _ _ (hsingle a), recover _ _ (hsingle b)] using
      congrArg (fun n : ℕ => n / (2 * p)) hd
  refine ⟨(range p).image point, ?_, ?_, by rw [card_image_of_injective _ hinj, card_range]⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hip : i < p := mem_range.mp hi
    apply mem_Ico.mpr
    refine ⟨by dsimp [point]; omega, ?_⟩
    calc
      point i < start + (2 * p) * (i + 1) := by
        dsimp [point]
        rw [Nat.mul_add, Nat.mul_one]
        have := hsingle i
        omega
      _ ≤ start + (2 * p) * p :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = start + 2 * p ^ 2 := by ring
  · intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ heq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx₁)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy₁)
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (mem_coe.mp hx₂)
    obtain ⟨e, he, rfl⟩ := mem_image.mp (mem_coe.mp hy₂)
    have hdigits : (2 * p) * (a + b) + (r a + r b) =
        (2 * p) * (c + e) + (r c + r e) := by
      dsimp [point] at heq
      linear_combination heq
    have hindex : a + b = c + e := by
      simpa only [recover _ _ (hpair a b), recover _ _ (hpair c e)] using
        congrArg (fun n : ℕ => n / (2 * p)) hdigits
    have hres : r a + r b = r c + r e := by
      rw [hindex] at hdigits
      exact Nat.add_left_cancel hdigits
    let _ : Fact p.Prime := ⟨hp⟩
    have hsum : (a : ZMod p) + b = (c : ZMod p) + e := by
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) hindex
    have hsquares : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 =
        (c : ZMod p) ^ 2 + (e : ZMod p) ^ 2 := by
      simpa only [r, Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using
        congrArg (fun n : ℕ => (n : ZMod p)) hres
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hmod := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp (by simpa using h)
      simp [Nat.mod_eq_of_lt hp₂] at hmod
    have hprod : (a : ZMod p) * b = (c : ZMod p) * e := by
      apply mul_left_cancel₀ htwo
      linear_combination ((a : ZMod p) + b + c + e) * hsum - hsquares
    have hroot : ((a : ZMod p) - c) * ((a : ZMod p) - e) = 0 := by
      linear_combination (a : ZMod p) * hsum - hprod
    have sameIndex {i k : ℕ} (hi : i ∈ range p) (hk : k ∈ range p)
        (h : (i : ZMod p) = (k : ZMod p)) : i = k := by
      simpa only [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hk)] using
        (ZMod.natCast_eq_natCast_iff' i k p).mp h
    rcases mul_eq_zero.mp hroot with hac | hae
    · have h₁ := sameIndex ha hc (sub_eq_zero.mp hac)
      have h₂ : b = e := by omega
      exact Or.inl ⟨congrArg point h₁, congrArg point h₂⟩
    · have h₁ := sameIndex ha he (sub_eq_zero.mp hae)
      have h₂ : b = c := by omega
      exact Or.inr ⟨congrArg point h₁, congrArg point h₂⟩

private theorem block (j : ℕ) :
    ∃ B : Finset ℕ, B ⊆ Ico (2 ^ j) (2 ^ (j + 1)) ∧ IsSidon (B : Set ℕ) ∧
      (6 ≤ j → 2 ^ j ≤ B.card ^ 2 * (j + 1) ^ 2) := by
  by_cases hj : 6 ≤ j
  · let m := (j - 4) / 2
    let t := 2 ^ m
    have hm : 1 ≤ m := by dsimp [m]; omega
    have ht : 2 ≤ t := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hm
    obtain ⟨p, hp, htp, hpt⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
    obtain ⟨B, hB, hsid, hcard⟩ := quadraticRuler (2 ^ j) p hp (by omega)
    have hspan : 2 * p ^ 2 ≤ 2 ^ j := calc
      2 * p ^ 2 ≤ 2 * (2 * t) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpt 2)
      _ = 2 ^ (m * 2 + 3) := by dsimp [t]; rw [pow_add, pow_mul]; ring
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
    refine ⟨B, ?_, hsid, fun _ => ?_⟩
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp (hB hx)
      exact mem_Ico.mpr ⟨hx₁, by rw [pow_succ]; omega⟩
    · rw [hcard]
      have hjpow : 32 ≤ (j + 1) ^ 2 :=
        (by decide : 32 ≤ (7 : ℕ) ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
      calc
        2 ^ j ≤ 2 ^ (m * 2 + 5) := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
        _ = t ^ 2 * 32 := by dsimp [t]; rw [pow_add, pow_mul]; norm_num
        _ ≤ p ^ 2 * (j + 1) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left htp.le 2) hjpow
  · exact ⟨∅, empty_subset _, by simp [IsSidon], fun h => (hj h).elim⟩

end Erdos1191DyadicRulers

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  choose B hloc hsid hsize using Erdos1191DyadicRulers.block
  exact ⟨0, 6, B, hloc, hsid, hsize⟩
