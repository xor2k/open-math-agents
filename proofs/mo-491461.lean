import OMAStatements.S_mo_491461
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Module.Basic

open OMA.S_mo_491461

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := by
  intro A _ m n h
  have split (x : A) :
      x = Nat.gcdA m n • (m • x) + Nat.gcdB m n • (n • x) := by
    have e := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one, Nat.cast_one, mul_comm (m : ℤ), mul_comm (n : ℤ)] at e
    calc
      x = (1 : ℤ) • x := (one_smul ℤ x).symm
      _ = _ := by rw [e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  constructor
  · apply le_bot_iff.mp
    intro x hx
    have hm : m • x = 0 := hx.1
    have hn : n • x = 0 := hx.2
    exact AddSubgroup.mem_bot.mpr (by simpa only [hm, hn, smul_zero, add_zero] using split x)
  · apply le_antisymm
    · apply sup_le
      · intro x hx
        change m • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_comm, mul_smul, hx, smul_zero]
      · intro x hx
        change n • x = 0 at hx
        change (m * n) • x = 0
        rw [mul_smul, hx, smul_zero]
    · intro x hx
      change (m * n) • x = 0 at hx
      have hm : m • x ∈ torsionSubgroup A n := by
        change n • (m • x) = 0
        rw [← mul_smul, mul_comm, hx]
      have hn : n • x ∈ torsionSubgroup A m := by
        change m • (n • x) = 0
        rw [← mul_smul, hx]
      rw [split x]
      exact add_mem (AddSubgroup.mem_sup_right (zsmul_mem hm _))
        (AddSubgroup.mem_sup_left (zsmul_mem hn _))
