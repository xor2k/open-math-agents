import OMAStatements.S_mo_461233
import Mathlib

-- ID: mo-461233
-- UTC: 2026-12-25T09:44:37Z
-- SHA: a2631c86286db9a52674d55c157ab7b8241e2937
-- Model: GPT-6

open OMA.S_mo_461233

theorem OMA.solution : type_of% @OMA.S_mo_461233.main := by
  intro d r hd
  have bound : ∀ x y, Approx d r x y → y ≤ x := by
    intro x y h
    by_contra! hxy
    obtain ⟨D, I, _, _, _, hi, _, _, he⟩ := h 2 (by decide)
    have hegt : 1 < Real.exp (2 * d * (y - x)) := by
      apply Real.one_lt_exp_iff.mpr
      exact mul_pos (by positivity) (sub_pos.mpr hxy)
    have lt : I ^ 2 < D ^ d := by
      have hl : (I : ℝ) ^ 2 < (D : ℝ) ^ d := by
        rw [← he]
        exact lt_mul_of_one_lt_left (by positivity) hegt
      exact_mod_cast hl
    have ip : 0 < I ^ 2 := pow_pos hi _
    obtain ⟨E, J, T, u, _, _, hu, ht, hj⟩ := h (D ^ d) (by omega)
    rw [ht] at hu
    have unit : IsUnit (E : ZMod (D ^ d)) := isUnit_of_mul_isUnit_left hu
    have cross : E ^ d * I ^ 2 = D ^ d * J ^ 2 := by
      have hc : (E : ℝ) ^ d * (I : ℝ) ^ 2 = (D : ℝ) ^ d * (J : ℝ) ^ 2 := by
        rw [← he, ← hj, mul_right_comm]
      exact_mod_cast hc
    have zero := congrArg (fun a : ℕ => (a : ZMod (D ^ d))) cross
    change ((↑(E ^ d * I ^ 2) : ZMod (D ^ d))) = ↑(D ^ d * J ^ 2) at zero
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, Nat.cast_pow] at zero
    have dvd := (ZMod.natCast_eq_zero_iff (I ^ 2) (D ^ d)).mp
      ((unit.pow d).mul_right_eq_zero.mp zero)
    exact lt.not_ge (Nat.le_of_dvd ip dvd)
  have eq : ∀ x y, Approx d r x y → Approx d r y x → x = y :=
    fun x y h g => le_antisymm (bound y x g) (bound x y h)
  refine ⟨eq, ?_⟩
  intro A h S B rep
  refine ⟨fun all b _ => all b, ?_⟩
  intro hs a
  obtain ⟨b, hb, hab, hba⟩ := rep a
  rw [eq _ _ hab hba]
  exact hs b hb
