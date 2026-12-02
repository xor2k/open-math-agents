import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1
import Mathlib

/-!
An Archimedean choice of integer multiplier turns a positive eventual lower bound into
the hypothesis of the valuation-power estimate. At positive indices the p-adic norm is
the reciprocal of that valuation power, so the estimate makes the product arbitrarily small
in every tail.
-/

open Filter

private theorem exists_multiplier {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ (k : ℝ) * δ := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max 1 δ⁻¹)
  have hk₁ : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
  exact ⟨k, by exact_mod_cast hk₁,
    (inv_le_iff_one_le_mul₀ hδ).mp ((le_max_right _ _).trans hk)⟩

-- This liminf argument is from LittlewoodConjecture.padic_littlewood_conjecture.R1.H1.
private theorem liminf_zero (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, u n < ε) : liminf u atTop = 0 := by
  have hb : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, fun n => h0 n⟩
  have hc : IsCoboundedUnder (· ≥ ·) atTop u :=
    IsCoboundedUnder.of_frequently_le (a := 1) ((hf 1 one_pos).mono fun n h => h.le)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact liminf_le_of_frequently_le ((hf ε hε).mono fun n h => h.le) hb
  · exact le_liminf_of_le hc (Eventually.of_forall h0)

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h α p hp hbad
  obtain ⟨δ, hδ, htail⟩ := hbad
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  obtain ⟨m, hm, hmδ⟩ := exists_multiplier hδ
  have hbound : ∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) := by
    exact ⟨m, N₀, hm, fun n hn =>
      hmδ.trans (mul_le_mul_of_nonneg_left (hN₀ n hn) (Nat.cast_nonneg m))⟩
  apply liminf_zero
  · intro n
    have hn : (0 : ℝ) ≤ (padicNorm p (n : ℚ) : ℝ) := by
      exact_mod_cast padicNorm.nonneg (p := p) (n : ℚ)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hn) (distToNearestInt_nonneg _)
  · intro ε hε
    obtain ⟨k, hk, hkε⟩ := exists_multiplier hε
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hval⟩ := h α p hp hbound k (max N 1) hk
    have hn₀ : n ≠ 0 := Nat.ne_of_gt ((le_max_right N 1).trans hn)
    refine ⟨n, (le_max_left N 1).trans hn, ?_⟩
    have hnorm : (padicNorm p (n : ℚ) : ℝ) = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
      rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn₀), padicValRat.of_nat,
        zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
    have hpow : 0 < (p : ℝ) ^ padicValNat p n := pow_pos (by exact_mod_cast hp.pos) _
    rw [hnorm, mul_right_comm, ← div_eq_mul_inv]
    have hsmall : (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α) /
        (p : ℝ) ^ padicValNat p n) < 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hpow, one_mul]
      exact hval
    exact lt_of_mul_lt_mul_left (hsmall.trans_le hkε) (Nat.cast_nonneg k)
