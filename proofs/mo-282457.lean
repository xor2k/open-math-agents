import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha h6 hd
  have : Fact p.Prime := ⟨hp⟩
  have h2a : ((2 * a : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h6 (h.trans ⟨3, by ring⟩)
  have ha' : ((a : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h6 (h.trans ⟨6, by ring⟩)
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact h6 (h.trans ⟨3 * a, by ring⟩)
  have hdz : ((a : ZMod p)) ^ 2 * (r : ZMod p) ^ 2 - ((b : ZMod p) ^ 2 - 4 * a * c) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at this
    exact this
  push_cast at h2a h2
  set x : ZMod p := (-(b : ZMod p) - a * r) * ((2 : ZMod p) * (a : ZMod p))⁻¹ with hx
  refine ⟨((x.val : ℕ) : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h4 : (4 * a : ZMod p) ≠ 0 := by
      have : (4 * a : ZMod p) = 2 * (2 * a) := by ring
      rw [this]; exact mul_ne_zero h2 h2a
    have hxx : 2 * a * x = -(b : ZMod p) - a * r := by
      rw [hx]; field_simp
    apply (mul_right_inj' h4).mp
    rw [mul_zero]
    have : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
    rw [this, hxx]
    linear_combination hdz
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h4 : (4 * a : ZMod p) ≠ 0 := by
      have : (4 * a : ZMod p) = 2 * (2 * a) := by ring
      rw [this]; exact mul_ne_zero h2 h2a
    have hxx : 2 * a * x = -(b : ZMod p) - a * r := by
      rw [hx]; field_simp
    apply (mul_right_inj' h4).mp
    rw [mul_zero]
    have : 4 * a * (a * (x + r) ^ 2 + b * (x + r) + c) =
        (2 * a * x + 2 * a * r + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
    rw [this, hxx]
    linear_combination hdz
