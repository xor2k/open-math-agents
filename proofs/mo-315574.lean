import OMAStatements.S_mo_315574
import Mathlib

open OMA.S_mo_315574

theorem OMA.solution : type_of% @OMA.S_mo_315574.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) (x + 2y)^2 = x^2 mod 4
    intro x y
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hx : (((x + 2 * y) ^ 2 : ℤ) : ZMod 4) = (x : ZMod 4) ^ 2 + 4 * ((x : ZMod 4) * (y : ZMod 4) + (y : ZMod 4) ^ 2) := by
      push_cast; ring
    rw [show ((x + 2 * y) ^ 2 : ZMod 4) = (((x + 2 * y) ^ 2 : ℤ) : ZMod 4) by push_cast; rfl,
        hx, h4, zero_mul, add_zero]
  · -- (2) pontSq evaluations and quadratic refinement
    refine ⟨by decide, by decide, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> decide
  · -- (3) Exact torsion relations in AddCircle 1 = R/Z
    dsimp only
    have h2h : (2 : ℕ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      norm_num
    have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
      intro h0
      have hnorm : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = (1 / 2 : ℝ) := by
        have hiff := AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := (1 / 2 : ℝ)) (by norm_num)
        rw [hiff.mpr (by norm_num)]; norm_num
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have h2q : (2 : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; norm_num
    have h4q : (4 : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have : (4 : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) =
          (2 : ℕ) • ((2 : ℕ) • ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) := by
        rw [← mul_nsmul]
      rw [this, h2q, h2h]
    have h2e : (2 : ℕ) • ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; norm_num
    have h4e : (4 : ℕ) • ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have : (4 : ℕ) • ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) =
          (2 : ℕ) • ((2 : ℕ) • ((1 / 8 : ℝ) : AddCircle (1 : ℝ))) := by
        rw [← mul_nsmul]
      rw [this, h2e, h2q]
    exact ⟨h2h, hne, h4q, h2q, h2e, h4e⟩
  · -- (4) Coboundary shift invariance and solution subgroup
    intro C2 C3 C4 _ _ _ d2 d3 hdd
    refine ⟨fun w c η => by rw [map_add, hdd η, add_zero],
      fun w1 w2 c1 c2 h1 h2 => ⟨?_, ?_⟩⟩
    · rw [map_add]
      calc d3 w1 + d3 w2 + (c1 + c2) = (d3 w1 + c1) + (d3 w2 + c2) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    · rw [map_neg]
      calc -d3 w1 + -c1 = -(d3 w1 + c1) := by abel
        _ = 0 := by rw [h1, neg_zero]
  · -- (5) Integral-lift shift of A^3 / 8 in AddCircle 1
    intro x y
    rw [← QuotientAddGroup.mk_sub]
    have halg : ((x + 2 * y : ℤ) : ℝ) ^ 3 / 8 - (x : ℝ) ^ 3 / 8 =
        ((3 * x ^ 2 * y + 6 * x * y ^ 2 : ℤ) : ℝ) / 4 + ((y ^ 3 : ℤ) : ℝ) * (1 : ℝ) := by
      push_cast; ring
    have hper : ((((y ^ 3 : ℤ) : ℝ) * (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero]
    rw [halg, QuotientAddGroup.mk_add, hper, add_zero]
