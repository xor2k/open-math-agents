import OMAStatements.S_mo_406319
import Mathlib

open OMA.S_mo_406319

theorem OMA.solution : type_of% @OMA.S_mo_406319.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Strip gluing energy-action additivity
    intro E₁ E₂ Ax₀ Ax₁ Ax₂ ω₁ ω₂ h1 h2
    linarith
  · -- (2) Action-area lower bound from E >= 0
    intro E Axm Axp ωu hE hEq
    linarith
  · -- (3) Spherical monotonicity energy quantization
    intro τ N c₁ hτ hN
    constructor
    · constructor
      · intro hpos
        have hc : (0 : ℝ) < (c₁ : ℝ) := pos_of_mul_pos_right hpos hτ.le
        exact_mod_cast hc
      · intro hc
        exact mul_pos hτ (by exact_mod_cast hc)
    · intro hle
      have hcast : (N : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hle
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      exact ⟨mul_le_mul_of_nonneg_left hcast hτ.le, mul_pos hτ hNpos⟩
  · -- (4) Mod-2N grading preservation
    intro μx indF c₁ N hdiv hind
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hdiv
    rw [Int.modEq_iff_dvd]
    refine ⟨k, ?_⟩
    linarith
  · -- (5) Novikov valuation min & non-negative energy sum
    intro w₁ w₂ n E _ hE
    refine ⟨fun hlt => min_eq_left hlt.le, Finset.sum_nonneg fun i _ => hE i, fun i => ?_⟩
    exact Finset.single_le_sum (f := E) (fun j _ => hE j) (Finset.mem_univ i)
