import OMAStatements.S_mo_292326
import Mathlib

open OMA.S_mo_292326

theorem OMA.solution : type_of% @OMA.S_mo_292326.main := by
  refine ⟨?_, ?_⟩
  · intro q w1 w2 n α β hq
    refine ⟨fun h1 h2 => ?_, fun h1 => ?_, ?_, fun h1 a b haw hwb hq1 => ?_⟩
    · unfold IsPure at h1 h2 ⊢
      rw [norm_mul, h1, h2, ← Real.rpow_add hq]
      congr 1; push_cast; ring
    · unfold IsPure at h1 ⊢
      rw [norm_inv, h1, ← Real.rpow_neg hq.le]
      congr 1; push_cast; ring
    · unfold IsPure
      rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq.le,
        ← Real.rpow_intCast q (-n)]
      congr 1; push_cast; ring
    · unfold IsPure at h1
      unfold IsMixed
      rw [h1]
      exact ⟨Real.rpow_le_rpow_of_exponent_le hq1.le (by
          have : (a : ℝ) ≤ (w1 : ℝ) := by exact_mod_cast haw
          linarith),
        Real.rpow_le_rpow_of_exponent_le hq1.le (by
          have : (w1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hwb
          linarith)⟩
  · intro K A B C _ _ _ _ _ _ _ _ _ _ f g TA TB TC hfinj hgsurj hex hsq1 hsq2
    constructor
    · have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
      have hr := LinearMap.finrank_range_add_finrank_ker g
      rw [LinearMap.range_eq_top.mpr hgsurj, finrank_top] at hr
      rw [← hex] at hr
      have hrf : Module.finrank K (LinearMap.range f) = Module.finrank K A :=
        LinearMap.finrank_range_of_inj hfinj
      omega
    · intro μ b hb hTb
      by_cases hgb : g b = 0
      · left
        have hmem : b ∈ LinearMap.range f := by rwa [hex]
        obtain ⟨a, rfl⟩ := hmem
        refine ⟨a, fun ha0 => hb (by rw [ha0, map_zero]), hfinj ?_⟩
        rw [← hsq1, hTb, map_smul]
      · right
        refine ⟨g b, hgb, ?_⟩
        rw [← hsq2, hTb, map_smul]
