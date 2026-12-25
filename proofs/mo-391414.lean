import OMAStatements.S_mo_391414
import Mathlib

open OMA.S_mo_391414

theorem OMA.solution : type_of% @OMA.S_mo_391414.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Strong deformation retraction of slit star R onto y0
    intro N y0 y
    dsimp only
    have hcont : Continuous (fun p : ℝ × ℂ => ((1 - p.1 : ℝ) : ℂ) * p.2 + (p.1 : ℂ) * y0) := by
      fun_prop
    refine ⟨hcont, fun z _ => ⟨by simp, by simp⟩, fun t => by push_cast; ring, ?_⟩
    rintro t z ht0 ht1 (rfl | ⟨i, s, hs0, hs1, rfl⟩)
    · left; push_cast; ring
    · right
      refine ⟨i, (1 - t) * s, mul_nonneg (by linarith) hs0, by nlinarith, ?_⟩
      push_cast; ring
  · -- (2) Radial retraction of C \ {0} onto S^1 and homotopy avoiding 0
    intro z hz
    dsimp only
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnr : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnz.le, div_self hnz.ne']
    refine ⟨hnr, fun h1 => by rw [h1, Complex.ofReal_one, div_one], fun t ht0 ht1 => ?_⟩
    have hcoef_pos : 0 < (1 - t) + t / ‖z‖ := by
      by_cases ht : t = 0
      · subst ht; norm_num
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have : 0 < t / ‖z‖ := div_pos htp hnz
        linarith
    have heq : ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * (z / (‖z‖ : ℂ)) =
        (((1 - t) + t / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
    rw [heq]
    exact mul_ne_zero (by exact_mod_cast hcoef_pos.ne') hz
  · -- (3) Picard-Lefschetz symplectic transvection
    intro V _ _ ω δ hskew
    have hdd : ω δ δ = 0 := by linarith [hskew δ δ]
    refine ⟨by unfold plTwist; rw [hdd, zero_smul, add_zero], fun x y => ?_, fun x => ?_⟩
    · unfold plTwist
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hskew δ y, hdd]
      ring
    · unfold plTwist
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hdd,
        mul_zero, sub_zero, sub_add_cancel]
  · -- (4) Lefschetz fibration Euler characteristic
    dsimp only; exact ⟨by norm_num, by norm_num, fun g N => by ring⟩
