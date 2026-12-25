import OMAStatements.S_mo_337049
import Mathlib

open OMA.S_mo_337049 in
theorem OMA.solution : type_of% @OMA.S_mo_337049.main := by
  intro V W _ _ _ _ X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hnd B ω B' ω'
    constructor
    · intro h
      constructor
      · rw [← sub_eq_zero]
        apply hnd
        intro E
        have h1 := congrArg Complex.re (h 0 E 0)
        simp only [Z] at h1
        rw [map_sub]
        linarith
      · rw [← sub_eq_zero]
        apply hnd
        intro E
        have h1 := congrArg Complex.im (h 0 E 0)
        simp only [Z] at h1
        rw [map_sub]
        linarith
    · rintro ⟨h1, h2⟩ r D s
      simp only [Z, X.restrict, h1, h2]
  · intro B ω x y r D s
    have h1 : X.ρ (B + x • X.F) = X.ρ B := by simp [X.fibre]
    have h2 : X.ρ (ω + y • X.F) = X.ρ ω := by simp [X.fibre]
    simp only [Z, X.restrict, h1, h2]
  · intro _ hF
    have h := LinearMap.finrank_range_add_finrank_ker X.ρ
    have hk : 0 < Module.finrank ℝ (LinearMap.ker X.ρ) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨X.F, X.fibre⟩, fun h0 => hF (congrArg Subtype.val h0)⟩
    omega
  · intro B ω r D s hw hr hv him
    simp only [Z, mukaiSq, X.restrict] at *
    have hE := X.hodge (X.ρ ω) (D - r • X.ρ B) (by linarith) (by
      rw [X.symm]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hE
    rw [X.symm (X.ρ B) D] at hE
    generalize X.Q (X.ρ ω) (X.ρ ω) = w at *
    generalize X.Q (X.ρ B) (X.ρ B) = b at *
    generalize X.Q D (X.ρ B) = d at *
    generalize X.Q D D = q at *
    have h1 : 2 < r * r * w := by nlinarith [mul_le_mul hr hr zero_le_one (by linarith)]
    have h2 : 0 < r * (d - s - r / 2 * (b - w)) := by nlinarith
    exact (mul_pos_iff_of_pos_left (by linarith)).1 h2
  · intro B ω s hs
    simp only [Z, mukaiSq, X.restrict] at *
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      linarith
    · simp only [Complex.ofReal_im]
      ring
