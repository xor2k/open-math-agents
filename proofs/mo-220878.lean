import OMAStatements.S_mo_220878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220878.main := by
  intro V _ _ m u v star lower h0 hs hl i
  induction i with
  | zero =>
    intro _
    simpa using h0
  | succ i ih =>
    intro hi
    obtain ⟨j, rfl⟩ : ∃ j, m = i + 1 + j := ⟨m - (i + 1), by omega⟩
    have h1 := ih (by omega)
    have e1 : i + 1 + j - i = j + 1 := by omega
    have e2 : i + 1 + j - (i + 1) = j := by omega
    have e3 : i + 1 + j - j = i + 1 := by omega
    have h2 := hl j (by omega)
    rw [e3] at h2
    rw [e1] at h1
    rw [e2, hs i (by omega)]
    have h3 := congrArg lower h1
    rw [map_smul, map_smul, h2, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at h3
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    have h4 := congrArg (fun x => ((j : ℚ) + 1)⁻¹ • x) h3
    simp only [smul_smul] at h4
    convert h4 using 2
    · rw [Nat.factorial_succ]
      push_cast
      field_simp
    · rw [Nat.factorial_succ]
      push_cast
      field_simp
