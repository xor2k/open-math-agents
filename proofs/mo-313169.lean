import OMAStatements.S_mo_313169
import Mathlib

namespace OMA.P_mo_313169

open OMA.S_mo_313169

end OMA.P_mo_313169

open OMA.P_mo_313169 OMA.S_mo_313169 in
theorem OMA.solution : type_of% @OMA.S_mo_313169.main := by
  intro wP wM rSq t0 χ τ b₂P b₂M
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi2 : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have hpi8 : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  have hp : 2 * cgbChi wP wM rSq t0 + 3 * hirzTau wP wM =
      (2 * wP + rSq - t0) / (4 * Real.pi ^ 2) := by
    unfold cgbChi hirzTau; field_simp [hpi]; ring
  have hm : 2 * cgbChi wP wM rSq t0 - 3 * hirzTau wP wM =
      (2 * wM + rSq - t0) / (4 * Real.pi ^ 2) := by
    unfold cgbChi hirzTau; field_simp [hpi]; ring
  refine ⟨hp, hm, ?_, ⟨by ring, by ring⟩, by norm_num, by norm_num, ⟨by ring, by ring⟩⟩
  intro hwP hwM hr
  have hp0 : 2 * cgbChi wP wM rSq 0 + 3 * hirzTau wP wM =
      (2 * wP + rSq) / (4 * Real.pi ^ 2) := by
    unfold cgbChi hirzTau; field_simp [hpi]; ring
  have hm0 : 2 * cgbChi wP wM rSq 0 - 3 * hirzTau wP wM =
      (2 * wM + rSq) / (4 * Real.pi ^ 2) := by
    unfold cgbChi hirzTau; field_simp [hpi]; ring
  have hgp : 0 ≤ 2 * cgbChi wP wM rSq 0 + 3 * hirzTau wP wM := by
    rw [hp0]; exact div_nonneg (by linarith) (le_of_lt hpi2)
  have hgm : 0 ≤ 2 * cgbChi wP wM rSq 0 - 3 * hirzTau wP wM := by
    rw [hm0]; exact div_nonneg (by linarith) (le_of_lt hpi2)
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_, ?_, ?_, ?_⟩
  · rw [hp0, div_eq_zero_iff]
    constructor
    · intro h; rcases h with h1 | h2
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · rintro ⟨rfl, rfl⟩; left; ring
  · rw [hm0, div_eq_zero_iff]
    constructor
    · intro h; rcases h with h1 | h2
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · rintro ⟨rfl, rfl⟩; left; ring
  · unfold cgbChi
    rw [div_eq_zero_iff]
    constructor
    · intro h; rcases h with h1 | h2
      · exact ⟨by linarith, by linarith, by linarith⟩
      · linarith
    · rintro ⟨rfl, rfl, rfl⟩; left; ring
  · intro hor
    rw [hp0]
    refine div_pos ?_ hpi2
    rcases hor with h1 | h2 <;> linarith
