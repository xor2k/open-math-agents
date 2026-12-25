import OMAStatements.S_mo_187116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187116.main := by
  refine ⟨fun g hg ↦ ⟨by omega, fun h2 ↦ by omega, fun h3 ↦ ⟨by omega, by omega⟩⟩,
    fun g hg ↦ ⟨by omega, fun h4 ↦ by omega, fun h4 ↦ by omega, fun h5 ↦ ⟨by omega, by omega⟩⟩, ?_⟩
  intro g hg
  have hden : (0 : ℚ) < 3 * (g : ℚ) - 3 := by
    have : (4 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 3) hden]
  linarith
