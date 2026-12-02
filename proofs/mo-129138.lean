import OMAStatements.S_mo_129138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  have hne : ∀ z : ℂ, ‖z‖ < 1 → (1 - z) ≠ 0 := by
    intro z hz h
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  refine ⟨fun z hz => ?_, fun z w hz hw h => ?_⟩
  · have : (fun n : ℕ => z^(n+1)) = fun n => z * z^n := by
      funext n; ring
    rw [this, tsum_mul_left, tsum_geometric_of_norm_lt_one hz]
    field_simp [hne z hz]
  · have h1 := hne z hz
    have h2 := hne w hw
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
