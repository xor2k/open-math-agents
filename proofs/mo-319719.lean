import OMAStatements.S_mo_319719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hnonneg : 0 ≤ harmonic k := by
      unfold harmonic
      positivity
    have hinv : 0 < (↑(k + 1) : ℚ)⁻¹ := by positivity
    change ((k : ℚ) + 1) * harmonic k < (↑(k + 1) + 1) * harmonic (k + 1)
    rw [harmonic_succ]
    calc
      ((k : ℚ) + 1) * harmonic k ≤ (↑(k + 1) + 1) * harmonic k :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hnonneg
      _ < (↑(k + 1) + 1) * (harmonic k + (↑(k + 1) : ℚ)⁻¹) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hinv) (by positivity)
  refine ⟨hmono, ?_⟩
  intro c n m hn hm
  have hproduct (k : ℕ) (hk : harmonic k = c / ((k : ℚ) + 1)) :
      ((k : ℚ) + 1) * harmonic k = c := by
    rw [mul_comm]
    exact (eq_div_iff_mul_eq (by positivity : (k : ℚ) + 1 ≠ 0)).mp hk
  exact hmono.injective ((hproduct n hn).trans (hproduct m hm).symm)
