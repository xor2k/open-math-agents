import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ hcard
  classical
  have h3_dvd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 h3_dvd
  have hω3 : (ω : F) ^ 3 = 1 := by
    have hpow : ω ^ 3 = 1 := by
      rw [← hω]
      exact pow_orderOf_eq_one ω
    simpa using congr_arg (Units.val : Fˣ → F) hpow
  have hω1 : (ω : F) ≠ 1 := by
    intro h
    have h1 : ω = 1 := Units.ext h
    rw [h1, orderOf_one] at hω
    norm_num at hω
  have hquad : (ω : F) ^ 2 + (ω : F) + 1 = 0 := by
    have h0 : ((ω : F) - 1) * ((ω : F) ^ 2 + (ω : F) + 1) = 0 := by
      linear_combination hω3
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) hω1
    · exact h
  refine ⟨12 * (2 * (ω : F) + 1), ?_⟩
  linear_combination -576 * hquad
