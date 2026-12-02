import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  filter_upwards [hA, Filter.eventually_ge_atTop 1] with x hx hx1
  obtain ⟨j, s, hj, hjA, hs, hsA, hdvd, hsq, hp⟩ := hx
  have hk : ((Nat.log 3 x : ℕ) : ℝ) ≤ Real.log x := by
    have h1 : 3 ^ Nat.log 3 x ≤ x := Nat.pow_log_le_self 3 (by omega)
    have h2 : ((3:ℝ) ^ Nat.log 3 x) ≤ x := by exact_mod_cast h1
    have h3 : Real.log ((3:ℝ) ^ Nat.log 3 x) ≤ Real.log x :=
      Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (1:ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have h5 : (0:ℝ) ≤ (Nat.log 3 x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hfl : (Nat.log 3 x)^A ≤ ⌊Real.log x ^ A⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk A
  obtain ⟨c, hc⟩ := hdvd
  have hsc : (x + j) / s = c := by
    rw [hc]; exact Nat.mul_div_cancel_left c hs
  rw [hsc] at hp
  refine ⟨c, s, hp, hs, ?_, hsA.trans hfl, ?_, ?_⟩
  · by_contra h
    have h' : c ≤ s := not_lt.mp h
    have : s * c ≤ s * s := Nat.mul_le_mul_left s h'
    nlinarith
  · nlinarith
  · nlinarith
