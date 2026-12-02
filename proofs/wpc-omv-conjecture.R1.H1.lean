import OMAReductions.R_wpc_omv_conjecture_R1
import Mathlib

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  unfold OMA.R_wpc_omv_conjecture_R1.H1
  rintro h ε hε ⟨alg, T, C, hC, hT, hSolves⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let δ : ℝ := ε - 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := sub_pos.mpr hk
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ δ⁻¹)
  refine h k ⟨alg, T, N₀, ?_, hSolves⟩
  intro n hn
  have hroot : C ^ δ⁻¹ < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
  have hn_pos : 0 < (n : ℝ) := (Real.rpow_nonneg hC.le _).trans_lt hroot
  have hC_le : C ≤ (n : ℝ) ^ δ :=
    (Real.rpow_inv_le_iff_of_pos hC.le hn_pos.le hδ).mp hroot.le
  calc
    (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hT n (Nat.cast_pos.mp hn_pos)
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (3 - ε) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp [δ]
      ring
