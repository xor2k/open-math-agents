import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1
import Mathlib

/-! The discrete Elliott–Halberstam estimates imply the estimates for real exponents. -/

open ElliottHalberstamConjecture

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H1 := by
  intro h θ hθ A _
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (1 - θ))
  have hθk : θ ≤ 1 - 1 / ((k : ℝ) + 2) := by
    apply le_sub_comm.mp
    exact (one_div_le (by positivity) (sub_pos.mpr hθ)).2 (hk.trans (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_ge A
  obtain ⟨X₀, hX₀⟩ := h k m
  let errorSum (x : ℕ) (b : ℝ) : ℝ :=
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ b⌋₊, E x q
  have hsum (x : ℕ) (hx : 1 ≤ (x : ℝ)) :
      errorSum x θ ≤ errorSum x (1 - 1 / ((k : ℝ) + 2)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hθk)))
    intro q _ _
    exact Real.iSup_nonneg (fun _ => abs_nonneg _)
  let normalizedError (x : ℕ) : ℝ := errorSum x θ * Real.log (x : ℝ) ^ A / x
  obtain ⟨B, hB⟩ := Finite.exists_le (fun x : Fin X₀ => normalizedError x)
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left 1 B), ?_⟩
  intro x hx
  change errorSum x θ ≤ max 1 B * (x : ℝ) / Real.log (x : ℝ) ^ A
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x from hx)
  have hx1 : (1 : ℝ) ≤ x := (by norm_num : (1 : ℝ) ≤ 3).trans hx3
  have hxpos : (0 : ℝ) < x := zero_lt_one.trans_le hx1
  have hlog : 1 ≤ Real.log (x : ℝ) := by
    calc
      1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) hx3
  have hpow : 0 < Real.log (x : ℝ) ^ A :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _
  by_cases hX : X₀ ≤ x
  · have hpow_le : Real.log (x : ℝ) ^ A ≤ Real.log (x : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog hm
    calc
      _ ≤ errorSum x (1 - 1 / ((k : ℝ) + 2)) := hsum x hx1
      _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ m := hX₀ x hX
      _ ≤ (x : ℝ) / Real.log (x : ℝ) ^ A :=
        div_le_div_of_nonneg_left hxpos.le hpow hpow_le
      _ ≤ max 1 B * (x : ℝ) / Real.log (x : ℝ) ^ A := by
        apply div_le_div_of_nonneg_right _ hpow.le
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 B) hxpos.le
  · have hprefix : normalizedError x ≤ max 1 B :=
      (hB ⟨x, Nat.lt_of_not_ge hX⟩).trans (le_max_right 1 B)
    exact (le_div_iff₀ hpow).2 ((div_le_iff₀ hxpos).1 hprefix)
