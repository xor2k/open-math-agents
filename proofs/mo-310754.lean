import OMAStatements.S_mo_310754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X ha ha1 h0 _ hr ⟨k, hk⟩
  set s := Real.sqrt α with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s ^ 2 = α := Real.sq_sqrt ha.le
  have s1 : s < 1 := by nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    cases k with
    | zero => simp [h0] at hk
    | succ m => exact ⟨m, rfl⟩
  have key : ∀ j, X (m + 1 + j) = 2 * s ^ j ∧ X (m + 1 + j + 1) = 2 * s ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hk, ?_⟩
      have := hr m
      rw [show m + 2 = m + 1 + 0 + 1 by ring, show m + 1 = m + 1 + 0 by ring, hk] at this
      rw [this]; norm_num; rw [hs]; ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have := hr (m + 1 + j)
      rw [show m + 1 + j + 2 = m + 1 + (j + 1) + 1 by ring,
        show m + 1 + j + 1 = m + 1 + (j + 1) by ring, ih.1] at this
      rw [show m + 1 + (j+1) = m + 1 + j + 1 by ring, ih.2] at this
      rw [show m + 1 + (j+1) + 1 = m + 1 + j + 1 + 1 by ring, this]
      have e : (2 * s ^ (j + 1)) ^ 2 - α * (2 * s ^ j) ^ 2 = 0 := by rw [← ss]; ring
      rw [e, zero_mul, zero_div, add_zero,
        show α * (2 * s ^ (j + 1)) ^ 2 = (2 * s ^ (j + 1 + 1)) ^ 2 by rw [← ss]; ring]
      exact Real.sqrt_sq (by positivity)
  rw [← Filter.tendsto_add_atTop_iff_nat (m + 1)]
  have : (fun n => X (n + (m + 1))) = fun n => 2 * s ^ n := by
    funext n; rw [add_comm]; exact (key n).1
  rw [this]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one s0 s1).const_mul 2
