import OMAStatements.S_mo_124923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : ∀ i : ℕ, OMA.S_mo_124923.e0 (x * (0:ℝ)^i) = if i = 0 then (1 - x)⁻¹ else 1 := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [OMA.S_mo_124923.e0, tsum_geometric_of_abs_lt_one hx]
    · have hz : x * (0:ℝ)^i = 0 := by simp [zero_pow hi.ne']
      rw [hz, if_neg hi.ne']
      unfold OMA.S_mo_124923.e0
      rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp
  simp_rw [h0]
  have : HasProd (fun i : ℕ => if i = 0 then (1 - x)⁻¹ else (1:ℝ)) ((1 - x)⁻¹) := by
    have := hasProd_single (f := fun i : ℕ => if i = 0 then (1 - x)⁻¹ else (1:ℝ)) 0 (by intro b hb; simp [hb])
    simpa using this
  exact this
