import OMAStatements.S_mo_455928

open scoped BigOperators
open OMA.S_mo_455928

private theorem sum_degrees {α : Type*} [Fintype α] {d : α → ℕ} {r : ℕ}
    (h : ∀ a, d a = 0 ∨ d a = r) :
    (∑ a, d a) = (Finset.univ.filter (fun a => 0 < d a)).card * r := by
  rw [← Finset.sum_const_nat (f := fun a => d a)]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : 0 < d a
    · simp [ha]
    · simp [Nat.eq_zero_of_not_pos ha]
  · intro a ha
    exact (h a).resolve_left (Nat.ne_of_gt (Finset.mem_filter.mp ha).2)

private theorem sum_left_eq_sum_right {m k : ℕ} (s : Edges m k) :
    (∑ i, leftDeg s i) = ∑ j, rightDeg s j := by
  let edgeIndicator (i : Fin m) (j : Fin (k * m)) : ℕ := if (i, j) ∈ s then 1 else 0
  have h : (∑ i, ∑ j, edgeIndicator i j) = ∑ j, ∑ i, edgeIndicator i j :=
    Finset.sum_comm
  simpa only [edgeIndicator, Finset.sum_boole, Nat.cast_id, leftDeg, rightDeg] using h

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  constructor
  · change Fintype.card (Fin m × Fin (k * m)) = k * m ^ 2
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  · intro s hLeft hRight
    have hDegrees := sum_left_eq_sum_right s
    rw [sum_degrees hLeft, sum_degrees hRight] at hDegrees
    have hCard := mul_right_cancel₀ (Nat.ne_of_gt hr) hDegrees
    have hBound : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card ≤ m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le Finset.univ (fun i => 0 < leftDeg s i)
    rw [← hCard, two_mul]
    exact Nat.add_le_add hBound hBound
