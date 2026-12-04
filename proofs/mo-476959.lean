import OMAStatements.S_mo_476959

open OMA.S_mo_476959

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  intro n k x v a
  dsimp only
  intro hv he
  let r : Fin n → ℝ := fun j => ∑ i : Fin k, x (j.val + i.val) * v i
  have hrow (i : Fin k) : (∑ j : Fin n, x (j.val + i.val) * r j) = a * v i := by
    have hi := congrFun he i
    change (∑ l : Fin k, (∑ j : Fin n, x (j.val + i.val) * x (j.val + l.val)) * v l) =
      a * v i at hi
    rw [← hi]
    simp only [r, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have ha : a = ∑ j : Fin n, r j ^ 2 := by
    calc
      a = a * (∑ i : Fin k, v i ^ 2) := by rw [hv, mul_one]
      _ = ∑ i : Fin k, (a * v i) * v i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i : Fin k, (∑ j : Fin n, x (j.val + i.val) * r j) * v i := by
        simp only [hrow]
      _ = ∑ j : Fin n, r j ^ 2 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        calc
          (∑ i : Fin k, (x (j.val + i.val) * r j) * v i)
              = ∑ i : Fin k, (x (j.val + i.val) * v i) * r j := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = r j ^ 2 := by
            rw [← Finset.sum_mul]
            change r j * r j = r j ^ 2
            ring
  have hb (j : Fin n) : r j ^ 2 ≤ a := by
    rw [ha]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  refine ⟨ha, hb, ?_⟩
  change a = 0 ↔ ∀ j, r j = 0
  constructor
  · intro h j
    have hj := hb j
    rw [h] at hj
    by_contra hn
    exact (not_lt_of_ge hj) (sq_pos_of_ne_zero hn)
  · intro h
    simpa [h] using ha
