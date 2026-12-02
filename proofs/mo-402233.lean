import OMAStatements.S_mo_402233

open OMA.S_mo_402233

private lemma phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 (le_refl 1)
    simp only [pow_one, Nat.sub_self, F, Nat.reduceAdd, zero_add, Nat.fib_one, Nat.fib_two,
      Nat.cast_one, one_mul] at h1
    linarith
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [Nat.reduceAdd, Nat.sub_self, F, Nat.fib_one, Nat.fib_two, Nat.cast_one, one_mul]
      exact phi_sq
    | succ m hm ih =>
      have hfib : F (m + 1) = F m + F (m - 1) := by
        simp only [F]
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [hm1]
        have : m + 1 + 1 = m + 2 := rfl
        rw [this, Nat.fib_add_two]
        push_cast
        ring
      calc
        φ ^ (m + 1 + 1) = φ ^ (m + 1) * φ := by ring
        _ = (F m * φ + F (m - 1)) * φ := by rw [ih]
        _ = F m * (φ ^ 2) + F (m - 1) * φ := by ring
        _ = F m * (φ + 1) + F (m - 1) * φ := by rw [phi_sq]
        _ = (F m + F (m - 1)) * φ + F m := by ring
        _ = F (m + 1) * φ + F (m + 1 - 1) := by
          rw [← hfib]
          simp only [Nat.add_sub_cancel]
