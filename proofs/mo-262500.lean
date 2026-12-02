import OMAStatements.S_mo_262500

open scoped BigOperators

private theorem shifted_choose_two_add_le (a b : ℕ) :
    (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega]
      rw [Nat.choose_succ_succ' (b + 1) 1, Nat.choose_succ_succ' (a + b + 1) 1]
      simp only [Nat.choose_one_right, Nat.reduceAdd]
      omega

private theorem sum_shifted_choose_two_le (q : ℕ) (x : Fin q → ℕ) :
    ∑ j, (x j + 1).choose 2 ≤ ((∑ j, x j) + 1).choose 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      exact (Nat.add_le_add_left (ih fun j => x j.succ) _).trans (shifted_choose_two_add_le _ _)

theorem OMA.solution : type_of% @OMA.S_mo_262500.main := by
  intro n q i _ hi hsum
  let x (j : Fin q) := i j - 1
  have hpart (j : Fin q) : x j + 1 = i j := Nat.sub_add_cancel (hi j)
  have hdecomp : (∑ j, x j) + q = n := by
    calc
      (∑ j, x j) + q = ∑ j : Fin q, (x j + 1) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = n := by simpa only [hpart] using hsum
  have hx : (∑ j, x j) = n - q := by omega
  simpa only [hpart, hx] using sum_shifted_choose_two_le q x
