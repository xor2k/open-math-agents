import OMAStatements.S_mo_38992

open OMA.S_mo_38992

private theorem total_append (xs ys : List (ℕ × ℕ)) :
    total (xs ++ ys) = total xs + total ys := by
  simp only [total, List.map_append, List.sum_append]

private theorem total_equal_pair (n : ℕ) (hn : n ≠ 0) : total [(n, n)] = 1 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp [total, hn']

private theorem total_fork (a : ℕ) : total (fork a) = 1 := by
  by_cases ha : a = 0
  · subst a
    decide +kernel
  · rw [fork, if_neg ha, show a + 2 - 1 = a + 1 by omega,
      show 1 + 1 + 2 * a = 2 * (a + 1) by omega]
    exact total_equal_pair _ (by positivity)

private theorem chain_half (a : ℕ) :
    (↑(1 + a : ℕ) : ℚ) / ↑(2 * (a + 1) : ℕ) = 1 / 2 := by
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
  intro x
  cases x with
  | Binter a b =>
      intro _
      rw [parts, total_append, total_fork]
      rw [total_equal_pair _ (by positivity)]
      norm_num [selectedLabel]
  | Bend a =>
      intro _
      simpa only [parts, selectedLabel, Nat.cast_one] using total_fork a
  | Cinter a b =>
      intro _
      simp only [parts, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, chain_half, selectedLabel, Nat.cast_one]
      norm_num
  | Dinter a b =>
      intro _
      norm_num [parts, total_append, total_fork, selectedLabel]
  | Ecentre t =>
      intro _
      fin_cases t <;> decide +kernel
  | Earm t arm pos =>
      fin_cases t <;> fin_cases arm <;> fin_cases pos <;> unfold eligible <;> decide +kernel
  | F pos =>
      intro _
      fin_cases pos <;> decide +kernel
  | G pos =>
      intro _
      fin_cases pos <;> decide +kernel
