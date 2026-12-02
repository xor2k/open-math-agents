import OMAStatements.S_oeis_a207384

open Finset OMA.S_oeis_a207384

private theorem integer_step (n : ℕ) : integerTerm (n + 1) ≤ integerTerm n + 2 := by
  unfold integerTerm Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  split <;> omega

/-- adapted from `log_div_le` in Erdos930.erdos_930.variants.consecutive_strong.R1.H2.lean. -/
private theorem div_log_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx' : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans hx
  have ha := Real.log_div_self_antitoneOn hx' (hx'.trans hxy) hxy
  have hypos : 0 < Real.log y / y := by
    exact div_pos (Real.log_pos (by linarith)) (by linarith)
  simpa only [one_div_div] using one_div_le_one_div_of_le hypos ha

private theorem div_log_two_eq_four : (2 : ℝ) / Real.log 2 = 4 / Real.log 4 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

/-- Two steps in the real sequence span at least two units. -/
private theorem real_two_steps {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j) :
    realTerm i + 2 ≤ realTerm j := by
  have hindex : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hij
  have hquot : ((i : ℝ) + 1) / Real.log (i + 1) ≤
      ((j : ℝ) + 1) / Real.log (j + 1) := by
    by_cases h : i = 1
    · subst i
      norm_num
      rw [div_log_two_eq_four]
      exact div_log_le (by norm_num) (by exact_mod_cast (show 4 ≤ j + 1 by omega))
    · have hi' : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      exact div_log_le (by linarith) (by linarith)
  unfold realTerm
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := by
  intro n _
  classical
  let s := (Icc 1 (integerTerm (n + 1))).filter
    (fun k => (integerTerm n : ℝ) ≤ realTerm k ∧ realTerm k < integerTerm (n + 1))
  change 1 + s.card ∈ ({1, 2, 3} : Finset ℕ)
  have hcard : s.card ≤ 2 := by
    by_cases hs : s.Nonempty
    · let i := s.min' hs
      have hi := mem_filter.mp (s.min'_mem hs)
      have hwidth : (integerTerm (n + 1) : ℝ) ≤ (integerTerm n : ℝ) + 2 := by
        exact_mod_cast integer_step n
      have hsubset : s ⊆ {i, i + 1} := by
        intro j hj
        have hij : i ≤ j := s.min'_le j hj
        have hj' := mem_filter.mp hj
        have hjle : j ≤ i + 1 := by
          by_contra! h
          have hsep := real_two_steps ((mem_Icc.mp hi.1).1) (show i + 2 ≤ j by omega)
          linarith [hi.2.1, hj'.2.2]
        simp only [mem_insert, mem_singleton]
        omega
      exact (card_le_card hsubset).trans card_le_two
    · simp [not_nonempty_iff_eq_empty.mp hs]
  simp only [mem_insert, mem_singleton]
  omega
