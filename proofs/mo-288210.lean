import OMAStatements.S_mo_288210

open OMA.S_mo_288210

private lemma applyWord_snoc (w : List Bool) (b : Bool) (p : ℤ × ℤ) :
    applyWord (w ++ [b]) p = step b (applyWord w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (step a p)

private lemma bits_child (n k : ℕ) (hk : k < 2) :
    bits (2 * (n + 1) + k) = bits (n + 1) ++ [k == 1] := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (n + 1) + k = m + 1 :=
    ⟨2 * n + 1 + k, by omega⟩
  rw [hm, bits.eq_2]
  have hdiv : (m + 1) / 2 = n + 1 := by omega
  have hmod : (m + 1) % 2 = k := by omega
  rw [hdiv, hmod]

private lemma cw_child (n k : ℕ) (hk : k < 2) :
    cw (2 * n + 1 + k) = step (k == 1) (cw n) := by
  unfold cw
  rw [show 2 * n + 1 + k + 1 = 2 * (n + 1) + k by omega, bits_child n k hk]
  have hne : bits (n + 1) ≠ [] := by
    rw [bits.eq_2]
    simp
  have tail_append (l : List Bool) (h : l ≠ []) :
      (l ++ [k == 1]).tail = l.tail ++ [k == 1] := by
    cases l with
    | nil => exact (h rfl).elim
    | cons b bs => rfl
  rw [tail_append _ hne]
  exact applyWord_snoc _ _ _

private lemma col_step {p q r : ℤ × ℤ} (b : Bool) (h : Col p q r) :
    Col (step b p) (step b q) (step b r) := by
  unfold Col at h ⊢
  cases b <;> simp [step] <;> linear_combination h

private def Previous (n : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < n ∧ Col (cw i) (cw j) (cw n)

private lemma previous_child {n k : ℕ} (h : Previous n) (hk : k < 2) :
    Previous (2 * n + 1 + k) := by
  obtain ⟨i, j, hij, hjn, hc⟩ := h
  refine ⟨2 * i + 1 + k, 2 * j + 1 + k, by omega, by omega, ?_⟩
  rw [cw_child i k hk, cw_child j k hk, cw_child n k hk]
  exact col_step (k == 1) hc

private lemma previous_small {n : ℕ} (h : n ≤ 12)
    (hn : n ∉ ({0, 1, 2, 4, 5} : Finset ℕ)) : Previous n := by
  interval_cases n <;> simp at hn
  · exact ⟨0, 1, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨0, 2, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨0, 1, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨2, 4, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨0, 5, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨1, 4, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨2, 5, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩
  · exact ⟨0, 4, by decide, by decide, by norm_num [Col, cw, bits, applyWord, step]⟩

private lemma previous_false {n : ℕ} (hn : n ∈ ({0, 1, 2, 4, 5} : Finset ℕ)) :
    ¬ Previous n := by
  rintro ⟨i, j, hij, hjn, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    interval_cases j <;> interval_cases i <;> norm_num [Col, cw, bits, applyWord, step] at hc

theorem OMA.solution : type_of% @OMA.S_mo_288210.main := by
  intro n
  change Previous n ↔ n ∉ ({0, 1, 2, 4, 5} : Finset ℕ)
  constructor
  · intro h hn
    exact previous_false hn h
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hsmall : n ≤ 12
      · exact previous_small hsmall hn
      · have hk : (n - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hrepr : n = 2 * ((n - 1) / 2) + 1 + (n - 1) % 2 := by omega
        have hlt : (n - 1) / 2 < n := by omega
        have hp : (n - 1) / 2 ∉ ({0, 1, 2, 4, 5} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hrepr]
        exact previous_child (ih _ hlt hp) hk
