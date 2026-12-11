import OMAStatements.S_oeis_a076635

open OMA.S_oeis_a076635

private lemma b_step (n k : ℕ) :
    b n (k + 3) = |b n (k + 2)| - b n (k + 1) ^ 2 := by
  simp [b]

private lemma b_one_cycle (m : ℕ) :
    b 1 (3 * m + 4) = -1 ∧ b 1 (3 * m + 5) = 1 := by
  induction m with
  | zero =>
      norm_num [b]
  | succ m ih =>
      rcases ih with ⟨hneg, hone⟩
      have hzero' : b 1 (3 * m + 6) = 0 := by
        rw [show 3 * m + 6 = (3 * m + 3) + 3 by omega, b_step]
        rw [show 3 * m + 3 + 2 = 3 * m + 5 by omega,
          show 3 * m + 3 + 1 = 3 * m + 4 by omega, hone, hneg]
        norm_num
      have hneg' : b 1 (3 * m + 7) = -1 := by
        rw [show 3 * m + 7 = (3 * m + 4) + 3 by omega, b_step]
        rw [show 3 * m + 4 + 2 = 3 * m + 6 by omega,
          show 3 * m + 4 + 1 = 3 * m + 5 by omega, hzero', hone]
        norm_num
      have hone' : b 1 (3 * m + 8) = 1 := by
        rw [show 3 * m + 8 = (3 * m + 5) + 3 by omega, b_step]
        rw [show 3 * m + 5 + 2 = 3 * m + 7 by omega,
          show 3 * m + 5 + 1 = 3 * m + 6 by omega, hneg', hzero']
        norm_num
      have hneg_index : 3 * (m + 1) + 4 = 3 * m + 7 := by omega
      have hone_index : 3 * (m + 1) + 5 = 3 * m + 8 := by omega
      rw [hneg_index, hone_index]
      exact ⟨hneg', hone'⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076635.main) := by
  intro h
  rcases h 1 (by norm_num) with ⟨⟨A, hA⟩, _⟩
  have hp : 0 < b 1 (3 * (A + 1) + 4) := hA _ (by omega)
  rw [(b_one_cycle (A + 1)).1] at hp
  norm_num at hp
