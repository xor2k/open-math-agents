import OMAStatements.S_oeis_a281900

open OMA.S_oeis_a281900

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281900.main) := by
  rintro ⟨a, hlex, hall⟩
  unfold IsA281579 at hlex
  obtain ⟨ha, hmin⟩ := hlex
  let b : ℕ → ℕ := fun _ => 1
  have hb : HasRunProperty b := by
    unfold HasRunProperty
    refine ⟨fun _ => Nat.zero_lt_one, ?_⟩
    intro n
    unfold IsRightMaximalAP
    refine ⟨Nat.zero_lt_one, (1 : ℤ), ?_, ?_⟩
    · intro i hi
      change i < 1 at hi
      have hi0 : i = 0 := by omega
      subst i
      simp [b]
    · norm_num [b]
  rcases hmin b hb with h | ⟨k, hk, _⟩
  · obtain ⟨i, hi⟩ := hall 2 (by decide)
    rw [← h] at hi
    norm_num [b] at hi
  · unfold HasRunProperty at ha
    have hp := ha.1 k
    change a k < 1 at hk
    omega
