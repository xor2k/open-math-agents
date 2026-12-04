import OMAStatements.S_oeis_a308344
open OMA.S_oeis_a308344

private instance decLesserTwinPrime (p : ℕ) : Decidable (IsLesserTwinPrime p) :=
  inferInstanceAs (Decidable (p.Prime ∧ (p + 2).Prime))

private instance decTwinRank (m : ℕ) : Decidable (IsTwinRank m) :=
  inferInstanceAs (Decidable (1 ≤ m ∧ (6 * m - 1).Prime ∧ (6 * m + 1).Prime))

private lemma lesserTwin_iff_twinRank (m : ℕ) (hm : 1 ≤ m) :
    IsLesserTwinPrime (6 * m - 1) ↔ IsTwinRank m := by
  unfold IsLesserTwinPrime IsTwinRank
  rw [show 6 * m - 1 + 2 = 6 * m + 1 by omega]
  simp [hm]

private lemma lesserTwin_cases {p : ℕ} (hp : IsLesserTwinPrime p) :
    p = 3 ∨ ∃ m, IsTwinRank m ∧ p = 6 * m - 1 := by
  by_cases h3 : p = 3
  · exact Or.inl h3
  have h2 : p ≠ 2 := by
    intro he
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp.2
  have h4 : p ≠ 4 := by
    intro he
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp.1
  have h5 : 5 ≤ p := by
    have := hp.1.two_le
    omega
  have hEven : p % 2 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp.1).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have hThree : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp.1).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have hThreeNext : (p + 2) % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp.2).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have hMod : p % 6 = 5 := by
    have hTwoMod : p % 6 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by decide)
    have hThreeMod : p % 6 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by decide)
    have hAddMod : (p % 6 + 2) % 3 = (p + 2) % 3 := by
      rw [Nat.add_mod (p % 6) 2 3, hThreeMod, ← Nat.add_mod p 2 3]
    have hBound : p % 6 < 6 := Nat.mod_lt p (by decide)
    generalize p % 6 = r at hTwoMod hThreeMod hAddMod hBound ⊢
    interval_cases r <;> omega
  let m := p / 6 + 1
  have hm : 1 ≤ m := by omega
  have he : p = 6 * m - 1 := by dsimp [m]; omega
  exact Or.inr ⟨m, (lesserTwin_iff_twinRank m hm).mp (he ▸ hp), he⟩

private lemma count_lesserTwin (m : ℕ) (hm : 1 ≤ m) :
    Nat.count IsLesserTwinPrime (6 * m - 1) = Nat.count IsTwinRank m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    let m := k + 1
    change Nat.count IsLesserTwinPrime (6 * (m + 1) - 1) = Nat.count IsTwinRank (m + 1) + 1
    change Nat.count IsLesserTwinPrime (6 * m - 1) = Nat.count IsTwinRank m + 1 at ih
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hinterval (i : ℕ) (hi : i ≤ 5) :
        Nat.count IsLesserTwinPrime (6 * m + i) = Nat.count IsLesserTwinPrime (6 * m) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hn : ¬ IsLesserTwinPrime (6 * m + i) := by
          intro ht
          rcases lesserTwin_cases ht with h | ⟨r, hr, h⟩
          · omega
          · have := hr.1
            omega
        rw [show 6 * m + (i + 1) = (6 * m + i) + 1 by omega,
          Nat.count_succ IsLesserTwinPrime, if_neg hn, Nat.add_zero, ih (by omega)]
    rw [show 6 * (m + 1) - 1 = 6 * m + 5 by omega, hinterval 5 (by omega),
      show 6 * m = (6 * m - 1) + 1 by omega,
      Nat.count_succ IsLesserTwinPrime, ih, Nat.count_succ IsTwinRank m]
    by_cases hr : IsTwinRank m
    · have ht := (lesserTwin_iff_twinRank m hm).mpr hr
      rw [if_pos hr, if_pos ht]
    · have ht := mt (lesserTwin_iff_twinRank m hm).mp hr
      rw [if_neg hr, if_neg ht]

private lemma count_nth_of_nonzero {p : ℕ → Prop} [DecidablePred p] {n : ℕ}
    (h : Nat.nth p n ≠ 0) : Nat.count p (Nat.nth p n) = n := by
  apply Nat.count_nth
  intro hf
  by_contra! hn
  exact h (Nat.nth_eq_zero.mpr (Or.inr ⟨hf, hn⟩))

private lemma pentagonal_identity (m : ℕ) (hm : 1 ≤ m) :
    ((6 * m - 1) ^ 2 - 1) / 24 = A000326 m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h : (6 * k + 5) ^ 2 = 12 * ((k + 1) * (3 * k + 2)) + 1 := by ring
  rw [show 6 * (k + 1) - 1 = 6 * k + 5 by omega, h, Nat.add_sub_cancel,
    A000326, show 3 * (k + 1) - 1 = 3 * k + 2 by omega]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  intro n hn
  change (Nat.nth IsLesserTwinPrime n ^ 2 - 1) / 24 = A000326 (Nat.nth IsTwinRank (n - 1))
  by_cases hp : Nat.nth IsLesserTwinPrime n = 0
  · have hm : Nat.nth IsTwinRank (n - 1) = 0 := by
      by_contra h
      have hr := Nat.nth_mem_of_ne_zero h
      have hc := count_nth_of_nonzero h
      have ht := (lesserTwin_iff_twinRank _ hr.1).mpr hr
      have he := Nat.nth_count ht
      rw [count_lesserTwin _ hr.1, hc, show n - 1 + 1 = n by omega, hp] at he
      have := hr.1
      omega
    rw [hp, hm]
    decide
  · have ht := Nat.nth_mem_of_ne_zero hp
    have hc := count_nth_of_nonzero hp
    rcases lesserTwin_cases ht with h | ⟨m, hm, h⟩
    · rw [h] at hc
      have he : Nat.count IsLesserTwinPrime 3 = 0 := by decide
      omega
    · rw [h, count_lesserTwin m hm.1] at hc
      have he : Nat.count IsTwinRank m = n - 1 := by omega
      have hq := Nat.nth_count hm
      rw [he] at hq
      rw [h, hq]
      exact pentagonal_identity m hm.1
