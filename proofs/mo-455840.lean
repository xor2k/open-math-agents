import OMAStatements.S_mo_455840

open OMA.S_mo_455840 (sub)

private def badFour (a b c d : Fin 4) : Prop :=
  (a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1)

private lemma distinct_image_letters : ∀ x : Fin 4, sub x 0 ≠ sub x 1 := by
  decide

private lemma no_constant_triple {u : ℕ → Fin 4}
    (even : ∀ n, u (2 * n) = sub (u n) 0)
    (odd : ∀ n, u (2 * n + 1) = sub (u n) 1)
    (n : ℕ) (h₀ : u n = u (n + 1)) (h₁ : u (n + 1) = u (n + 2)) : False := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [show n = 2 * (n / 2) by omega, even, odd] at h₀
    exact distinct_image_letters _ h₀
  · rw [show n + 1 = 2 * (n / 2 + 1) by omega,
      show n + 2 = 2 * (n / 2 + 1) + 1 by omega, even, odd] at h₁
    exact distinct_image_letters _ h₁

private lemma badFour_even : ∀ x c d : Fin 4, ¬ badFour (sub x 0) (sub x 1) c d := by
  unfold badFour
  decide

private lemma badFour_odd : ∀ x y z : Fin 4,
    badFour (sub x 1) (sub y 0) (sub y 1) (sub z 0) → x = y ∧ y = z := by
  unfold badFour
  decide

/-- An occurrence of `adad` or `cbcb` would desubstitute to three identical letters. -/
private lemma no_badFour {u : ℕ → Fin 4}
    (even : ∀ n, u (2 * n) = sub (u n) 0)
    (odd : ∀ n, u (2 * n + 1) = sub (u n) 1)
    (n : ℕ) : ¬ badFour (u n) (u (n + 1)) (u (n + 2)) (u (n + 3)) := by
  intro h
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have first : u n = sub (u (n / 2)) 0 := by
      conv_lhs => rw [show n = 2 * (n / 2) by omega, even]
    have second : u (n + 1) = sub (u (n / 2)) 1 := by
      rw [← odd, show n + 1 = 2 * (n / 2) + 1 by omega]
    rw [first, second] at h
    exact badFour_even _ _ _ h
  · let k := n / 2
    rw [show n + 1 = 2 * (k + 1) by dsimp [k]; omega,
      show n + 2 = 2 * (k + 1) + 1 by dsimp [k]; omega,
      show n + 3 = 2 * (k + 2) by dsimp [k]; omega,
      show n = 2 * k + 1 by dsimp [k]; omega, odd, even, odd, even] at h
    exact no_constant_triple even odd k (badFour_odd _ _ _ h).1 (badFour_odd _ _ _ h).2

private def crossNext : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- A boundary that can also be read as a block forces the next preimage letter. -/
private lemma cross_next : ∀ x y z : Fin 4,
    sub x 1 = sub z 0 → sub y 0 = sub z 1 → y = crossNext x := by
  decide

private lemma cross_next_twice : ∀ x : Fin 4, crossNext (crossNext x) = x := by
  decide

private lemma badFour_or_shift : ∀ x : Fin 4,
    badFour x (crossNext x) x (crossNext x) ∨
      badFour (crossNext x) x (crossNext x) x := by
  unfold badFour
  decide

private lemma opposite_starts {u : ℕ → Fin 4}
    (even : ∀ n, u (2 * n) = sub (u n) 0)
    (odd : ∀ n, u (2 * n + 1) = sub (u n) 1)
    (p q : ℕ) (window : ∀ m < 8, u (2 * p + m) = u (2 * q + 1 + m)) : False := by
  have step (r : ℕ) (hr : r < 4) : u (q + (r + 1)) = crossNext (u (q + r)) := by
    apply cross_next (z := u (p + r))
    · have h := window (2 * r) (by omega)
      rw [show 2 * p + 2 * r = 2 * (p + r) by omega,
        show 2 * q + 1 + 2 * r = 2 * (q + r) + 1 by omega, even, odd] at h
      exact h.symm
    · have h := window (2 * r + 1) (by omega)
      rw [show 2 * p + (2 * r + 1) = 2 * (p + r) + 1 by omega,
        show 2 * q + 1 + (2 * r + 1) = 2 * (q + (r + 1)) by omega, odd, even] at h
      exact h.symm
  have h₁ : u (q + 1) = crossNext (u q) := by simpa using step 0 (by decide)
  have h₂ : u (q + 2) = u q := by
    rw [step 1 (by decide), h₁, cross_next_twice]
  have h₃ : u (q + 3) = crossNext (u q) := by rw [step 2 (by decide), h₂]
  have h₄ : u (q + 4) = u q := by rw [step 3 (by decide), h₃, cross_next_twice]
  rcases badFour_or_shift (u q) with h | h
  · apply no_badFour even odd q
    rwa [h₁, h₂, h₃]
  · apply no_badFour even odd (q + 1)
    rw [show q + 1 + 1 = q + 2 by omega, show q + 1 + 2 = q + 3 by omega,
      show q + 1 + 3 = q + 4 by omega, h₁, h₂, h₃, h₄]
    exact h

private lemma column_injective : ∀ c : Fin 2, Function.Injective (fun x => sub x c) := by
  unfold Function.Injective
  decide

theorem OMA.solution : type_of% @OMA.S_mo_455840.main := by
  intro u even odd i j window
  have parity : i % 2 = j % 2 := by
    by_contra h
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · apply opposite_starts even odd (i / 2) (j / 2)
      simpa only [show 2 * (i / 2) = i by omega, show 2 * (j / 2) + 1 = j by omega]
        using window
    · apply opposite_starts even odd (j / 2) (i / 2)
      intro m hm
      simpa only [show 2 * (j / 2) = j by omega, show 2 * (i / 2) + 1 = i by omega]
        using (window m hm).symm
  refine ⟨parity, ?_⟩
  have first : u i = u j := by simpa only [Nat.add_zero] using window 0 (by decide)
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · apply column_injective 0
    change sub _ 0 = sub _ 0
    rw [← even, ← even, show 2 * (i / 2) = i by omega, show 2 * (j / 2) = j by omega]
    exact first
  · apply column_injective 1
    change sub _ 1 = sub _ 1
    rw [← odd, ← odd, show 2 * (i / 2) + 1 = i by omega, show 2 * (j / 2) + 1 = j by omega]
    exact first
