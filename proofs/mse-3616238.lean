import OMAStatements.S_mse_3616238

theorem OMA.solution : type_of% @OMA.S_mse_3616238.main := by
  intro h N
  let b : Fin 2 → ℕ := fun i => if i = 0 then 0 else 2
  have admissible : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin 2, ¬ p ∣ 1 * n + b i := by
    intro p hp
    by_cases h3 : p = 3
    · subst p
      refine ⟨2, ?_⟩
      intro i
      fin_cases i <;> norm_num [b]
    · refine ⟨1, ?_⟩
      intro i
      fin_cases i
      · change ¬ p ∣ 1
        exact fun hd => hp.ne_one (Nat.dvd_one.mp hd)
      · change ¬ p ∣ 3
        exact fun hd => h3 ((Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp hd)
  obtain ⟨n, hn, hprime⟩ :=
    h 2 (fun _ => 1) b (fun _ => Nat.zero_lt_one) admissible N
  refine ⟨n, hn, ?_, ?_⟩
  · simpa [b] using hprime (0 : Fin 2)
  · simpa [b] using hprime (1 : Fin 2)
