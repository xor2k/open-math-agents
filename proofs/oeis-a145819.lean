import OMAStatements.S_oeis_a145819

open OMA.S_oeis_a145819

private lemma splitBaseFour (t : ℕ) :
    ∃ a b : ℕ, BinaryBaseFour a ∧ BinaryBaseFour b ∧ t = a + 2 * b := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 0
    · subst t
      exact ⟨0, 0, BinaryBaseFour.zero, BinaryBaseFour.zero, rfl⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := ih (t / 4) (by omega)
      have hr : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · exact ⟨4 * a, 4 * b, ha.appendZero, hb.appendZero, by omega⟩
      · exact ⟨4 * a + 1, 4 * b, ha.appendOne, hb.appendZero, by omega⟩
      · exact ⟨4 * a, 4 * b + 1, ha.appendZero, hb.appendOne, by omega⟩
      · exact ⟨4 * a + 1, 4 * b + 1, ha.appendOne, hb.appendOne, by omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a145819.main) := by
  classical
  intro h
  have hcount (x : ℕ) (hx : 1 ≤ x) :
      catalogCount x = countTo withoutRepetition x + 1 := by
    simp [catalogCount, countTo, hx]
  obtain ⟨n, hn, he, hnone⟩ := h withoutRepetition
    (fun x hx => by rw [hcount x hx]; omega)
    ⟨1, fun x hx => by rw [hcount x hx]; omega⟩
  obtain ⟨k, hk⟩ := he
  obtain ⟨a, b, ha, hb, hab⟩ := splitBaseFour (k - 1)
  have hsa : support (1 + 2 * a) := Or.inl ⟨a, ha, rfl⟩
  have hsb : support (1 + 4 * b) := Or.inr ⟨b, hb, rfl⟩
  exact hnone ⟨1 + 2 * a, 1 + 4 * b, by omega, by omega,
    by simp [withoutRepetition, hsa], by simp [withoutRepetition, hsb], by omega⟩
