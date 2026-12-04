import OMAStatements.S_mo_243357

open OMA.S_mo_243357

theorem OMA.solution : type_of% @OMA.S_mo_243357.main := by
  let f : ℕ → ℤ := fun k => F 1 (7 * (7 * (k : ℤ) + 1))
  have hf : StrictMono f := by
    intro a b hab
    have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
    have ha : 0 ≤ (a : ℤ) := by positivity
    have harg : 7 * (7 * (a : ℤ) + 1) < 7 * (7 * (b : ℤ) + 1) := by
      omega
    dsimp [f, F]
    gcongr
  apply (Set.infinite_range_of_injective hf.injective).mono
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨1, 7 * (7 * (k : ℤ) + 1), isCoprime_one_left, rfl⟩, ?_⟩
  refine ⟨7, 7 * (k : ℤ) + 1, ⟨-(k : ℤ), 1, by ring⟩, ?_⟩
  dsimp [f, F, G]
  ring
