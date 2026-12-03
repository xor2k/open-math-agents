import OMAStatements.S_oeis_a205535

open OMA.S_oeis_a205535

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a205535.main) := by
  intro hmain
  have hsquare (z : ZMod 2) : IsSquare z := by
    have hlt : z.val < 2 := ZMod.val_lt z
    have hval : z.val = 0 ∨ z.val = 1 := by omega
    rw [← ZMod.natCast_zmod_val z]
    rcases hval with hzero | hone
    · rw [hzero]
      exact ⟨0, by simp⟩
    · rw [hone]
      exact ⟨1, by simp⟩
  have hnone : ¬ ∃ y : ℕ, y ≤ 2 ∧ test 2 y := by
    rintro ⟨y, _, hy⟩
    unfold test at hy
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hy.1 (hsquare _)
  have ha : a 2 = -1 := by
    simp only [a, dif_neg hnone]
  exact (hmain 2 (by decide)).mp ha Nat.prime_two
