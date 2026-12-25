import OMAStatements.S_mo_413650

open OMA.S_mo_413650

private lemma twoRhoPairMu_eq (n r : ℕ) :
    twoRhoPairMu n r = (r : ℤ) * ((n : ℤ) - (r : ℤ)) := by
  induction r with
  | zero => simp [twoRhoPairMu]
  | succ k ih =>
    simp only [twoRhoPairMu, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_413650.main := by
  intro n r p hr
  refine ⟨twoRhoPairMu_eq n r, ?_, ?_, ?_, ?_⟩
  · rw [twoRhoPairMu_eq n r, twoRhoPairMu_eq n (n - r)]
    have hsub : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hr
    rw [hsub]
    ring
  · intro hr0 hrn
    rw [twoRhoPairMu_eq n r]
    have h1 : (0 : ℤ) < r := by exact_mod_cast hr0
    have h2 : (0 : ℤ) < (n : ℤ) - (r : ℤ) := by
      have : (r : ℤ) < n := by exact_mod_cast hrn
      linarith
    exact mul_pos h1 h2
  · rw [← pow_add, Nat.add_sub_cancel' hr]
  · intro hp hr1
    exact Nat.one_lt_pow (by omega) (by omega)
