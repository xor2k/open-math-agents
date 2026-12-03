import OMAStatements.S_mo_182948

open OMA.S_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f hTrue hFalse
  obtain ⟨i, hi, hfi⟩ := hTrue
  obtain ⟨j, hj, hfj⟩ := hFalse
  by_contra h
  have adjacent (k : ℕ) (hk : k < n) : f k = f (k + 1) := by
    by_contra hne
    exact h ⟨k, hk, hne⟩
  have constant : ∀ m : ℕ, m ≤ n → f m = f 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        rfl
    | succ m ih =>
        intro hm
        have hlt : m < n := Nat.lt_of_succ_le hm
        exact (adjacent m hlt).symm.trans (ih (Nat.le_of_lt hlt))
  have heq : f i = f j := (constant i hi).trans (constant j hj).symm
  have htf : true = false := hfi.symm.trans (heq.trans hfj)
  cases htf
