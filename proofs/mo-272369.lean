import OMAStatements.S_mo_272369

open OMA.S_mo_272369

/-- Inverting a permutation reverses its displacement at each corresponding pair of indices. -/
theorem OMA.solution : type_of% @OMA.S_mo_272369.main := by
  intro n k
  let e := finCongr (Nat.add_comm n k)
  refine Finset.card_equiv
    ((Equiv.symmEquiv (Fin (n + k)) (Fin (n + k))).trans e.permCongr) ?_
  intro π
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
  constructor
  · intro h j
    have bounds := h (π.symm (e.symm j))
    rw [π.apply_symm_apply] at bounds
    simp only [Equiv.permCongr_apply]
    change -(n : ℤ) ≤ ((π.symm (e.symm j) : ℕ) : ℤ) - ((e.symm j : ℕ) : ℤ) ∧
      ((π.symm (e.symm j) : ℕ) : ℤ) - ((e.symm j : ℕ) : ℤ) ≤ (k : ℤ)
    omega
  · intro h j
    have bounds := h (e (π j))
    simp only [Equiv.permCongr_apply, Equiv.symmEquiv, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply] at bounds
    change -(n : ℤ) ≤ ((j : ℕ) : ℤ) - ((π j : ℕ) : ℤ) ∧
      ((j : ℕ) : ℤ) - ((π j : ℕ) : ℤ) ≤ (k : ℤ) at bounds
    omega
