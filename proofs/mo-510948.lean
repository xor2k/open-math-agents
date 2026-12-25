import OMAStatements.S_mo_510948

/-!
Source: https://mathoverflow.net/questions/510948
Credit: @Kay0k1

Conditional finite Adams filtration criterion for the isotropic MBP question. If the homology kernel is in filtration one of a multiplicative endomorphism filtration vanishing at N, all N-fold composites of invisible self maps vanish. Existence of this filtration is open here.
-/

open OMA.S_mo_510948

theorem OMA.solution : type_of% @OMA.S_mo_510948.main := by
  intro R S _ _ h F N one ker mul top
  constructor
  · intro l hl hk
    apply top
    rw [← hl]
    clear hl
    induction l with
    | nil => exact one
    | cons a l ih =>
      rw [List.prod_cons, List.length_cons, Nat.add_comm]
      exact mul _ _ _ _ (ker a (hk a (by simp))) (ih fun x hx => hk x (by simp [hx]))
  · intro x hx
    apply top
    suffices ∀ n : ℕ, x ^ n ∈ F n from this N
    intro n
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; exact mul n 1 _ _ ih (ker x hx)
