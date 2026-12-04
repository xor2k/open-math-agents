import OMAStatements.S_mo_395525

open OMA.S_mo_395525

theorem OMA.solution : type_of% @OMA.S_mo_395525.main := by
  classical
  let permLexOrder (n : ℕ) : LinearOrder (Equiv.Perm (Fin n)) :=
    LinearOrder.lift' (fun w : Equiv.Perm (Fin n) => (toLex (fun i : Fin n => w i) : Lex (Fin n → Fin n)))
      (by
        intro u v h
        apply Equiv.ext
        intro i
        exact congrFun (congrArg ofLex h) i)
  have permLexOrder_lt (n : ℕ) (u v : Equiv.Perm (Fin n)) :
      (permLexOrder n).lt u v ↔ ∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i := by
    rfl
  refine ⟨permLexOrder, permLexOrder_lt, ?_, ?_⟩
  · intro n u i j hij huv
    apply (permLexOrder_lt n _ _).2
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      have hki : k ≠ i := ne_of_lt hk
      have hkj : k ≠ j := by
        intro h
        subst k
        have hji : j.val < i.val := hk
        omega
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
    · simpa [Equiv.Perm.mul_apply] using huv
  · let u : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let v : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    refine ⟨u, v, (permLexOrder_lt 4 u v).2 ⟨0, ?_, ?_⟩, ?_⟩
    · intro j hj
      exact (Fin.not_lt_zero j hj).elim
    · decide
    · decide
