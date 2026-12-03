import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have sound :
      ∀ C, Marked D C → ∀ x, satisfiesClause C x →
        ∃ A ∈ D, satisfiesClause A x := by
    intro C h
    induction h with
    | input hC =>
        intro x hs
        exact ⟨_, hC, hs⟩
    | child i b hC hlen ih =>
        intro x hs
        apply ih x
        intro l hl
        exact hs l (List.mem_cons.mpr (Or.inr hl))
    | merge i ht hf iht ihf =>
        intro x hs
        cases hx : x i with
        | false =>
            apply ihf x
            intro l hl
            rcases List.mem_cons.mp hl with h | h
            · subst l
              exact hx
            · exact hs l h
        | true =>
            apply iht x
            intro l hl
            rcases List.mem_cons.mp hl with h | h
            · subst l
              exact hx
            · exact hs l h
  refine ⟨sound, ?_⟩
  intro hall x
  let i : Fin (n + 3) := ⟨0, by omega⟩
  let j : Fin (n + 3) := ⟨1, by omega⟩
  let k : Fin (n + 3) := ⟨2, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  have hik : i ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 2 at hv
    omega
  have hjk : j ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    change 1 = 2 at hv
    omega
  let C : Clause n := [(i, x i), (j, x j), (k, x k)]
  have hn : (C.map Prod.fst).Nodup := by
    change ([i, j, k] : List (Fin (n + 3))).Nodup
    simp [List.nodup_cons, hij, hik, hjk]
  apply sound C (hall C rfl hn) x
  intro l hl
  change l ∈ [(i, x i), (j, x j), (k, x k)] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h <;> subst l <;> rfl
