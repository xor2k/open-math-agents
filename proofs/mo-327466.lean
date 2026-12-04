import OMAStatements.S_mo_327466

open OMA.S_mo_327466

theorem OMA.solution : type_of% @OMA.S_mo_327466.main := by
  constructor
  · intro A G R a
    constructor
    · rintro ⟨t⟩ C hG hC
      induction t with
      | ax ha => exact hG ha
      | step hr ts ih => exact hC _ _ _ hr ih
    · intro h
      let C : Set A := {b | Nonempty (ProofTree G R b)}
      have hG : G ⊆ C := by
        intro b hb
        exact ⟨ProofTree.ax hb⟩
      have hC : ∀ n p b, R n p b → (∀ i, p i ∈ C) → b ∈ C := by
        intro n p b hr hp
        classical
        exact ⟨ProofTree.step hr (fun i => Classical.choice (hp i))⟩
      exact h C hG hC
  · intro A G Op arity act a
    constructor
    · rintro ⟨e, rfl⟩
      induction e with
      | primitive b =>
        exact ⟨ProofTree.ax b.property⟩
      | apply o e ih =>
        classical
        exact ⟨ProofTree.step (OperationRule.intro o (fun i => (e i).value act))
          (fun i => Classical.choice (ih i))⟩
    · rintro ⟨t⟩
      induction t with
      | ax ha =>
        exact ⟨DefExpr.primitive ⟨_, ha⟩, rfl⟩
      | step hr ts ih =>
        cases hr with
        | intro o p =>
          classical
          choose e he using ih
          refine ⟨DefExpr.apply o e, ?_⟩
          simpa only [DefExpr.value] using congrArg (act o) (funext he)
