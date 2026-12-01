import OMAStatements.S_mo_335008

open OMA.S_mo_335008

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  let D : Diagram :=
    { stage := fun i => {b | b = false ∨ (0 : Fin 2) < (ofLex i).1}
      pointed := fun _ => Or.inl rfl
      inclusion := by
        intro i j hij b hb
        rcases hb with hb | hb
        · exact Or.inl hb
        · exact Or.inr (hb.trans_le (Prod.Lex.monotone_fst i j hij))
      factorsAtSuccessor := fun _ _ hb => hb }
  refine ⟨D, ?_⟩
  -- The second block introduces a vertex with label `true`.
  let later : Vertex D := ⟨toLex (1, 0), ⟨true, Or.inr (by decide)⟩⟩
  intro surjective
  obtain ⟨x, hx⟩ := surjective (Quot.mk (Transition D) later)
  let label : Quot (Transition D) → Bool :=
    Quot.lift (fun v : Vertex D => v.2.val) (fun _ _ h => h.2)
  have heq := congrArg label hx
  change x.val = true at heq
  have hfalse : x.val = false := by
    simpa [D, first] using x.property
  exact Bool.false_ne_true (hfalse.symm.trans heq)
