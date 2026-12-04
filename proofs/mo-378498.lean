import OMAStatements.S_mo_378498
open OMA.S_mo_378498
open AlgebraicGeometry CategoryTheory TopologicalSpace

lemma OMA.proper_span_of_three {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (s t r : V) (hd : 4 ≤ Module.finrank k V) :
    ∃ W : Submodule k V, W < ⊤ ∧ s ∈ W ∧ t ∈ W ∧ r ∈ W := by
  classical
  let A : Finset V := {s, t, r}
  let W := Submodule.span k (A : Set V)
  have hcard : A.card ≤ 3 := calc
    A.card ≤ ({t, r} : Finset V).card + 1 := Finset.card_insert_le _ _
    _ ≤ (({r} : Finset V).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 3 := by simp
  have hdimA : Module.finrank k W ≤ A.card := by
    simpa using finrank_span_le_card (R := k) (A : Set V)
  have hdim : Module.finrank k W ≤ 3 := hdimA.trans hcard
  refine ⟨W, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · intro hW
    rw [hW, finrank_top] at hdim
    omega
  · exact ⟨Submodule.subset_span (by simp [A]), Submodule.subset_span (by simp [A]),
      Submodule.subset_span (by simp [A])⟩

theorem OMA.solution : type_of% @OMA.S_mo_378498.main := by
  intro k _ _ X _ f D _ _ _ L hfree hinter hd
  let : Module k Γ(L.sheaf, ⊤) := Module.compHom _ (constants f)
  rcases hinter with ⟨s, t, p, _, _, _, _, hpair⟩
  rcases hfree p with ⟨r, _, hr⟩
  rcases OMA.proper_span_of_three s t r hd with ⟨W, hW, hs, ht, hrW⟩
  refine ⟨W, hW, ?_⟩
  intro x
  by_cases h : x = p
  · subst x
    exact ⟨r, hrW, hr⟩
  · rcases hpair x h with hx | hx
    · exact ⟨s, hs, hx⟩
    · exact ⟨t, ht, hx⟩
