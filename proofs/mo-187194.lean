import OMAStatements.S_mo_187194

open OMA.S_mo_187194

-- adapted from `ext_e` in proofs/mo-10356.lean
private theorem end_eq_of_single_one {ι R : Type} [Semiring R]
    {f g : Module.End R (ι →₀ R)}
    (h : ∀ i : ι, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.basisSingleOne.ext
  simpa only [Finsupp.coe_basisSingleOne] using h

private theorem rowAction_single_one {ι R : Type} [Semiring R]
    (M : RowFinite ι R) (i : ι) : rowAction M (Finsupp.single i 1) = M i := by
  simp [rowAction]

theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro M N h
    funext i
    simpa only [rowAction_single_one] using LinearMap.congr_fun h (Finsupp.single i 1)
  · intro f
    refine ⟨fun i => f (Finsupp.single i 1), end_eq_of_single_one ?_⟩
    intro i
    exact rowAction_single_one _ i
  · intro M N
    apply end_eq_of_single_one
    intro i
    simp only [rowAction_single_one, LinearMap.add_apply, Pi.add_apply]
  · intro M N
    apply end_eq_of_single_one
    intro i
    simp only [rowAction_single_one, LinearMap.comp_apply, rowProduct]
  · apply end_eq_of_single_one
    intro i
    simp only [rowAction_single_one, LinearMap.id_apply]
