import OMAStatements.S_arxiv_2110_14600

open OMA.S_arxiv_2110_14600

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14600.main := by
  intro V _ σ _
  let π := Quotient.mk (orbitSetoid σ)
  have constant_on_orbits (w : invariantWeights σ) {i j : V}
      (h : (orbitSetoid σ).r i j) : w.val i = w.val j := by
    change Relation.EqvGen (fun i j => σ i = j) i j at h
    induction h with
    | rel i j h =>
      rw [← h]
      exact (w.property i).symm
    | refl i => rfl
    | symm i j _ ih => exact ih.symm
    | trans i j k _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let repeatCoordinate (w : Quotient (orbitSetoid σ) → ℤ) : invariantWeights σ :=
    ⟨fun i => w (π i), fun i => by
      have h : π i = π (σ i) := Quotient.sound (Relation.EqvGen.rel i (σ i) rfl)
      exact congrArg w h.symm⟩
  let descend (w : invariantWeights σ) : Quotient (orbitSetoid σ) → ℤ :=
    Quotient.lift w.val (fun _ _ h => constant_on_orbits w h)
  refine ⟨{ toFun := repeatCoordinate
            invFun := descend
            left_inv := ?_
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl }, fun _ _ => rfl⟩
  intro w
  funext q
  exact Quotient.inductionOn q (fun _ => rfl)
