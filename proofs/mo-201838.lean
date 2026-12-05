import OMAStatements.S_mo_201838

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_201838 OMA.S_mo_201838.Vertex

-- Every nonempty path into P would have to end with an edge into P.
private theorem noPathToP (path : Quiver.Path C P) : False := by
  cases path with
  | @cons v _ _ edge =>
    have h : ((v = P ∨ v = C) ∧ (P = A ∨ P = B)) ∨ (v ≠ T ∧ P = T) :=
      PLift.down edge
    simp at h

theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨h⟩
  let F := CategoryTheory.Quotient.functor r
  let ca : Quiver.Path C A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
  let cb : Quiver.Path C B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  have lift : F.obj C ⟶ F.obj P := h.lift (BinaryFan.mk (F.map ca) (F.map cb))
  obtain ⟨path, _⟩ := F.map_surjective lift
  exact noPathToP path
