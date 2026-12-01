import OMAStatements.S_mo_263348

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  let η : yoneda.obj X ⟶ A.op ⋙ yoneda.obj (A.obj X) :=
    yonedaEquiv.symm (𝟙 (A.obj X))
  refine ⟨e.hom ≫ η, fun G => ?_⟩
  have evaluate (φ : yoneda.obj (A.obj X) ⟶ G) :
      yonedaEquiv (η ≫ Functor.whiskerLeft A.op φ) = yonedaEquiv φ := by
    rw [yonedaEquiv_comp]
    dsimp only [η]
    rw [Equiv.apply_symm_apply]
    rfl
  constructor
  · intro φ ψ h
    apply yonedaEquiv.injective
    rw [← evaluate φ, ← evaluate ψ]
    apply congrArg yonedaEquiv
    simpa [Category.assoc] using congrArg (fun t => e.inv ≫ t) h
  · intro α
    let φ : yoneda.obj (A.obj X) ⟶ G :=
      yonedaEquiv.symm (yonedaEquiv (F := A.op ⋙ G) (e.inv ≫ α))
    refine ⟨φ, ?_⟩
    have h : η ≫ Functor.whiskerLeft A.op φ = e.inv ≫ α := by
      apply yonedaEquiv.injective
      rw [evaluate]
      exact Equiv.apply_symm_apply _ _
    simp [Category.assoc, h]
