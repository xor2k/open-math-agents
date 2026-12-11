import OMAStatements.S_mo_263348
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_263348.main := by
  intro C D _ _ A F X e
  let η0 : yoneda.obj X ⟶ A.op ⋙ yoneda.obj (A.obj X) := yonedaEquiv.symm (𝟙 (A.obj X))
  have hη : η0.app (Opposite.op X) (𝟙 X) = 𝟙 (A.obj X) := by
    have := (yonedaEquiv (C := C) (X := X) (F := A.op ⋙ yoneda.obj (A.obj X))).apply_symm_apply (𝟙 (A.obj X))
    rw [yonedaEquiv_apply] at this
    exact this
  have key : ∀ (G : Dᵒᵖ ⥤ Type _) (φ : yoneda.obj (A.obj X) ⟶ G),
      yonedaEquiv (η0 ≫ Functor.whiskerLeft A.op φ) = yonedaEquiv φ := by
    intro G φ
    rw [yonedaEquiv_apply, yonedaEquiv_apply]
    simp only [NatTrans.comp_app_apply, Functor.whiskerLeft_app, Functor.op_obj]
    exact congrArg (φ.app (Opposite.op (A.obj X))) hη
  refine ⟨e.hom ≫ η0, fun G => ⟨?_, ?_⟩⟩
  · intro φ ψ h
    have h2 : η0 ≫ Functor.whiskerLeft A.op φ = η0 ≫ Functor.whiskerLeft A.op ψ := by
      have := congrArg (fun t => e.inv ≫ t) h
      simpa using this
    apply yonedaEquiv.injective
    rw [← key, ← key, h2]
  · intro θ
    let x : G.obj (Opposite.op (A.obj X)) := yonedaEquiv (F := A.op ⋙ G) (e.inv ≫ θ)
    refine ⟨(yonedaEquiv (C := D) (X := A.obj X) (F := G)).symm x, ?_⟩
    have h3 : η0 ≫ Functor.whiskerLeft A.op ((yonedaEquiv (C := D) (X := A.obj X) (F := G)).symm x) = e.inv ≫ θ := by
      apply yonedaEquiv.injective
      rw [key]
      simp [x]
    simp only
    rw [Category.assoc, h3]
    simp
