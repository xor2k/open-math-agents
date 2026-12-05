import OMAStatements.S_mo_452231
open OMA.S_mo_452231
open CategoryTheory CategoryTheory.Limits Opposite

private theorem fullSupportOfDiagram {C J : Type} [SmallCategory C] [SmallCategory J]
    [IsFiltered J] (F : J ⥤ C)
    (hF : ∀ X : C, ∃ j : J, Nonempty (X ⟶ F.obj j)) :
    ∃ P : Cᵒᵖ ⥤ Type, IsIndObject P ∧ HasFullSupport P := by
  refine ⟨colimit (F ⋙ yoneda), ?_, ?_⟩
  · exact IsIndObject.mk
      (IndObjectPresentation.mk J F (colimit.cocone (F ⋙ yoneda)).ι
        (colimit.isColimit (F ⋙ yoneda)))
  · intro X
    obtain ⟨j, ⟨f⟩⟩ := hF X
    exact ⟨(ConcreteCategory.hom ((colimit.ι (F ⋙ yoneda) j).app (op X))) f⟩

theorem OMA.solution : type_of% @OMA.S_mo_452231.main := by
  classical
  intro C hC
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let : IsFiltered C := h
    exact fullSupportOfDiagram (𝟭 C) (fun X => ⟨X, ⟨𝟙 X⟩⟩)
  · rintro ⟨P, hP, hfull⟩ X Y
    let D := hP.presentation
    have lifts (W : C) : ∃ j : D.I, Nonempty (W ⟶ D.F.obj j) := by
      obtain ⟨x⟩ := hfull W
      let E := (evaluation Cᵒᵖ (Type)).obj (op W)
      have hc : IsColimit (E.mapCocone D.cocone) := isColimitOfPreserves E D.isColimit
      obtain ⟨j, y, _⟩ := Types.jointly_surjective_of_isColimit hc x
      exact ⟨j, ⟨y⟩⟩
    obtain ⟨i, ⟨f⟩⟩ := lifts X
    obtain ⟨j, ⟨g⟩⟩ := lifts Y
    exact ⟨D.F.obj (IsFiltered.max i j),
      ⟨f ≫ D.F.map (IsFiltered.leftToMax i j)⟩,
      ⟨g ≫ D.F.map (IsFiltered.rightToMax i j)⟩⟩
  · rintro hdir ⟨A, hA⟩
    unfold IsDirectedCat at hdir
    choose Z hZ using hdir
    let B : ℕ → C := Nat.rec (motive := fun _ => C) (A 0)
      (fun n b => Z b (A (n + 1)))
    have step (n : ℕ) : B n ⟶ B (n + 1) :=
      Classical.choice (hZ (B n) (A (n + 1))).1
    apply fullSupportOfDiagram (Functor.ofSequence step)
    intro X
    obtain ⟨n, ⟨f⟩⟩ := hA X
    refine ⟨n, ?_⟩
    rw [Functor.ofSequence_obj]
    cases n with
    | zero => exact ⟨f⟩
    | succ n => exact ⟨f ≫ Classical.choice (hZ (B n) (A (n + 1))).2⟩
