import OMAStatements.S_mo_489579

open CategoryTheory

namespace OMA.S_mo_489579

private lemma softenedMap_spec {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C)
    {X Y : C} (f : X ⟶ Y) :
    softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
      softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f :=
  Classical.choose_spec
    (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
      (unitFac M F X).hi (unitFac M F Y).hp
      (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
          ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists

private lemma softenedUnit_eq_map_unit {C : Type} [Category.{0} C]
    (M : CategoryTheory.Monad C) (F : OrthogonalFactorizationSystem C)
    (h : (∀ X : C, IsIso ((softenedUnit M F).app ((softenedFunctor M F).obj X))) ∨
         (∀ X : C, IsIso ((softenedFunctor M F).map ((softenedUnit M F).app X))))
    (X : C) :
    (softenedUnit M F).app ((softenedFunctor M F).obj X) =
      (softenedFunctor M F).map ((softenedUnit M F).app X) := by
  let l : ∀ Z : C, Z ⟶ softenedObj M F Z := softenedUnitApp M F
  let r : ∀ Z : C, softenedObj M F Z ⟶ M.obj Z := softenedRightApp M F
  let rTilde : M.obj (softenedObj M F X) ⟶ M.obj X := M.map (r X) ≫ M.μ.app X
  have hrTilde_eta : M.η.app (softenedObj M F X) ≫ rTilde = r X := by
    dsimp [rTilde]
    rw [← Category.assoc, ← M.η.naturality (r X), Category.assoc]
    dsimp
    rw [M.left_unit]
    exact Category.comp_id (r X)
  have hrTilde_map : M.map (l X) ≫ rTilde = 𝟙 (M.obj X) := by
    dsimp [rTilde, l, r]
    rw [← Category.assoc, ← M.map_comp, (unitFac M F X).fac]
    exact M.right_unit X
  have hl_nat : l X ≫ l (softenedObj M F X) = l X ≫ softenedMap M F (l X) :=
    (softenedMap_spec M F (l X)).1.symm
  have hl_right : l (softenedObj M F X) ≫ r (softenedObj M F X) ≫ rTilde = r X := by
    rw [← Category.assoc, (unitFac M F (softenedObj M F X)).fac]
    exact hrTilde_eta
  have hmap_right : softenedMap M F (l X) ≫ r (softenedObj M F X) ≫ rTilde = r X := by
    rw [← Category.assoc, (softenedMap_spec M F (l X)).2, Category.assoc, hrTilde_map,
      Category.comp_id]
  have huniq := F.uniqueLift (l X) (r X) (unitFac M F X).hi (unitFac M F X).hp
    (l X) (r X) rfl
  have hid : l X ≫ 𝟙 (softenedObj M F X) = l X ∧ 𝟙 (softenedObj M F X) ≫ r X = r X := by
    simp
  rcases h with h1 | h2
  · have : IsIso (l (softenedObj M F X)) := h1 X
    let e : softenedObj M F X ⟶ softenedObj M F X :=
      softenedMap M F (l X) ≫ inv (l (softenedObj M F X))
    have he : l X ≫ e = l X ∧ e ≫ r X = r X := by
      refine ⟨?_, ?_⟩
      · dsimp [e]
        rw [← Category.assoc, ← hl_nat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      · dsimp [e]
        calc (softenedMap M F (l X) ≫ inv (l (softenedObj M F X))) ≫ r X
            = (softenedMap M F (l X) ≫ inv (l (softenedObj M F X))) ≫
                (l (softenedObj M F X) ≫ r (softenedObj M F X) ≫ rTilde) := by
              rw [hl_right]
          _ = softenedMap M F (l X) ≫ (inv (l (softenedObj M F X)) ≫
                l (softenedObj M F X)) ≫ r (softenedObj M F X) ≫ rTilde := by
              simp only [Category.assoc]
          _ = softenedMap M F (l X) ≫ r (softenedObj M F X) ≫ rTilde := by
              rw [IsIso.inv_hom_id, Category.id_comp]
          _ = r X := hmap_right
    have he_id : e = 𝟙 (softenedObj M F X) := huniq.unique he hid
    have hcomp : softenedMap M F (l X) = l (softenedObj M F X) := by
      have := congrArg (· ≫ l (softenedObj M F X)) he_id
      simpa [e, Category.assoc] using this
    exact hcomp.symm
  · have : IsIso (softenedMap M F (l X)) := h2 X
    let e : softenedObj M F X ⟶ softenedObj M F X :=
      l (softenedObj M F X) ≫ inv (softenedMap M F (l X))
    have he : l X ≫ e = l X ∧ e ≫ r X = r X := by
      refine ⟨?_, ?_⟩
      · dsimp [e]
        rw [← Category.assoc, hl_nat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      · dsimp [e]
        calc (l (softenedObj M F X) ≫ inv (softenedMap M F (l X))) ≫ r X
            = (l (softenedObj M F X) ≫ inv (softenedMap M F (l X))) ≫
                (softenedMap M F (l X) ≫ r (softenedObj M F X) ≫ rTilde) := by
              rw [hmap_right]
          _ = l (softenedObj M F X) ≫ (inv (softenedMap M F (l X)) ≫
                softenedMap M F (l X)) ≫ r (softenedObj M F X) ≫ rTilde := by
              simp only [Category.assoc]
          _ = l (softenedObj M F X) ≫ r (softenedObj M F X) ≫ rTilde := by
              rw [IsIso.inv_hom_id, Category.id_comp]
          _ = r X := hl_right
    have he_id : e = 𝟙 (softenedObj M F X) := huniq.unique he hid
    have hcomp : l (softenedObj M F X) = softenedMap M F (l X) := by
      have := congrArg (· ≫ softenedMap M F (l X)) he_id
      simpa [e, Category.assoc] using this
    exact hcomp

end OMA.S_mo_489579

theorem OMA.solution : type_of% @OMA.S_mo_489579.main := by
  intro C _ M F _ h
  let T := OMA.S_mo_489579.softenedFunctor M F
  let η := OMA.S_mo_489579.softenedUnit M F
  have heq : ∀ X : C, η.app (T.obj X) = T.map (η.app X) :=
    OMA.S_mo_489579.softenedUnit_eq_map_unit M F h
  have hiso : ∀ X : C, IsIso (η.app (T.obj X)) := by
    intro X
    rcases h with h1 | h2
    · exact h1 X
    · rw [heq X]
      exact h2 X
  refine ⟨{
    μ := {
      app := fun X => inv (η.app (T.obj X))
      naturality := fun {X Y} f => by
        dsimp
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (η.naturality (T.map f)).symm
    }
    assoc := fun X => by
      dsimp
      have := hiso (T.obj X)
      rw [← cancel_epi (η.app (T.obj (T.obj X)))]
      calc η.app (T.obj (T.obj X)) ≫ T.map (inv (η.app (T.obj X))) ≫ inv (η.app (T.obj X))
          = (η.app (T.obj (T.obj X)) ≫ T.map (inv (η.app (T.obj X)))) ≫ inv (η.app (T.obj X)) := by
            rw [Category.assoc]
        _ = (inv (η.app (T.obj X)) ≫ η.app (T.obj X)) ≫ inv (η.app (T.obj X)) := by
            rw [← η.naturality (inv (η.app (T.obj X)))]
            simp
            rfl
        _ = 𝟙 (T.obj (T.obj X)) ≫ inv (η.app (T.obj X)) := by
            rw [IsIso.inv_hom_id]
        _ = (η.app (T.obj (T.obj X)) ≫ inv (η.app (T.obj (T.obj X)))) ≫ inv (η.app (T.obj X)) := by
            simp
        _ = η.app (T.obj (T.obj X)) ≫ inv (η.app (T.obj (T.obj X))) ≫ inv (η.app (T.obj X)) := by
            rw [Category.assoc]
    left_unit := fun X => by
      dsimp
      exact IsIso.hom_inv_id (η.app (T.obj X))
    right_unit := fun X => by
      dsimp
      rw [← heq X]
      exact IsIso.hom_inv_id (η.app (T.obj X))
    idempotent := fun X => by
      dsimp
      infer_instance
  }⟩
