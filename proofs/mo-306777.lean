import OMAStatements.S_mo_306777

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_306777

universe u

namespace EmptyTest

noncomputable section

variable {S : Scheme.{u}}

def test (S : Scheme.{u}) : Presheaf S where
  obj X := ULift.{u} (PLift (IsEmpty X.unop.obj.left))
  map f := ↾fun h => ⟨⟨⟨fun x => h.down.down.false (f.unop.hom.left x)⟩⟩⟩
  map_id _ := by ext; apply Subsingleton.elim
  map_comp _ _ := by ext; apply Subsingleton.elim

instance (X : (SmoothOver S)ᵒᵖ) : Subsingleton ((test S).obj X) := by
  unfold test
  dsimp
  infer_instance

instance (A : Presheaf S) : Subsingleton (A ⟶ test S) := by
  constructor
  intro f g
  ext X x
  apply Subsingleton.elim

lemma localTest (S : Scheme.{u}) : affineLineLocal S (test S) := by
  intro X
  constructor
  · intro f g _
    exact Subsingleton.elim _ _
  · intro f
    exact ⟨(restrictedYoneda S).map (sectionAt X.obj 0) ≫ f, Subsingleton.elim _ _⟩

lemma disjoint {X : Over S} (a b : X ⟶ base S)
    (h : a ≫ sectionAt (base S) 0 = b ≫ sectionAt (base S) 1) :
    IsEmpty X.left := by
  refine ⟨fun x => ?_⟩
  haveI : Nonempty (⊤ : X.left.Opens) := ⟨⟨x, by simp⟩⟩
  have he := congrArg (fun f : X ⟶ affineLine (base S) =>
    f.left.appTop (AffineSpace.coord (base S).left PUnit.unit)) h
  change (a.left ≫ AffineSpace.homOfVector (𝟙 (base S).left)
    (fun _ : PUnit.{u+1} => (0 : ℕ))).appTop _ =
    (b.left ≫ AffineSpace.homOfVector (𝟙 (base S).left)
    (fun _ : PUnit.{u+1} => (1 : ℕ))).appTop _ at he
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
    AffineSpace.homOfVector_appTop_coord] at he
  simp at he

end

end EmptyTest

open EmptyTest

theorem OMA.solution : type_of% @OMA.S_mo_306777.main := by
  intro S hS
  constructor
  · intro F hF
    let X : SmoothOver S := ⟨base S, by change Smooth (𝟙 S); infer_instance⟩
    have hp : Function.Bijective (fun g : (restrictedYoneda S).obj (base S) ⟶ F =>
        (restrictedYoneda S).map (projection (base S)) ≫ g) := hF X
    have hs : sectionAt (base S) 0 ≫ projection (base S) = 𝟙 _ := by
      ext1
      exact AffineSpace.homOfVector_over (𝟙 (base S).left)
        (fun _ : PUnit => (0 : ℕ))
    have hr (g : (restrictedYoneda S).obj (base S) ⟶ F) :
        endpoint S 0 ≫ (restrictedYoneda S).map (projection (base S)) ≫ g = g := by
      unfold endpoint
      rw [← Category.assoc, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id, Category.id_comp]
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun g => (restrictedYoneda S).map (projection (base S)) ≫ g, ?_, ?_⟩
    · intro g
      obtain ⟨f, rfl⟩ := hp.2 g
      exact congrArg (fun k => (restrictedYoneda S).map (projection (base S)) ≫ k) (hr f)
    · exact hr
  · intro h
    let p := endpoint S 0
    let q := endpoint S 1
    let t : pullback p q ⟶ test S :=
      { app := fun X => ↾fun x => ⟨⟨disjoint (X := X.unop.obj)
          ((pullback.fst p q).app X x) ((pullback.snd p q).app X x)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p) (g := q)) X) x)⟩⟩
        naturality := by intros; ext; apply Subsingleton.elim }
    obtain ⟨g, _⟩ := (h (test S) (localTest S)).2 t
    let X : SmoothOver S := ⟨base S, by change Smooth (𝟙 S); infer_instance⟩
    have e : ULift.{_} (PLift (IsEmpty S)) := g.app (Opposite.op X) (𝟙 (base S))
    exact e.down.down.false hS.some
