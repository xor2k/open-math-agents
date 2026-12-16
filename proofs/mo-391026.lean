import OMAStatements.S_mo_391026

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_391026
open scoped Simplicial

namespace ComponentsProof

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

private lemma retract {A B X Y : Type u} {f : A → B} {g : X → Y}
    (i : A → X) (j : B → Y) (p : X → A) (q : Y → B)
    (hi : Function.LeftInverse p i) (hj : Function.LeftInverse q j)
    (s : ∀ a, g (i a) = j (f a)) (t : ∀ x, f (p x) = q (g x))
    (h : Function.Bijective g) : Function.Bijective f := by
  constructor
  · intro a b e
    apply hi.injective
    apply h.1
    rw [s, s, e]
  · intro b
    obtain ⟨x, hx⟩ := h.2 (j b)
    exact ⟨p x, by rw [t, hx, hj b]⟩

private lemma adjInv {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    Function.LeftInverse G.mapConnectedComponents F.mapConnectedComponents ∧
    Function.LeftInverse F.mapConnectedComponents G.mapConnectedComponents := by
  constructor
  · intro x
    refine Quotient.inductionOn x (fun c => ?_)
    exact Quot.sound (Zigzag.of_inv (adj.unit.app c))
  · intro y
    refine Quotient.inductionOn y (fun d => ?_)
    exact Quot.sound (Zigzag.of_hom (adj.counit.app d))

private lemma adjCase (F : C ⥤ D) (h : HasAdjoint F) :
    Function.Bijective F.mapConnectedComponents ∧
      (HasInitial C → HasTerminal C → HasInitial D ∨ HasTerminal D) := by
  rcases h with ⟨G, ⟨a⟩⟩ | ⟨G, ⟨a⟩⟩
  · refine ⟨⟨(adjInv a).1.injective, (adjInv a).2.surjective⟩, ?_⟩
    intro hi _
    left
    refine IsInitial.hasInitial (X := F.obj (⊥_ C)) ?_
    refine IsInitial.ofUniqueHom (fun d => (a.homEquiv _ d).symm (initial.to _)) ?_
    intro d m
    apply (a.homEquiv (⊥_ C) d).injective
    exact Subsingleton.elim _ _
  · refine ⟨⟨(adjInv a).2.injective, (adjInv a).1.surjective⟩, ?_⟩
    intro _ ht
    right
    refine IsTerminal.hasTerminal (X := F.obj (⊤_ C)) ?_
    refine IsTerminal.ofUniqueHom (fun d => (a.homEquiv d _) (terminal.from _)) ?_
    intro d m
    apply (a.homEquiv d (⊤_ C)).symm.injective
    exact Subsingleton.elim _ _

private def incl (C : Type u) [SmallCategory C] :
    CategoryTheory.ConnectedComponents C → (nerve C).π₀ :=
  CategoryTheory.ConnectedComponents.liftFunctor C
    { obj := fun c => ⟨SSet.π₀.mk (X := nerve C) (ComposableArrows.mk₀ c)⟩
      map := fun f => Discrete.eqToHom (SSet.π₀.sound (nerve.edgeMk f)) }

private def proj (C : Type u) [SmallCategory C] :
    (nerve C).π₀ → CategoryTheory.ConnectedComponents C :=
  SSet.π₀.lift (fun x => CategoryTheory.ConnectedComponents.mk (nerveEquiv x))
    (fun _ _ e => Quot.sound (Zigzag.of_hom (nerve.homEquiv e)))

private lemma incNat (F : C ⥤ D) (a : CategoryTheory.ConnectedComponents C) :
    SSet.mapπ₀ (nerveMap F) (incl C a) = incl D (F.mapConnectedComponents a) := by
  refine Quotient.inductionOn a (fun c => ?_)
  exact congrArg (SSet.π₀.mk (X := nerve D)) (nerveMap_app_mk₀ F c)

private lemma homEq {X Y : SSet.{u}} {f g : X ⟶ Y} (K : SimplicialObject.Homotopy f g) :
    SSet.mapπ₀ f = SSet.mapπ₀ g := by
  funext x
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective x
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have h1 : Y.δ 1 (K.h (0 : Fin 1) v) = f.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (K.h_last_comp_δ_last 0) v
  have h0 : Y.δ 0 (K.h (0 : Fin 1) v) = g.app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (K.h_zero_comp_δ_zero 0) v
  rw [← h1, ← h0]
  exact SSet.π₀.sound (SSet.Edge.mk' (X := Y) (K.h (0 : Fin 1) v))

private lemma inv {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : DirectHomotopy (f ≫ g) (𝟙 X)) :
    Function.LeftInverse (SSet.mapπ₀ g) (SSet.mapπ₀ f) := by
  intro x
  have e : SSet.mapπ₀ (f ≫ g) = SSet.mapπ₀ (𝟙 X) :=
    h.elim (fun a => homEq a.some.toSimplicialObjectHomotopy) (fun a => (homEq a.some.toSimplicialObjectHomotopy).symm)
  rw [← SSet.mapπ₀_comp_apply, e, SSet.mapπ₀_id_apply]

private lemma simCase (F : C ⥤ D) (h : HasHomotopyInverse (nerveMap F)) :
    Function.Bijective F.mapConnectedComponents := by
  obtain ⟨g, a, b⟩ := h
  refine retract (incl C) (incl D) (proj C) (proj D) ?_ ?_ (incNat F) ?_
    ⟨(inv a).injective, (inv b).surjective⟩
  · intro x
    exact Quotient.inductionOn x (fun c => rfl)
  · intro x
    exact Quotient.inductionOn x (fun c => rfl)
  · intro x
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective x
    rfl

private abbrev CC (C : Type u) [SmallCategory C] := CategoryTheory.ConnectedComponents C

private def space (C : Type u) [SmallCategory C] : TopCat.{u} :=
  @TopCat.of (CC C) ⊥

private noncomputable def label (C : Type u) [SmallCategory C] :
    nerve C ⟶ TopCat.toSSet.obj (space C) where
  app n := ↾fun σ => (TopCat.toSSetObjEquiv (space C) n).symm
    (ContinuousMap.const _ (show space C from CategoryTheory.ConnectedComponents.mk
      ((show ComposableArrows C n.unop.len from σ).obj 0)))
  naturality m n φ := by
    ext σ
    let s : ComposableArrows C m.unop.len := σ
    have e : CategoryTheory.ConnectedComponents.mk (s.obj (φ.unop.toOrderHom 0)) =
        CategoryTheory.ConnectedComponents.mk (s.obj 0) :=
      Quot.sound (Zigzag.of_inv (s.map (homOfLE (Fin.zero_le _))))
    apply (TopCat.toSSetObjEquiv (space C) n).injective
    ext t
    exact e

private noncomputable def readLabel (C : Type u) [SmallCategory C] :
    SSet.toTop.obj (nerve C) ⟶ space C :=
  (sSetTopAdj.homEquiv _ _).symm (label C)

private lemma unitLabel (C : Type u) [SmallCategory C] :
    sSetTopAdj.unit.app (nerve C) ≫ TopCat.toSSet.map (readLabel C) = label C := by
  have h := (sSetTopAdj.homEquiv _ _).apply_symm_apply (label C)
  rw [Adjunction.homEquiv_unit] at h
  exact h

private noncomputable def back (C : Type u) [SmallCategory C] :
    ZerothHomotopy (SSet.toTop.obj (nerve C)) → CC C :=
  ZerothHomotopy.lift (fun x => readLabel C x) (by
    intro x y p
    have : DiscreteTopology (space C) := ⟨rfl⟩
    have e := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
      ((readLabel C).hom.continuous.comp p.continuous) (x := 0) (y := 1)
    simp only [Function.comp_apply, p.source, p.target] at e
    exact e)

private noncomputable def front (C : Type u) [SmallCategory C] :
    CC C → ZerothHomotopy (SSet.toTop.obj (nerve C)) :=
  fun x => TopCat.zerothHomotopyEquiv.symm
    (SSet.mapπ₀ (sSetTopAdj.unit.app (nerve C)) (incl C x))

private lemma sectionLabel (C : Type u) [SmallCategory C] :
    Function.LeftInverse (back C) (front C) := by
  intro x
  refine Quotient.inductionOn x (fun c => ?_)
  exact congrArg (fun v => TopCat.toSSetObj₀Equiv (X := space C) v)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unitLabel C) (op ⦋0⦌))
      (ComposableArrows.mk₀ c))

private lemma frontNat (F : C ⥤ D) (x : CC C) :
    pathComponentMap (SSet.toTop.map (nerveMap F)) (front C x) =
      front D (F.mapConnectedComponents x) := by
  unfold front
  rw [← incNat, ← SSet.mapπ₀_comp_apply, ← sSetTopAdj.unit_naturality (nerveMap F),
    SSet.mapπ₀_comp_apply]
  generalize SSet.mapπ₀ (sSetTopAdj.unit.app (nerve C)) (incl C x) = z
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective z
  rfl

private lemma backNat (F : C ⥤ D) (x : ZerothHomotopy (SSet.toTop.obj (nerve C))) :
    F.mapConnectedComponents (back C x) =
      back D (pathComponentMap (SSet.toTop.map (nerveMap F)) x) := by
  let _ : TopologicalSpace (CC C) := ⊥
  let _ : TopologicalSpace (CC D) := ⊥
  have : DiscreteTopology (CC C) := ⟨rfl⟩
  let k : space C ⟶ space D := TopCat.ofHom
    (show ContinuousMap (CC C) (CC D) from
      ⟨F.mapConnectedComponents, continuous_of_discreteTopology⟩)
  have e : readLabel C ≫ k = SSet.toTop.map (nerveMap F) ≫ readLabel D := by
    apply (sSetTopAdj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      Functor.map_comp, ← Category.assoc, unitLabel, ← Category.assoc,
      sSetTopAdj.unit_naturality (nerveMap F), Category.assoc, unitLabel]
    ext n σ
    apply (TopCat.toSSetObjEquiv (space D) n).injective
    ext t
    rfl
  revert x
  exact fun x => Quotient.inductionOn x (fun p => ConcreteCategory.congr_hom e p)

end ComponentsProof

open ComponentsProof

theorem OMA.solution : type_of% @OMA.S_mo_391026.main := by
  intro C D _ _ F
  refine ⟨adjCase F, simCase F, fun h => ?_⟩
  exact retract (front C) (front D) (back C) (back D)
    (sectionLabel C) (sectionLabel D) (frontNat F) (backNat F) h.1
