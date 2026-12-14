import OMAStatements.S_mo_417789
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_417789

namespace RelativeCompletion

variable {C : Type} [SmallCategory C]
variable {D : Type} [Category.{0} D]

abbrev J (C : Type) [SmallCategory C] := relativeCompletionEmbedding C

lemma extend [HasLimits D] (F : C ⥤ D) :
    ∃ G : (C ⥤ Type)ᵒᵖ ⥤ D, Nonempty (J C ⋙ G ≅ F) := by
  let : (J C).HasPointwiseRightKanExtension F := fun _ => by infer_instance
  have : IsIso ((J C).pointwiseRightKanExtensionCounit F) :=
    ((J C).pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isIso_hom
  exact ⟨_, ⟨asIso ((J C).pointwiseRightKanExtensionCounit F)⟩⟩

variable (X : (C ⥤ Type)ᵒᵖ)

def cone : Cone (CategoryOfElements.π X.unop ⋙ J C) where
  pt := X
  π :=
    { app := fun a => (coyonedaEquiv.symm a.2).op
      naturality := by
        intro a b f
        erw [Functor.const_obj_map, Category.id_comp]
        apply Quiver.Hom.unop_inj
        apply coyonedaEquiv.injective
        change X.unop.map (𝟙 b.1) b.2 = X.unop.map (f.val ≫ 𝟙 b.1) a.2
        erw [Category.comp_id, X.unop.map_id]
        exact f.property.symm }

def liftMap (s : Cone (CategoryOfElements.π X.unop ⋙ J C)) :
    X.unop ⟶ s.pt.unop where
  app A := ↾fun x => coyonedaEquiv (s.π.app ⟨A, x⟩).unop
  naturality := by
    intro A B f
    ext x
    let a := X.unop.elementsMk A x
    let b := X.unop.elementsMk B (X.unop.map f x)
    let g : a ⟶ b := CategoryOfElements.homMk a b f rfl
    have h := congrArg (fun k : s.pt ⟶ (J C).obj B =>
      k.unop.app B (𝟙 B)) (s.w g)
    change (s.π.app a).unop.app B (f ≫ 𝟙 B) =
      (s.π.app b).unop.app B (𝟙 B) at h
    erw [Category.comp_id] at h
    have n := NatTrans.naturality_apply (s.π.app a).unop f (𝟙 A)
    change (s.π.app a).unop.app B (𝟙 A ≫ f) = _ at n
    erw [Category.id_comp] at n
    exact h.symm.trans n

def limiting : IsLimit (cone X) where
  lift s := (liftMap X s).op
  fac s a := by
    apply Quiver.Hom.unop_inj
    apply coyonedaEquiv.injective
    change (liftMap X s).app a.1 (X.unop.map (𝟙 a.1) a.2) = _
    erw [X.unop.map_id]
    rfl
  uniq s m h := by
    apply Quiver.Hom.unop_inj
    ext A x
    let a := X.unop.elementsMk A x
    have e := congrArg (fun k : s.pt ⟶ (J C).obj A =>
      k.unop.app A (𝟙 A)) (h a)
    change m.unop.app A (X.unop.map (𝟙 A) x) = _ at e
    rw [X.unop.map_id] at e
    exact e

variable {X} {Y : (C ⥤ Type)ᵒᵖ}

lemma leg (f : X ⟶ Y) (a : Y.unop.Elements) :
    f ≫ (cone Y).π.app a =
      (cone X).π.app (X.unop.elementsMk a.1 (f.unop.app a.1 a.2)) := by
  apply Quiver.Hom.unop_inj
  apply coyonedaEquiv.injective
  change f.unop.app a.1 (Y.unop.map (𝟙 a.1) a.2) =
    X.unop.map (𝟙 a.1) (f.unop.app a.1 a.2)
  erw [Y.unop.map_id, X.unop.map_id]
  rfl

variable {G H : (C ⥤ Type)ᵒᵖ ⥤ D} [PreservesLimits G] [PreservesLimits H]
  (e : J C ⋙ G ≅ J C ⋙ H)

noncomputable def transported (X : (C ⥤ Type)ᵒᵖ) :
    IsLimit ((Cone.postcompose (Functor.isoWhiskerLeft (CategoryOfElements.π X.unop) e).hom).obj
      (G.mapCone (cone X))) :=
  (IsLimit.postcomposeHomEquiv _ _).symm (isLimitOfPreserves G (limiting X))

noncomputable def comparison (X : (C ⥤ Type)ᵒᵖ) : G.obj X ≅ H.obj X :=
  (transported e X).conePointUniqueUpToIso (isLimitOfPreserves H (limiting X))

lemma comparison_leg (X : (C ⥤ Type)ᵒᵖ) (a : X.unop.Elements) :
    (comparison e X).hom ≫ H.map ((cone X).π.app a) =
      G.map ((cone X).π.app a) ≫ e.hom.app a.1 :=
  IsLimit.conePointUniqueUpToIso_hom_comp (transported e X)
    (isLimitOfPreserves H (limiting X)) a

noncomputable def comparisonIso : G ≅ H :=
  NatIso.ofComponents (comparison e) (by
    intro X Y f
    apply (isLimitOfPreserves H (limiting Y)).hom_ext
    intro a
    change (G.map f ≫ (comparison e Y).hom) ≫ H.map ((cone Y).π.app a) =
      ((comparison e X).hom ≫ H.map f) ≫ H.map ((cone Y).π.app a)
    erw [Category.assoc, comparison_leg, ← Category.assoc, ← G.map_comp, leg,
      Category.assoc, ← H.map_comp, leg, comparison_leg]
    rfl)

end RelativeCompletion

open RelativeCompletion

theorem OMA.solution : type_of% @OMA.S_mo_417789.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C inst
    exact ⟨inferInstance, inferInstance⟩
  · intro C inst
    exact ⟨⟨Functor.FullyFaithful.ofFullyFaithful _⟩,
      preservesColimitsOfSize_rightOp _, inferInstance⟩
  · intro C inst X
    exact ⟨cone X, rfl, ⟨limiting X⟩⟩
  · intro C inst D cat lim F
    refine ⟨RelativeCompletion.extend F, ?_⟩
    intro G H hG hH e₁ e₂
    obtain ⟨i⟩ := e₁
    obtain ⟨j⟩ := e₂
    exact ⟨comparisonIso (G := G) (H := H) (i ≪≫ j.symm)⟩
