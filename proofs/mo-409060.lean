import OMAStatements.S_mo_409060

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

universe u

namespace OMA

private abbrev Singleton : Type u := 𝟙_ (Type u)

private def point {X : Type u} (x : X) : Singleton.{u} ⟶ X :=
  TypeCat.ofHom (fun _ => x)

private def value {X : Type u} (p : Singleton.{u} ⟶ X) : X :=
  p PUnit.unit

private theorem point_value {X : Type u} (p : Singleton.{u} ⟶ X) :
    point (value p) = p := by
  apply TypeCat.homEquiv.injective
  funext t
  cases t
  rfl

private def pointEquiv (X : Type u) : (Singleton ⟶ X) ≃ X where
  toFun := value
  invFun := point
  left_inv := point_value
  right_inv := fun _ => rfl

/-- Evaluate the group-valued Yoneda functor at the singleton. -/
private def points : Grp (Type u) ⥤ GrpCat.{u} :=
  yonedaGrp ⋙ (evaluation _ _).obj (op Singleton.{u})

private def pointPreimage {G H : Grp (Type u)} (f : points.obj G ⟶ points.obj H) :
    G ⟶ H :=
  Grp.homMk'' (TypeCat.ofHom (fun x => value (f (point x))))
    (by
      apply TypeCat.homEquiv.injective
      funext t
      cases t
      exact congrArg value f.hom.map_one)
    (by
      apply TypeCat.homEquiv.injective
      funext p
      exact congrArg value (f.hom.map_mul (point p.1) (point p.2)))

private def pointsFullyFaithful : (points.{u}).FullyFaithful where
  preimage := pointPreimage
  map_preimage := by
    intro G H f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro p
    change p ≫ TypeCat.ofHom (fun x => value (f (point x))) = f p
    apply TypeCat.homEquiv.injective
    funext t
    cases t
    change value (f (point (value p))) = value (f p)
    exact congrArg (fun q : Singleton ⟶ G.X => value (f q)) (point_value p)
  preimage_map := by
    intro G H f
    apply Grp.hom_ext
    apply TypeCat.homEquiv.injective
    funext x
    rfl

private def internalize (G : GrpCat.{u}) : Grp (Type u) where
  X := G
  grp :=
    { one := TypeCat.ofHom (fun _ => 1)
      mul := TypeCat.ofHom (fun p : G × G => p.1 * p.2)
      inv := TypeCat.ofHom (fun x : G => x⁻¹)
      one_mul := by
        apply TypeCat.homEquiv.injective
        funext p
        exact one_mul p.2
      mul_one := by
        apply TypeCat.homEquiv.injective
        funext p
        exact mul_one p.1
      mul_assoc := by
        apply TypeCat.homEquiv.injective
        funext p
        exact mul_assoc p.1.1 p.1.2 p.2
      left_inv := by
        apply TypeCat.homEquiv.injective
        funext x
        exact inv_mul_cancel x
      right_inv := by
        apply TypeCat.homEquiv.injective
        funext x
        exact mul_inv_cancel x }

private def pointsOfInternalize (G : GrpCat.{u}) : points.obj (internalize G) ≅ G :=
  MulEquiv.toGrpIso
    { toEquiv := pointEquiv G
      map_mul' := fun _ _ => rfl }

private def forgetPoints : points ⋙ forget GrpCat.{u} ≅ Grp.forget (Type u) :=
  NatIso.ofComponents (fun G => (pointEquiv G.X).toIso) (by intros; rfl)

private noncomputable def pointsEquivalence : Grp (Type u) ≌ GrpCat.{u} := by
  let : (points.{u}).IsEquivalence :=
    { full := pointsFullyFaithful.full
      faithful := pointsFullyFaithful.faithful
      essSurj := ⟨fun G => ⟨internalize G, ⟨pointsOfInternalize G⟩⟩⟩ }
  exact points.asEquivalence

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_409060.main :=
  ⟨pointsEquivalence, forgetPoints⟩
