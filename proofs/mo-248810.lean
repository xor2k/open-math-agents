import OMAStatements.S_mo_248810
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace OMA.Mo248810

/-- The product of any two nonunit objects is `t`. -/
private inductive Obj
  | unit | x | y | t

private def product : Obj → Obj → Obj
  | .unit, b => b
  | a, .unit => a
  | _, _ => .t

private theorem product_unit (a : Obj) : product a .unit = a := by
  cases a <;> rfl

private theorem product_assoc (a b c : Obj) :
    product (product a b) c = product a (product b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem product_comm (a b : Obj) : product a b = product b a := by
  cases a <;> cases b <;> rfl

/-- There are no arrows between distinct objects, and each endomorphism group is cyclic
of order two. -/
private structure Arrow (a b : Obj) where
  eq : a = b
  label : Bool

private theorem Arrow.label_injective {a b : Obj} {f g : Arrow a b}
    (h : f.label = g.label) : f = g := by
  cases f
  cases g
  cases h
  rfl

private instance : SmallCategory Obj where
  Hom := Arrow
  id _ := ⟨rfl, false⟩
  comp f g := ⟨f.eq.trans g.eq, f.label ^^ g.label⟩
  id_comp _ := Arrow.label_injective (by simp)
  comp_id _ := Arrow.label_injective (by simp)
  assoc _ _ _ := Arrow.label_injective (by exact Bool.xor_assoc ..)

@[simp] private theorem id_label (a : Obj) : (𝟙 a : Arrow a a).label = false := rfl

@[simp] private theorem comp_label {a b c : Obj} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g : Arrow a c).label = (f.label ^^ g.label) := rfl

private def labelIso {a b : Obj} (h : a = b) (label : Bool) : a ≅ b where
  hom := (⟨h, label⟩ : Arrow a b)
  inv := (⟨h.symm, label⟩ : Arrow b a)
  hom_inv_id := Arrow.label_injective (by change (label ^^ label) = false; simp)
  inv_hom_id := Arrow.label_injective (by change (label ^^ label) = false; simp)

/-- Tensoring by a nonunit object kills the label of an arrow. -/
private def productLabel : Obj → Obj → Bool → Bool → Bool
  | .unit, .unit, p, q => p ^^ q
  | .unit, _, _, q => q
  | _, .unit, p, _ => p
  | _, _, _, _ => false

private def productArrow {a b c d : Obj} (f : Arrow a b) (g : Arrow c d) :
    Arrow (product a c) (product b d) :=
  ⟨congrArg₂ product f.eq g.eq, productLabel a c f.label g.label⟩

private instance : MonoidalCategoryStruct Obj where
  tensorObj := product
  tensorHom := productArrow
  whiskerLeft a {_ _} f := productArrow (𝟙 a) f
  whiskerRight {_ _} f b := productArrow f (𝟙 b)
  tensorUnit := .unit
  associator a b c := labelIso (product_assoc a b c) false
  leftUnitor _ := labelIso rfl false
  rightUnitor a := labelIso (product_unit a) false

@[simp] private theorem tensor_label {a b c d : Obj} (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊗ₘ g : Arrow (a ⊗ c) (b ⊗ d)).label = productLabel a c f.label g.label := rfl

@[simp] private theorem productLabel_zero (a b : Obj) :
    productLabel a b false false = false := by
  cases a <;> cases b <;> rfl

private instance : MonoidalCategory Obj :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      intro a b
      apply Arrow.label_injective
      simp)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intro a b c d e f g h i j
      have hab := g.eq
      have hde := h.eq
      subst b
      subst e
      apply Arrow.label_injective
      cases a <;> cases d <;>
        simp [productLabel, Bool.xor_comm, Bool.xor_left_comm])
    (associator_naturality := by
      intro a b c d e f g h i
      have had := g.eq
      have hbe := h.eq
      have hcf := i.eq
      subst d
      subst e
      subst f
      apply Arrow.label_injective
      change
        (productLabel (product a b) c (productLabel a b g.label h.label) i.label ^^ false) =
          (false ^^ productLabel a (product b c) g.label (productLabel b c h.label i.label))
      cases a <;> cases b <;> cases c <;> simp [product, productLabel])
    (leftUnitor_naturality := by
      intro a b f
      apply Arrow.label_injective
      change (productLabel .unit a false f.label ^^ false) = (false ^^ f.label)
      cases a <;> simp [productLabel])
    (rightUnitor_naturality := by
      intro a b f
      apply Arrow.label_injective
      change (productLabel a .unit f.label false ^^ false) = (false ^^ f.label)
      cases a <;> simp [productLabel])
    (pentagon := by
      intro a b c d
      apply Arrow.label_injective
      change
        (productLabel (product (product a b) c) d false false ^^
          (false ^^ productLabel a (product (product b c) d) false false)) = (false ^^ false)
      simp)
    (triangle := by
      intro a b
      apply Arrow.label_injective
      change (false ^^ productLabel a (product .unit b) false false) =
        productLabel (product a .unit) b false false
      simp)

/-- The only braiding with nonzero label is the ordered pair `(x,y)`. -/
private def braidLabel : Obj → Obj → Bool
  | .x, .y => true
  | _, _ => false

private instance : BraidedCategory Obj where
  braiding a b := labelIso (product_comm a b) (braidLabel a b)
  braiding_naturality_right a {b c} f := by
    have h := f.eq
    subst c
    apply Arrow.label_injective
    change (productLabel a b false f.label ^^ braidLabel a b) =
      (braidLabel a b ^^ productLabel b a f.label false)
    cases a <;> cases b <;> simp [productLabel, braidLabel]
  braiding_naturality_left {a b} f c := by
    have h := f.eq
    subst b
    apply Arrow.label_injective
    change (productLabel a c f.label false ^^ braidLabel a c) =
      (braidLabel a c ^^ productLabel c a false f.label)
    cases a <;> cases c <;> simp [productLabel, braidLabel]
  -- For three nonunit factors, the composite factor is `t` and both whiskerings
  -- kill the crossing labels. With a unit factor the same crossing survives on each side.
  hexagon_forward a b c := by
    apply Arrow.label_injective
    change (false ^^ (braidLabel a (product b c) ^^ false)) =
      (productLabel (product a b) c (braidLabel a b) false ^^
        (false ^^ productLabel b (product a c) false (braidLabel a c)))
    cases a <;> cases b <;> cases c <;> rfl
  hexagon_reverse a b c := by
    apply Arrow.label_injective
    change (false ^^ (braidLabel (product a b) c ^^ false)) =
      (productLabel a (product b c) false (braidLabel b c) ^^
        (false ^^ productLabel (product a c) b (braidLabel a c) false))
    cases a <;> cases b <;> cases c <;> rfl

end OMA.Mo248810

open OMA.Mo248810 in
theorem OMA.solution : type_of% @OMA.S_mo_248810.main := by
  intro h
  obtain ⟨θ, balance⟩ := h Obj
  let F := Center.ofBraided Obj
  let X := F.obj .x
  let Y := F.obj .y
  have sameProduct : Obj.x ⊗ Obj.x = Obj.x ⊗ Obj.y := rfl
  -- Both tensor products are isomorphic to the image of the same object.
  let e : X ⊗ X ≅ X ⊗ Y :=
    Functor.Monoidal.μIso F .x .x ≪≫ eqToIso (congrArg F.obj sameProduct) ≪≫
      (Functor.Monoidal.μIso F .x .y).symm
  have hXX := congrArg (fun f : X ⊗ X ⟶ X ⊗ X => (f.f : Arrow .t .t).label) (balance X X)
  have hXY := congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => (f.f : Arrow .t .t).label) (balance X Y)
  change (θ.hom.app (X ⊗ X)).f.label = false at hXX
  change (θ.hom.app (X ⊗ Y)).f.label = true at hXY
  have hNat := congrArg (fun f : X ⊗ X ⟶ X ⊗ Y => (f.f : Arrow .t .t).label)
    (θ.hom.naturality e.hom)
  change (false ^^ (θ.hom.app (X ⊗ Y)).f.label) =
    ((θ.hom.app (X ⊗ X)).f.label ^^ false) at hNat
  simp [hXX, hXY] at hNat
