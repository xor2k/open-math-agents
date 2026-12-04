import OMAStatements.S_mo_488769
open OMA.S_mo_488769
open CategoryTheory CategoryTheory.Limits

universe w u v

namespace LoopCompletion

theorem hom_ext {A B : Loop.{u}} {f g : A ⟶ B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  change Hom A B at f g
  cases f
  cases g
  congr
  exact funext h

def Compatible {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u})
    (x : ∀ j, (F.obj j).carrier) : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f).toFun (x i) = x j

abbrev limitPoint {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := {x : ∀ j, (F.obj j).carrier // Compatible F x}
  unit := ⟨fun j => (F.obj j).unit, fun _ _ f => (F.map f).map_unit⟩
  op o x y := ⟨fun j => (F.obj j).op o (x.val j) (y.val j), by
    intro i j f
    rw [(F.map f).map_op, x.property f, y.property f]⟩
  one_mul x := Subtype.ext (funext fun j => (F.obj j).one_mul (x.val j))
  mul_one x := Subtype.ext (funext fun j => (F.obj j).mul_one (x.val j))
  mul_ldiv x y := Subtype.ext (funext fun j => (F.obj j).mul_ldiv (x.val j) (y.val j))
  ldiv_mul x y := Subtype.ext (funext fun j => (F.obj j).ldiv_mul (x.val j) (y.val j))
  rdiv_mul x y := Subtype.ext (funext fun j => (F.obj j).rdiv_mul (x.val j) (y.val j))
  mul_rdiv x y := Subtype.ext (funext fun j => (F.obj j).mul_rdiv (x.val j) (y.val j))

abbrev limitCone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Cone F where
  pt := limitPoint F
  π :=
    { app := fun j => ⟨fun x => x.val j, rfl, fun _ _ _ => rfl⟩
      naturality := by
        intro i j f
        apply hom_ext
        intro x
        exact (x.property f).symm }

def limitLift {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}}
    (s : Cone F) : s.pt ⟶ limitPoint F where
  toFun x := ⟨fun j => (s.π.app j).toFun x, by
    intro i j f
    exact (congrArg (fun h : s.pt ⟶ F.obj j => h.toFun x) (s.w f))⟩
  map_unit := Subtype.ext (funext fun j => (s.π.app j).map_unit)
  map_op o x y := Subtype.ext (funext fun j => (s.π.app j).map_op o x y)

def limitIsLimit {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    IsLimit (limitCone F) where
  lift := limitLift
  fac _ _ := hom_ext (fun _ => rfl)
  uniq s m hm := by
    apply hom_ext
    intro x
    change m.toFun x = (limitLift s).toFun x
    apply Subtype.ext
    funext j
    exact congrArg (fun h : s.pt ⟶ F.obj j => h.toFun x) (hm j)

inductive Term {J : Type u} (A : J → Loop.{u}) : Type u
  | unit
  | gen (j : J) (x : (A j).carrier)
  | op (o : Op) (x y : Term A)

def eval {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}} (s : Cocone F) :
    Term F.obj → s.pt.carrier
  | .unit => s.pt.unit
  | .gen j x => (s.ι.app j).toFun x
  | .op o x y => s.pt.op o (eval s x) (eval s y)

def termSetoid {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    Setoid (Term F.obj) where
  r x y := ∀ s : Cocone F, eval s x = eval s y
  iseqv :=
    ⟨fun _ _ => rfl, fun h s => (h s).symm, fun h k s => (h s).trans (k s)⟩

abbrev Q {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :=
  Quotient (termSetoid F)

def qop {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}}
    (o : Op) (x y : Q F) : Q F :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk (termSetoid F) (.op o a b))
    (fun _ _ _ _ hac hbd => Quotient.sound fun s =>
      congrArg₂ (s.pt.op o) (hac s) (hbd s))

abbrev colimitPoint {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := Q F
  unit := Quotient.mk (termSetoid F) .unit
  op := qop
  one_mul := by
    intro x
    refine Quotient.inductionOn x fun a => ?_
    exact Quotient.sound fun s => s.pt.one_mul (eval s a)
  mul_one := by
    intro x
    refine Quotient.inductionOn x fun a => ?_
    exact Quotient.sound fun s => s.pt.mul_one (eval s a)
  mul_ldiv := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b => ?_
    exact Quotient.sound fun s => s.pt.mul_ldiv (eval s a) (eval s b)
  ldiv_mul := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b => ?_
    exact Quotient.sound fun s => s.pt.ldiv_mul (eval s a) (eval s b)
  rdiv_mul := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b => ?_
    exact Quotient.sound fun s => s.pt.rdiv_mul (eval s a) (eval s b)
  mul_rdiv := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b => ?_
    exact Quotient.sound fun s => s.pt.mul_rdiv (eval s a) (eval s b)

abbrev colimitCocone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Cocone F where
  pt := colimitPoint F
  ι :=
    { app := fun j =>
        { toFun := fun x => Quotient.mk (termSetoid F) (.gen j x)
          map_unit := Quotient.sound fun s => (s.ι.app j).map_unit
          map_op := fun o x y => Quotient.sound fun s => (s.ι.app j).map_op o x y }
      naturality := by
        intro i j f
        apply hom_ext
        intro x
        exact Quotient.sound fun s =>
          congrArg (fun h : F.obj i ⟶ s.pt => h.toFun x) (s.w f) }

def colimitDesc {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}}
    (s : Cocone F) : colimitPoint F ⟶ s.pt where
  toFun := fun x => Quotient.liftOn x (eval s) (fun _ _ h => h s)
  map_unit := rfl
  map_op := by
    intro o x y
    exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

def colimitIsColimit {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    IsColimit (colimitCocone F) where
  desc := colimitDesc
  fac _ _ := hom_ext (fun _ => rfl)
  uniq s m hm := by
    apply hom_ext
    intro x
    refine Quotient.inductionOn x fun a => ?_
    change m.toFun (Quotient.mk (termSetoid F) a) = eval s a
    induction a with
    | unit => exact m.map_unit
    | gen j y =>
      exact congrArg (fun h : F.obj j ⟶ s.pt => h.toFun y) (hm j)
    | op o a b ha hb =>
      change m.toFun ((colimitPoint F).op o (Quotient.mk (termSetoid F) a)
        (Quotient.mk (termSetoid F) b)) = s.pt.op o (eval s a) (eval s b)
      exact (m.map_op o _ _).trans (congrArg₂ (s.pt.op o) ha hb)

end LoopCompletion

theorem OMA.solution : type_of% @OMA.S_mo_488769.main := by
  constructor
  · constructor
    intro J inst
    constructor
    intro F
    exact ⟨⟨LoopCompletion.limitCone F, LoopCompletion.limitIsLimit F⟩⟩
  · constructor
    intro J inst
    constructor
    intro F
    exact ⟨⟨LoopCompletion.colimitCocone F, LoopCompletion.colimitIsColimit F⟩⟩
