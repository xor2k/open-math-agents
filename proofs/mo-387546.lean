import OMAStatements.S_mo_387546
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

open CategoryTheory
open scoped Bicategory

namespace OMA.S_mo_387546

universe u

namespace Comparison

variable {B : Bicat.{u}}

private theorem cancelLeft {a b : B.Obj} {f g h : B.Hom a b}
    {p : B.TwoCell f g} {q : B.TwoCell g f} (e : B.vcomp q p = B.id2 g)
    {x y : B.TwoCell g h} (w : B.vcomp p x = B.vcomp p y) : x = y := by
  simpa only [← B.vcomp_assoc, e, B.vcomp_id_left] using congrArg (B.vcomp q) w

private theorem cancelRight {a b : B.Obj} {f g h : B.Hom a b}
    {p : B.TwoCell g h} {q : B.TwoCell h g} (e : B.vcomp p q = B.id2 g)
    {x y : B.TwoCell f g} (w : B.vcomp x p = B.vcomp y p) : x = y := by
  simpa only [B.vcomp_assoc, e, B.vcomp_id_right] using
    congrArg (fun z => B.vcomp z q) w

private abbrev Obj (B : Bicat.{u}) := B.Obj

local instance (B : Bicat.{u}) : CategoryStruct (Obj B) where
  Hom := B.Hom
  id := B.id1
  comp f g := B.comp1 g f

local instance (B : Bicat.{u}) (a b : Obj B) : Category (a ⟶ b) where
  Hom := B.TwoCell
  id := B.id2
  comp := B.vcomp
  id_comp := B.vcomp_id_left
  comp_id := B.vcomp_id_right
  assoc := B.vcomp_assoc

local instance (B : Bicat.{u}) : Bicategory (Obj B) where
  homCategory := inferInstance
  whiskerLeft := fun {_ _ _} f {_ _} η => B.hcomp η (B.id2 f)
  whiskerRight := fun {_ _ _ _ _} η h => B.hcomp (B.id2 h) η
  associator f g h := ⟨B.assocInv h g f, B.assocHom h g f,
    B.assoc_inv_hom h g f, B.assoc_hom_inv h g f⟩
  leftUnitor f := ⟨B.runitHom f, B.runitInv f, B.runit_hom_inv f, B.runit_inv_hom f⟩
  rightUnitor f := ⟨B.lunitHom f, B.lunitInv f, B.lunit_hom_inv f, B.lunit_inv_hom f⟩
  whiskerLeft_id := B.hcomp_id |> fun e f g => e g f
  id_whiskerRight := B.hcomp_id |> fun e f g => e g f
  whiskerLeft_comp := by
    intro a b c f g h i η θ
    change B.hcomp (B.vcomp η θ) (B.id2 f) =
      B.vcomp (B.hcomp η (B.id2 f)) (B.hcomp θ (B.id2 f))
    rw [← B.hcomp_vcomp, B.vcomp_id_left]
  comp_whiskerRight := by
    intro a b c f g h η θ i
    change B.hcomp (B.id2 i) (B.vcomp η θ) =
      B.vcomp (B.hcomp (B.id2 i) η) (B.hcomp (B.id2 i) θ)
    rw [← B.hcomp_vcomp, B.vcomp_id_left]
  id_whiskerLeft := by
    intro a b f g η
    apply cancelRight (B.runit_hom_inv g)
    change B.vcomp (B.hcomp η (B.id2 (B.id1 a))) (B.runitHom g) =
      B.vcomp (B.vcomp (B.runitHom f) (B.vcomp η (B.runitInv g))) (B.runitHom g)
    simpa only [B.vcomp_assoc, B.runit_inv_hom, B.vcomp_id_right] using B.runit_nat η
  whiskerRight_id := by
    intro a b f g η
    apply cancelRight (B.lunit_hom_inv g)
    change B.vcomp (B.hcomp (B.id2 (B.id1 b)) η) (B.lunitHom g) =
      B.vcomp (B.vcomp (B.lunitHom f) (B.vcomp η (B.lunitInv g))) (B.lunitHom g)
    simpa only [B.vcomp_assoc, B.lunit_inv_hom, B.vcomp_id_right] using B.lunit_nat η
  comp_whiskerLeft := by
    intro a b c d f g h h' η
    apply cancelLeft (B.assoc_inv_hom h g f)
    change B.vcomp (B.assocHom h g f) (B.hcomp η (B.id2 (B.comp1 g f))) =
      B.vcomp (B.assocHom h g f) (B.vcomp (B.assocInv h g f)
        (B.vcomp (B.hcomp (B.hcomp η (B.id2 g)) (B.id2 f)) (B.assocHom h' g f)))
    simpa only [B.hcomp_id, ← B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id_left] using
      (B.assoc_nat η (B.id2 g) (B.id2 f)).symm
  whiskerRight_comp := by
    intro a b c d f f' η g h
    apply cancelRight (B.assoc_hom_inv h g f')
    change B.vcomp (B.hcomp (B.id2 (B.comp1 h g)) η) (B.assocHom h g f') =
      B.vcomp (B.vcomp (B.assocHom h g f)
        (B.vcomp (B.hcomp (B.id2 h) (B.hcomp (B.id2 g) η)) (B.assocInv h g f')))
        (B.assocHom h g f')
    simpa only [B.hcomp_id, B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id_right] using
      B.assoc_nat (B.id2 h) (B.id2 g) η
  whisker_assoc := by
    intro a b c d f g g' η h
    apply cancelLeft (B.assoc_inv_hom h g f)
    change B.vcomp (B.assocHom h g f) (B.hcomp (B.id2 h) (B.hcomp η (B.id2 f))) =
      B.vcomp (B.assocHom h g f) (B.vcomp (B.assocInv h g f)
        (B.vcomp (B.hcomp (B.hcomp (B.id2 h) η) (B.id2 f)) (B.assocHom h g' f)))
    simpa only [← B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id_left] using
      (B.assoc_nat (B.id2 h) η (B.id2 f)).symm
  whisker_exchange := by
    intro a b c f g h i η θ
    change B.vcomp (B.hcomp θ (B.id2 f)) (B.hcomp (B.id2 i) η) =
      B.vcomp (B.hcomp (B.id2 h) η) (B.hcomp θ (B.id2 g))
    simp only [← B.hcomp_vcomp, B.vcomp_id_left, B.vcomp_id_right]
  pentagon := by
    intro a b c d e f g h k
    change B.vcomp (B.hcomp (B.id2 k) (B.assocInv h g f))
      (B.vcomp (B.assocInv k (B.comp1 h g) f) (B.hcomp (B.assocInv k h g) (B.id2 f))) =
      B.vcomp (B.assocInv k h (B.comp1 g f)) (B.assocInv (B.comp1 k h) g f)
    apply cancelLeft (p := B.vcomp (B.assocHom (B.comp1 k h) g f)
      (B.assocHom k h (B.comp1 g f)))
      (q := B.vcomp (B.assocInv k h (B.comp1 g f)) (B.assocInv (B.comp1 k h) g f))
    · simp only [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv (B.comp1 k h) g f),
        B.assoc_inv_hom, B.vcomp_id_left]
    · have e₁ : B.vcomp (B.hcomp (B.id2 k) (B.assocHom h g f))
          (B.hcomp (B.id2 k) (B.assocInv h g f)) = B.id2 _ := by
        rw [← B.hcomp_vcomp, B.vcomp_id_left, B.assoc_hom_inv, B.hcomp_id]
      have e₂ : B.vcomp (B.hcomp (B.assocHom k h g) (B.id2 f))
          (B.hcomp (B.assocInv k h g) (B.id2 f)) = B.id2 _ := by
        rw [← B.hcomp_vcomp, B.vcomp_id_left, B.assoc_hom_inv, B.hcomp_id]
      have finish {a b : B.Obj} {f g h : B.Hom a b}
          {x : B.TwoCell f g} {y : B.TwoCell g f} (e : B.vcomp x y = B.id2 f)
          (z : B.TwoCell f h) : B.vcomp x (B.vcomp y z) = z := by
        rw [← B.vcomp_assoc, e, B.vcomp_id_left]
      conv_lhs => rw [← B.pentagon k h g f]
      simp only [B.vcomp_assoc, finish e₁, finish (B.assoc_hom_inv k (B.comp1 h g) f),
        e₂, finish (B.assoc_hom_inv k h (B.comp1 g f)), B.assoc_hom_inv]
  triangle := by
    intro a b c f g
    apply cancelLeft (B.assoc_inv_hom g (B.id1 b) f)
    change B.vcomp (B.assocHom g (B.id1 b) f)
      (B.vcomp (B.assocInv g (B.id1 b) f) (B.hcomp (B.runitHom g) (B.id2 f))) =
      B.vcomp (B.assocHom g (B.id1 b) f) (B.hcomp (B.id2 g) (B.lunitHom f))
    simpa only [← B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id_left] using
      (B.triangle g f).symm

section Squares

variable {a b c d e j : Obj B}

private abbrev paste {f : a ⟶ b} {k : c ⟶ d} {l : e ⟶ j}
    {p : a ⟶ c} {q : b ⟶ d} {r : c ⟶ e} {s : d ⟶ j}
    (σ : p ≫ k ⟶ f ≫ q) (τ : r ≫ l ⟶ k ≫ s) :
    (p ≫ r) ≫ l ⟶ f ≫ (q ≫ s) :=
  (α_ p r l).hom ≫ p ◁ τ ≫ (α_ p k s).inv ≫ σ ▷ s ≫ (α_ f q s).hom

private abbrev idSquare (f : a ⟶ b) : 𝟙 a ≫ f ⟶ f ≫ 𝟙 b :=
  (λ_ f).hom ≫ (ρ_ f).inv

private theorem pasteLeftUnit {f : a ⟶ b} {k : c ⟶ d}
    {p : a ⟶ c} {q : b ⟶ d} (σ : p ≫ k ⟶ f ≫ q) :
    (λ_ p).inv ▷ k ≫ paste (idSquare f) σ = σ ≫ f ◁ (λ_ q).inv := by
  unfold paste idSquare
  bicategory

private theorem pasteRightUnit {f : a ⟶ b} {k : c ⟶ d}
    {p : a ⟶ c} {q : b ⟶ d} (σ : p ≫ k ⟶ f ≫ q) :
    (ρ_ p).inv ▷ k ≫ paste σ (idSquare k) = σ ≫ f ◁ (ρ_ q).inv := by
  unfold paste idSquare
  bicategory

private theorem pasteCongr {f : a ⟶ b} {k : c ⟶ d} {l : e ⟶ j}
    {p p' : a ⟶ c} {q q' : b ⟶ d} {r r' : c ⟶ e} {s s' : d ⟶ j}
    {σ : p ≫ k ⟶ f ≫ q} {σ' : p' ≫ k ⟶ f ≫ q'}
    {τ : r ≫ l ⟶ k ≫ s} {τ' : r' ≫ l ⟶ k ≫ s'}
    (x : p ⟶ p') (y : q ⟶ q') (z : r ⟶ r') (w : s ⟶ s')
    (hσ : x ▷ k ≫ σ' = σ ≫ f ◁ y)
    (hτ : z ▷ l ≫ τ' = τ ≫ k ◁ w) :
    (p ◁ z ≫ x ▷ r') ▷ l ≫ paste σ' τ' =
      paste σ τ ≫ f ◁ (q ◁ w ≫ y ▷ s') := by
  calc
    _ = (α_ p r l).hom ≫ p ◁ (z ▷ l) ≫ (x ▷ (r' ≫ l) ≫ p' ◁ τ') ≫
        (α_ p' k s').inv ≫ σ' ▷ s' ≫ (α_ f q' s').hom := by
          unfold paste
          bicategory
    _ = (α_ p r l).hom ≫ p ◁ (z ▷ l ≫ τ') ≫ (α_ p k s').inv ≫
        (x ▷ k ≫ σ') ▷ s' ≫ (α_ f q' s').hom := by
          rw [← Bicategory.whisker_exchange x τ']
          bicategory
    _ = (α_ p r l).hom ≫ p ◁ τ ≫ (α_ p k s).inv ≫
        ((p ≫ k) ◁ w ≫ σ ▷ s') ≫ (α_ f q s').hom ≫ f ◁ (y ▷ s') := by
          rw [hσ, hτ]
          bicategory
    _ = _ := by
      rw [Bicategory.whisker_exchange σ w]
      unfold paste
      bicategory

private theorem squareTrans {f : a ⟶ b} {k : c ⟶ d}
    {p p' p'' : a ⟶ c} {q q' q'' : b ⟶ d}
    {σ : p ≫ k ⟶ f ≫ q} {σ' : p' ≫ k ⟶ f ≫ q'}
    {σ'' : p'' ≫ k ⟶ f ≫ q''}
    {x : p ⟶ p'} {y : q ⟶ q'} {x' : p' ⟶ p''} {y' : q' ⟶ q''}
    (h : x ▷ k ≫ σ' = σ ≫ f ◁ y) (h' : x' ▷ k ≫ σ'' = σ' ≫ f ◁ y') :
    (x ≫ x') ▷ k ≫ σ'' = σ ≫ f ◁ (y ≫ y') := by
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [h', ← Category.assoc, h, Category.assoc]

end Squares

section Padding

variable {a b c d e j : Obj B}

private theorem padSquare {f : a ⟶ b} {k : c ⟶ d} {l : e ⟶ j}
    {p : a ⟶ c} {q : b ⟶ d} {r : c ⟶ e} {s : d ⟶ j}
    (σ : p ≫ k ⟶ f ≫ q) (τ : r ≫ l ⟶ k ≫ s) :
    (packUnit5 B r p) ▷ l ≫
        paste (idSquare f) (paste σ (paste (idSquare k) (paste τ (idSquare l)))) =
      paste σ τ ≫ f ◁ (packUnit5 B s q) := by
  have ht := squareTrans (pasteRightUnit τ) (pasteLeftUnit (paste τ (idSquare l)))
  have hs : (𝟙 p) ▷ k ≫ σ = σ ≫ f ◁ (𝟙 q) := by
    simp
  have h := pasteCongr (𝟙 p) (𝟙 q) _ _ hs ht
  simp only [Bicategory.id_whiskerRight, Category.comp_id] at h
  have hp := squareTrans h
    (pasteLeftUnit (paste σ (paste (idSquare k) (paste τ (idSquare l)))))
  change (p ◁ (ρ_ r).inv ≫ p ◁ (λ_ (r ≫ 𝟙 e)).inv ≫
      (λ_ (p ≫ 𝟙 c ≫ r ≫ 𝟙 e)).inv) ▷ l ≫ _ =
    paste σ τ ≫ f ◁ (q ◁ (ρ_ s).inv ≫ q ◁ (λ_ (s ≫ 𝟙 j)).inv ≫
      (λ_ (q ≫ 𝟙 d ≫ s ≫ 𝟙 j)).inv)
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using hp

private def gamPack {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    Modification (simpleSourceGam F G η ε) (gurskiSourceGam F G η ε) where
  app a := packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))
  nat f := padSquare ((whiskerLeftPnat F η).natHom f) (ε.natHom (F.map1 f))

private def sigPack {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    Modification (simpleTargetSig F G η ε) (gurskiTargetSig F G η ε) where
  app b := packUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b))
  nat g := padSquare (η.natHom (G.map1 g)) ((whiskerLeftPnat G ε).natHom g)

end Padding

private def unpackUnit5 (B : Bicat.{u}) {a b c : B.Obj} (r : B.Hom b c) (p : B.Hom a b) :
    B.TwoCell
      (B.comp1 (B.comp1 (B.comp1 (B.comp1 (B.id1 c) r) (B.id1 b)) p) (B.id1 a))
      (B.comp1 r p) :=
  B.vcomp (B.runitHom _)
    (B.vcomp (B.hcomp (B.runitHom _) (B.id2 p)) (B.hcomp (B.lunitHom r) (B.id2 p)))

private theorem packUnpack {a b c : Obj B} (r : b ⟶ c) (p : a ⟶ b) :
    B.vcomp (packUnit5 B r p) (unpackUnit5 B r p) = B.id2 _ := by
  change (p ◁ (ρ_ r).inv ≫ p ◁ (λ_ (r ≫ 𝟙 c)).inv ≫
      (λ_ (p ≫ 𝟙 b ≫ r ≫ 𝟙 c)).inv) ≫
    ((λ_ (p ≫ 𝟙 b ≫ r ≫ 𝟙 c)).hom ≫ p ◁ (λ_ (r ≫ 𝟙 c)).hom ≫
      p ◁ (ρ_ r).hom) = 𝟙 _
  bicategory

private theorem unpackPack {a b c : Obj B} (r : b ⟶ c) (p : a ⟶ b) :
    B.vcomp (unpackUnit5 B r p) (packUnit5 B r p) = B.id2 _ := by
  change ((λ_ (p ≫ 𝟙 b ≫ r ≫ 𝟙 c)).hom ≫ p ◁ (λ_ (r ≫ 𝟙 c)).hom ≫
      p ◁ (ρ_ r).hom) ≫
    (p ◁ (ρ_ r).inv ≫ p ◁ (λ_ (r ≫ 𝟙 c)).inv ≫
      (λ_ (p ≫ 𝟙 b ≫ r ≫ 𝟙 c)).inv) = 𝟙 _
  bicategory

private theorem vcancel {a b : B.Obj} {f g h : B.Hom a b}
    {x : B.TwoCell f g} {y : B.TwoCell g f} (e : B.vcomp x y = B.id2 f)
    (z : B.TwoCell f h) : B.vcomp x (B.vcomp y z) = z := by
  rw [← B.vcomp_assoc, e, B.vcomp_id_left]

private theorem whiskerLeftV {a b c : B.Obj} (f : B.Hom a b) {g h i : B.Hom b c}
    (x : B.TwoCell g h) (y : B.TwoCell h i) :
    B.hcomp (B.vcomp x y) (B.id2 f) =
      B.vcomp (B.hcomp x (B.id2 f)) (B.hcomp y (B.id2 f)) := by
  rw [← B.hcomp_vcomp, B.vcomp_id_left]

private theorem whiskerRightV {a b c : B.Obj} (i : B.Hom b c) {f g h : B.Hom a b}
    (x : B.TwoCell f g) (y : B.TwoCell g h) :
    B.hcomp (B.id2 i) (B.vcomp x y) =
      B.vcomp (B.hcomp (B.id2 i) x) (B.hcomp (B.id2 i) y) := by
  rw [← B.hcomp_vcomp, B.vcomp_id_left]

section Modifications

variable {C D : Bicat.{u}} {H K : PseudofunctorData C D}
  {α β γ : PseudonatData C D H K}

private def modComp (m : Modification α β) (n : Modification β γ) :
    Modification α γ where
  app a := D.vcomp (m.app a) (n.app a)
  nat f := squareTrans (m.nat f) (n.nat f)

private def modIso (m : Modification α β)
    (inv : ∀ a, D.TwoCell (β.app a) (α.app a))
    (hi : ∀ a, D.vcomp (m.app a) (inv a) = D.id2 (α.app a))
    (ih : ∀ a, D.vcomp (inv a) (m.app a) = D.id2 (β.app a)) :
    IsoModification α β where
  hom := m
  inv := {
    app := inv
    nat := by
      intro a b f
      have h₁ : D.vcomp (D.hcomp (D.id2 (K.map1 f)) (m.app a))
          (D.hcomp (D.id2 (K.map1 f)) (inv a)) = D.id2 _ := by
        rw [← whiskerRightV, hi, D.hcomp_id]
      have h₂ : D.vcomp (D.hcomp (inv b) (D.id2 (H.map1 f)))
          (D.hcomp (m.app b) (D.id2 (H.map1 f))) = D.id2 _ := by
        rw [← whiskerLeftV, ih, D.hcomp_id]
      apply cancelLeft (p := D.hcomp (D.id2 (K.map1 f)) (m.app a))
        (q := D.hcomp (D.id2 (K.map1 f)) (inv a))
      · rw [← whiskerRightV, ih, D.hcomp_id]
      apply cancelRight (p := D.hcomp (m.app b) (D.id2 (H.map1 f)))
        (q := D.hcomp (inv b) (D.id2 (H.map1 f)))
      · rw [← whiskerLeftV, hi, D.hcomp_id]
      rw [vcancel h₁, D.vcomp_assoc, D.vcomp_assoc (β.natHom f), h₂, D.vcomp_id_right]
      exact (m.nat f).symm }
  hom_inv := hi
  inv_hom := ih

private def isoComp (m : IsoModification α β) (n : IsoModification β γ) :
    IsoModification α γ where
  hom := modComp m.hom n.hom
  inv := modComp n.inv m.inv
  hom_inv a := by
    change D.vcomp (D.vcomp (m.hom.app a) (n.hom.app a))
      (D.vcomp (n.inv.app a) (m.inv.app a)) = _
    rw [D.vcomp_assoc, vcancel (n.hom_inv a), m.hom_inv]
  inv_hom a := by
    change D.vcomp (D.vcomp (n.inv.app a) (m.inv.app a))
      (D.vcomp (m.hom.app a) (n.hom.app a)) = _
    rw [D.vcomp_assoc, vcancel (m.inv_hom a), n.inv_hom]

private def isoSymm (m : IsoModification α β) : IsoModification β α :=
  ⟨m.inv, m.hom, m.inv_hom, m.hom_inv⟩

private theorem isoExt {m n : IsoModification α β}
    (hh : ∀ a, m.hom.app a = n.hom.app a)
    (hi : ∀ a, m.inv.app a = n.inv.app a) : m = n := by
  cases m with
  | mk mh mi _ _ =>
    cases n with
    | mk nh ni _ _ =>
      have hm : mh = nh := by
        cases mh
        cases nh
        cases funext hh
        rfl
      have hn : mi = ni := by
        cases mi
        cases ni
        cases funext hi
        rfl
      cases hm
      cases hn
      rfl

end Modifications

section Comparison

variable {C D : Bicat.{u}}
  (F : PseudofunctorData C D) (G : PseudofunctorData D C)
  (η : PseudonatData C C (psId C) (psComp G F))
  (ε : PseudonatData D D (psComp F G) (psId D))

private def gamIso : IsoModification (simpleSourceGam F G η ε) (gurskiSourceGam F G η ε) :=
  modIso (gamPack F G η ε) (fun a => unpackUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a)))
    (fun a => packUnpack (ε.app (F.obj a)) (F.map1 (η.app a)))
    (fun a => unpackPack (ε.app (F.obj a)) (F.map1 (η.app a)))

private def sigIso : IsoModification (simpleTargetSig F G η ε) (gurskiTargetSig F G η ε) :=
  modIso (sigPack F G η ε) (fun b => unpackUnit5 C (G.map1 (ε.app b)) (η.app (G.obj b)))
    (fun b => packUnpack (G.map1 (ε.app b)) (η.app (G.obj b)))
    (fun b => unpackPack (G.map1 (ε.app b)) (η.app (G.obj b)))

private def pairEquiv : GurskiModPair F G η ε ≃ SimpleModPair F G η ε where
  toFun m := ⟨isoComp (gamIso F G η ε) m.gam, isoComp m.sig (isoSymm (sigIso F G η ε))⟩
  invFun m := ⟨isoComp (isoSymm (gamIso F G η ε)) m.gam, isoComp m.sig (sigIso F G η ε)⟩
  left_inv := by
    rintro ⟨g, s⟩
    refine congrArg₂ GurskiModPair.mk ?_ ?_ <;> apply isoExt <;> intro a
    · exact vcancel ((gamIso F G η ε).inv_hom a) _
    · exact (D.vcomp_assoc _ _ _).trans (by simp only [isoSymm, (gamIso F G η ε).inv_hom, D.vcomp_id_right])
    · exact (C.vcomp_assoc _ _ _).trans (by simp only [isoSymm, (sigIso F G η ε).inv_hom, C.vcomp_id_right])
    · exact vcancel ((sigIso F G η ε).inv_hom a) _
  right_inv := by
    rintro ⟨g, s⟩
    refine congrArg₂ SimpleModPair.mk ?_ ?_ <;> apply isoExt <;> intro a
    · exact vcancel ((gamIso F G η ε).hom_inv a) _
    · exact (D.vcomp_assoc _ _ _).trans (by simp only [isoSymm, (gamIso F G η ε).hom_inv, D.vcomp_id_right])
    · exact (C.vcomp_assoc _ _ _).trans (by simp only [isoSymm, (sigIso F G η ε).hom_inv, C.vcomp_id_right])
    · exact vcancel ((sigIso F G η ε).hom_inv a) _

end Comparison

section Pseudofunctors

variable {C D : Bicat.{u}} {K : PseudofunctorData C D} (hK : IsPseudofunctor C D K)

include hK

private theorem mapRunit {a b : C.Obj} (p : C.Hom a b) :
    D.vcomp (K.mapCompInv p (C.id1 a))
      (D.vcomp (D.hcomp (D.id2 (K.map1 p)) (K.mapIdInv a)) (D.runitHom (K.map1 p))) =
    K.map2 (C.runitHom p) := by
  apply cancelLeft (hK.mapComp_inv_hom p (C.id1 a))
  have e : D.vcomp (D.hcomp (D.id2 (K.map1 p)) (K.mapIdInv a))
      (D.hcomp (D.id2 (K.map1 p)) (K.mapIdHom a)) = D.id2 _ := by
    rw [← whiskerRightV, hK.mapId_inv_hom, D.hcomp_id]
  apply cancelLeft e
  have e' : D.vcomp (D.hcomp (D.id2 (K.map1 p)) (K.mapIdHom a))
      (D.hcomp (D.id2 (K.map1 p)) (K.mapIdInv a)) = D.id2 _ := by
    rw [← whiskerRightV, hK.mapId_hom_inv, D.hcomp_id]
  rw [← D.vcomp_assoc (K.mapCompHom p (C.id1 a)), hK.mapComp_hom_inv, D.vcomp_id_left,
    vcancel e', hK.map_runit]

private theorem mapLunit {a b : C.Obj} (p : C.Hom a b) :
    D.vcomp (K.mapCompInv (C.id1 b) p)
      (D.vcomp (D.hcomp (K.mapIdInv b) (D.id2 (K.map1 p))) (D.lunitHom (K.map1 p))) =
    K.map2 (C.lunitHom p) := by
  apply cancelLeft (hK.mapComp_inv_hom (C.id1 b) p)
  have e : D.vcomp (D.hcomp (K.mapIdInv b) (D.id2 (K.map1 p)))
      (D.hcomp (K.mapIdHom b) (D.id2 (K.map1 p))) = D.id2 _ := by
    rw [← whiskerLeftV, hK.mapId_inv_hom, D.hcomp_id]
  apply cancelLeft e
  have e' : D.vcomp (D.hcomp (K.mapIdHom b) (D.id2 (K.map1 p)))
      (D.hcomp (K.mapIdInv b) (D.id2 (K.map1 p))) = D.id2 _ := by
    rw [← whiskerLeftV, hK.mapId_hom_inv, D.hcomp_id]
  rw [← D.vcomp_assoc (K.mapCompHom (C.id1 b) p), hK.mapComp_hom_inv, D.vcomp_id_left,
    vcancel e', hK.map_lunit]

private theorem mapWhisker {a b c : C.Obj} {r r' : C.Hom b c} (x : C.TwoCell r r')
    (p : C.Hom a b) :
    D.vcomp (K.map2 (C.hcomp x (C.id2 p))) (K.mapCompInv r' p) =
      D.vcomp (K.mapCompInv r p) (D.hcomp (K.map2 x) (D.id2 (K.map1 p))) := by
  apply cancelLeft (hK.mapComp_inv_hom r p)
  rw [← D.vcomp_assoc (K.mapCompHom r p) (K.map2 _), ← hK.mapComp_nat, hK.map2_id, D.vcomp_assoc, hK.mapComp_hom_inv,
    D.vcomp_id_right, vcancel (hK.mapComp_hom_inv r p)]

private theorem unpackUnderEq {a b c : C.Obj} (r : C.Hom b c) (p : C.Hom a b) :
    unpackUnder K r p = D.vcomp (K.map2 (unpackUnit5 C r p)) (K.mapCompInv r p) := by
  unfold unpackUnit5 unpackUnder
  simp only [hK.map2_vcomp, D.vcomp_assoc, mapWhisker hK, ← whiskerLeftV]
  have chain {i j : C.Obj} (q : C.Hom i j) {z : D.Hom (K.obj i) (K.obj j)}
      (t : D.TwoCell (K.map1 q) z) :
      D.vcomp (K.mapCompInv q (C.id1 i))
        (D.vcomp (D.hcomp (D.id2 (K.map1 q)) (K.mapIdInv i))
          (D.vcomp (D.runitHom (K.map1 q)) t)) =
      D.vcomp (K.map2 (C.runitHom q)) t := by
    simpa only [D.vcomp_assoc] using congrArg (fun v => D.vcomp v t) (mapRunit hK q)
  rw [chain, chain, mapLunit hK]

end Pseudofunctors

section Swallowtails

variable {C D : Bicat.{u}}
  (F : PseudofunctorData C D) (G : PseudofunctorData D C)
  (η : PseudonatData C C (psId C) (psComp G F))
  (ε : PseudonatData D D (psComp F G) (psId D))

private theorem swallowtail1 (hF : IsPseudofunctor C D F) (m : GurskiModPair F G η ε) :
    GurskiSwallowtail1 F G η ε m.gam m.sig ↔
      SimpleSwallowtail1 F G η ε ((pairEquiv F G η ε).toFun m).gam ((pairEquiv F G η ε).toFun m).sig := by
  dsimp only [GurskiSwallowtail1, SimpleSwallowtail1, pairEquiv,
    isoComp, isoSymm, modComp, gamIso, sigIso, modIso, gamPack, pnatComp, pnatId, pnatLambda, pnatRho, pnatAlpha,
    pnatRhoInv, pnatLambdaInv, pnatAlphaInv, simpleSourceGam, simpleTargetSig,
    gurskiSourceGam, gurskiTargetSig, whiskerLeftPnat, whiskerRightPnat, psId, psComp]
  simp only [unpackUnderEq hF, hF.map2_vcomp, whiskerRightV, D.vcomp_assoc]

private theorem swallowtail2 (hG : IsPseudofunctor D C G) (m : GurskiModPair F G η ε) :
    GurskiSwallowtail2 F G η ε m.gam m.sig ↔
      SimpleSwallowtail2 F G η ε ((pairEquiv F G η ε).toFun m).gam ((pairEquiv F G η ε).toFun m).sig := by
  dsimp only [GurskiSwallowtail2, SimpleSwallowtail2, pairEquiv,
    isoComp, isoSymm, modComp, gamIso, sigIso, modIso, gamPack, pnatComp, pnatId, pnatLambda, pnatRho, pnatAlpha,
    pnatRhoInv, pnatLambdaInv, pnatAlphaInv, simpleSourceGam, simpleTargetSig,
    gurskiSourceGam, gurskiTargetSig, whiskerLeftPnat, whiskerRightPnat, psId, psComp]
  dsimp only [unpackUnit5]
  simp only [hG.map2_vcomp, whiskerLeftV, C.vcomp_assoc]

private def gurskiSubtype : GurskiBiadjunction F G η ε ≃
    {m : GurskiModPair F G η ε //
      GurskiSwallowtail1 F G η ε m.gam m.sig ∧ GurskiSwallowtail2 F G η ε m.gam m.sig} where
  toFun m := ⟨⟨m.gam, m.sig⟩, m.swallowtail1, m.swallowtail2⟩
  invFun m := ⟨m.val.gam, m.val.sig, m.property.1, m.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def simpleSubtype : SimpleBiadjunction F G η ε ≃
    {m : SimpleModPair F G η ε //
      SimpleSwallowtail1 F G η ε m.gam m.sig ∧ SimpleSwallowtail2 F G η ε m.gam m.sig} where
  toFun m := ⟨⟨m.gam, m.sig⟩, m.swallowtail1, m.swallowtail2⟩
  invFun m := ⟨m.val.gam, m.val.sig, m.property.1, m.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def fullEquiv (hF : IsPseudofunctor C D F) (hG : IsPseudofunctor D C G) :
    GurskiBiadjunction F G η ε ≃ SimpleBiadjunction F G η ε :=
  (gurskiSubtype F G η ε).trans <|
    ((pairEquiv F G η ε).subtypeEquiv fun m =>
      and_congr (swallowtail1 F G η ε hF m) (swallowtail2 F G η ε hG m)).trans
        (simpleSubtype F G η ε).symm

end Swallowtails

end Comparison

end OMA.S_mo_387546

theorem OMA.solution : type_of% @OMA.S_mo_387546.main := by
  intro C D F G hF hG η ε _ _
  exact ⟨⟨OMA.S_mo_387546.Comparison.pairEquiv F G η ε⟩,
    ⟨OMA.S_mo_387546.Comparison.fullEquiv F G η ε hF hG⟩⟩
