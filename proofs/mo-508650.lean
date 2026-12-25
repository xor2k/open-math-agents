import OMAStatements.S_mo_508650
import Mathlib

namespace OMA_Helpers
open CategoryTheory Bicategory Pseudofunctor.StrongTrans OMA.S_mo_508650 Opposite
universe w v u w' v' u'

section
variable {K : Type u} [Bicategory.{w, v} K]

lemma wr_eq {a b c : K} (h : b ⟶ c) (k : c ⟶ b) (i : h ≫ k ≅ 𝟙 b) {f g : a ⟶ b} (x : f ⟶ g) :
    x = (ρ_ f).inv ≫ f ◁ i.inv ≫ (α_ f h k).inv ≫ (x ▷ h) ▷ k ≫ (α_ g h k).hom ≫
      g ◁ i.hom ≫ (ρ_ g).hom := by
  have h1 : f ◁ i.inv ≫ x ▷ (h ≫ k) ≫ g ◁ i.hom = x ▷ 𝟙 b := by
    rw [← whisker_exchange, ← whiskerLeft_comp_assoc]; simp
  have h2 : (α_ f h k).inv ≫ (x ▷ h) ▷ k ≫ (α_ g h k).hom = x ▷ (h ≫ k) := by simp
  rw [reassoc_of% h2, reassoc_of% h1]; simp

lemma wl_eq {a b c : K} (e : a ⟶ b) (k : b ⟶ a) (i : k ≫ e ≅ 𝟙 b) {f g : b ⟶ c} (x : f ⟶ g) :
    x = (λ_ f).inv ≫ i.inv ▷ f ≫ (α_ k e f).hom ≫ k ◁ (e ◁ x) ≫ (α_ k e g).inv ≫
      i.hom ▷ g ≫ (λ_ g).hom := by
  have h1 : i.inv ▷ f ≫ (k ≫ e) ◁ x ≫ i.hom ▷ g = 𝟙 b ◁ x := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc]; simp
  have h2 : (α_ k e f).hom ≫ k ◁ (e ◁ x) ≫ (α_ k e g).inv = (k ≫ e) ◁ x := by simp
  rw [reassoc_of% h2, reassoc_of% h1]; simp

lemma wl_iso {a b c : K} {h h' : a ⟶ b} (i : h ≅ h') {f g : b ⟶ c} (x y : f ⟶ g)
    (H : h ◁ x = h ◁ y) : h' ◁ x = h' ◁ y := by
  rw [← cancel_epi (i.hom ▷ f), ← whisker_exchange, ← whisker_exchange, H]

variable {K' : Type u'} [Bicategory.{w', v'} K']

theorem invariance (P : Pseudofunctor K K') (hP : IsBiequivalence P) (hd : DiscreteDetects K') :
    DiscreteDetects K := by
  intro X Y f g a b H
  have inj : ∀ {X Y : K} {f g : X ⟶ Y} (a b : f ⟶ g), P.map₂ a = P.map₂ b → a = b := by
    intro X Y f g a b h
    have := hP.1 X Y
    exact (P.mapFunctor X Y).map_injective h
  apply inj
  apply hd
  intro D' h' hD'
  obtain ⟨D, ⟨e⟩⟩ := hP.2 D'
  have hD : IsDiscreteObj D := by
    intro Z p q
    refine ⟨⟨fun x y => inj _ _ ?_⟩, fun x => ?_⟩
    · have := (hD' _ (P.map p ≫ e.hom) (P.map q ≫ e.hom)).1
      rw [wr_eq e.hom e.inv e.unit.symm (P.map₂ x), wr_eq e.hom e.inv e.unit.symm (P.map₂ y),
        Subsingleton.elim (P.map₂ x ▷ e.hom) (P.map₂ y ▷ e.hom)]
    · have := (hD' _ (P.map p ≫ e.hom) (P.map q ≫ e.hom)).2 (P.map₂ x ▷ e.hom)
      have h2 : IsIso (P.map₂ x) := by
        rw [wr_eq e.hom e.inv e.unit.symm (P.map₂ x)]
        infer_instance
      have := hP.1 Z D
      have : IsIso ((P.mapFunctor Z D).map x) := h2
      exact isIso_of_reflects_iso x (P.mapFunctor Z D)
  have := hP.1 D X
  let h : D ⟶ X := (P.mapFunctor D X).objPreimage (e.hom ≫ h')
  let i : P.map h ≅ e.hom ≫ h' := (P.mapFunctor D X).objObjPreimageIso (e.hom ≫ h')
  have h1 : P.map h ◁ P.map₂ a = P.map h ◁ P.map₂ b := by
    have := congrArg P.map₂ (H D h hD)
    simpa [P.map₂_whisker_left] using this
  have h2 := wl_iso i _ _ h1
  have h3 : e.hom ◁ (h' ◁ P.map₂ a) = e.hom ◁ (h' ◁ P.map₂ b) := by
    simpa using h2
  rw [wl_eq e.hom e.inv e.counit (h' ◁ P.map₂ a), h3, ← wl_eq e.hom e.inv e.counit]

end

section
variable {B : Type u} [Bicategory.{w, v} B] {K : Type u'} [Bicategory.{w', v'} K]
    (F : Pseudofunctor B K)

lemma N1 {a b c : B} {h k : a ⟶ b} (η : h ⟶ k) (g : b ⟶ c) :
    F.map₂ (η ▷ g) ≫ (F.mapComp k g).hom = (F.mapComp h g).hom ≫ F.map₂ η ▷ F.map g := by simp

lemma N2 {a b c : B} (h : a ⟶ b) {f g : b ⟶ c} (η : f ⟶ g) :
    F.map₂ (h ◁ η) ≫ (F.mapComp h g).hom = (F.mapComp h f).hom ≫ F.map h ◁ F.map₂ η := by simp

lemma N3 {a b : B} (h : a ⟶ b) :
    (F.mapComp h (𝟙 b)).hom ≫ F.map h ◁ (F.mapId b).hom =
      F.map₂ (ρ_ h).hom ≫ (ρ_ (F.map h)).inv ≫ 𝟙 _ := by simp

lemma N4 {a b c d : B} (h : a ⟶ b) (f : b ⟶ c) (g : c ⟶ d) :
    (F.mapComp h (f ≫ g)).hom ≫ F.map h ◁ (F.mapComp f g).hom =
      F.map₂ (α_ h f g).inv ≫ 𝟙 _ ≫ (F.mapComp (h ≫ f) g).hom ≫ 𝟙 _ ≫
        (F.mapComp h f).hom ▷ F.map g ≫ (α_ _ _ _).hom := by
  simp [F.mapComp_assoc_right_hom]

lemma tauA {a b : B} (f : a ⟶ b) (t : 𝟙 b ⟶ 𝟙 b) :
    F.map f ◁ ((F.mapId b).inv ≫ F.map₂ t ≫ (F.mapId b).hom) =
      (ρ_ (F.map f)).hom ≫ F.map₂ ((ρ_ f).inv ≫ f ◁ t ≫ (ρ_ f).hom) ≫ (ρ_ (F.map f)).inv := by
  have h : F.map₂ (ρ_ f).inv = (ρ_ (F.map f)).inv ≫ F.map f ◁ (F.mapId b).inv ≫
      (F.mapComp f (𝟙 b)).inv := by
    rw [← cancel_mono (F.map₂ (ρ_ f).hom), ← F.map₂_comp]; simp
  rw [F.map₂_comp, h]; simp

lemma tauB {a b : B} (f : a ⟶ b) (t : 𝟙 a ⟶ 𝟙 a) :
    ((F.mapId a).inv ≫ F.map₂ t ≫ (F.mapId a).hom) ▷ F.map f =
      (λ_ (F.map f)).hom ≫ F.map₂ ((λ_ f).inv ≫ t ▷ f ≫ (λ_ f).hom) ≫ (λ_ (F.map f)).inv := by
  have h : F.map₂ (λ_ f).inv = (λ_ (F.map f)).inv ≫ (F.mapId a).inv ▷ F.map f ≫
      (F.mapComp (𝟙 a) f).inv := by
    rw [← cancel_mono (F.map₂ (λ_ f).hom), ← F.map₂_comp]; simp
  rw [F.map₂_comp, h]; simp

variable {F} in
lemma tauC {G : Pseudofunctor B K} (h : F ⟶ G) (a : B) (t : 𝟙 a ⟶ 𝟙 a) :
    h.app a ◁ ((G.mapId a).inv ≫ G.map₂ t ≫ (G.mapId a).hom) =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ((F.mapId a).inv ≫ F.map₂ t ≫ (F.mapId a).hom) ▷ h.app a ≫
        (λ_ _).hom ≫ (ρ_ _).inv := by
  have k : h.app a ◁ G.map₂ t = (h.naturality (𝟙 a)).inv ≫ F.map₂ t ▷ h.app a ≫
      (h.naturality (𝟙 a)).hom := by
    rw [h.naturality_naturality]; simp
  rw [whiskerLeft_comp, whiskerLeft_comp, k, naturality_id_inv, naturality_id_hom]
  simp

end

lemma isIso_mod {B : Type} [Bicategory.{0, 0} B] {F G : Psh B} {f g : F ⟶ G} (a : f ⟶ g)
    (h : ∀ b x, IsIso ((a.as.app b).toNatTrans.app x)) : IsIso a := by
  have h' : ∀ b, IsIso (a.as.app b) := fun b =>
    (Cat.Hom.isoMk (@asIso _ _ _ _ (a.as.app b).toNatTrans
      (NatIso.isIso_of_isIso_app _))).isIso_hom
  exact (isoMk (fun b => asIso (a.as.app b)) (fun f => a.as.naturality f)).isIso_hom

/-- Representables on a one-dimensional site are discrete. -/
lemma yon_disc (C : Type) [Category.{0} C] (c : LocallyDiscrete C) :
    IsDiscreteObj (K := Psh (LocallyDiscrete C)) (yoneda₀ c) := by
  intro X f g
  have key : ∀ b, ∀ x y : ((yoneda₀ c).obj b : Cat.{0,0}), Subsingleton (x ⟶ y) := by
    intro b x y
    change Subsingleton (Discrete.mk _ ⟶ Discrete.mk _)
    infer_instance
  refine ⟨⟨fun a b => ?_⟩, fun a => isIso_mod a fun b x => ?_⟩
  · ext b x
    exact (key _ _ _).elim _ _
  · generalize (a.as.app b).toNatTrans.app x = m
    revert m
    generalize (f.app b).toFunctor.obj x = p
    generalize (g.app b).toFunctor.obj x = q
    intro m
    change (unop b ⟶ c) at p
    change (unop b ⟶ c) at q
    change p ⟶ q at m
    change IsIso m
    infer_instance

/-- Components of the Yoneda map. -/
def yonApp {B : Type} [Bicategory.{0, 0} B] (F : Psh B) (c : B) (x : F.obj (op c)) (a : Bᵒᵖ) :
    (yoneda₀ c : Psh B).obj a ⟶ F.obj a :=
  Functor.toCatHom
    { obj := fun h : unop a ⟶ c => (F.map h.op).toFunctor.obj x
      map := fun η => (F.map₂ (Bicategory.Opposite.op2 η)).toNatTrans.app x
      map_id := fun h => by simp
      map_comp := fun p q => by simp }

/-- The map from a representable given by an object of a presheaf. -/
def yon {B : Type} [Bicategory.{0, 0} B] (F : Psh B) (c : B) (x : F.obj (op c)) :
    (yoneda₀ c : Psh B) ⟶ F where
  app a := yonApp F c x a
  naturality {a b} g := Cat.Hom.isoMk (NatIso.ofComponents
    (fun h : unop a ⟶ c => (Cat.Hom.toNatIso (F.mapComp h.op g)).app x) (by
      intro h k η
      exact congrArg (fun t => t.toNatTrans.app x) (N1 F (Bicategory.Opposite.op2 η) g)))
  naturality_naturality {a b f g} η := by
    ext h
    exact congrArg (fun t => t.toNatTrans.app x) (N2 F (Quiver.Hom.op h) η)
  naturality_id a := by
    ext h
    exact congrArg (fun t => t.toNatTrans.app x) (N3 F (Quiver.Hom.op h))
  naturality_comp {a b c} f g := by
    ext h
    exact congrArg (fun t => t.toNatTrans.app x) (N4 F (Quiver.Hom.op h) f g)

lemma part1 (C : Type) [Category.{0} C] : DiscreteDetects (Psh (LocallyDiscrete C)) := by
  intro F G f g a b H
  ext c x
  have h := H _ (yon F (unop c) ((F.map (𝟙 c)).toFunctor.obj x)) (yon_disc C _)
  have h1 : (a.as.app c).toNatTrans.app
        ((F.map (𝟙 c)).toFunctor.obj ((F.map (𝟙 c)).toFunctor.obj x)) =
      (b.as.app c).toNatTrans.app
        ((F.map (𝟙 c)).toFunctor.obj ((F.map (𝟙 c)).toFunctor.obj x)) :=
    congrArg (fun t => (t.as.app c).toNatTrans.app (𝟙 (unop c))) h
  let i : (F.map (𝟙 c)).toFunctor.obj ((F.map (𝟙 c)).toFunctor.obj x) ≅ x :=
    (Cat.Hom.toNatIso (F.mapId c)).app _ ≪≫ (Cat.Hom.toNatIso (F.mapId c)).app x
  rw [← cancel_epi ((f.app c).toFunctor.map i.hom), NatTrans.naturality, NatTrans.naturality, h1]

/-- The 2-cell 1. -/
def t1 (a : Ptᵒᵖ) : 𝟙 a ⟶ 𝟙 a :=
  Bicategory.Opposite.op2 (a := unop a) (b := unop a) (f := Pt.Cell.one) (g := Pt.Cell.one) (1 : ℕ)

lemma t1_nat {a b : Ptᵒᵖ} (f : a ⟶ b) :
    (ρ_ f).inv ≫ f ◁ t1 b ≫ (ρ_ f).hom = (λ_ f).inv ≫ t1 a ▷ f ≫ (λ_ f).hom := rfl

/-- The action of the 2-cell 1 as a 2-cell on the identity of a presheaf. -/
def tau (F : Psh Pt) : 𝟙 F ⟶ 𝟙 F where
  as :=
  { app := fun a => (F.mapId a).inv ≫ F.map₂ (t1 a) ≫ (F.mapId a).hom
    naturality := fun {a b} f => by
      have h1 := tauA F f (t1 b)
      have h2 := tauB F f (t1 a)
      rw [t1_nat] at h1
      have h3 : F.map f ◁ ((F.mapId b).inv ≫ F.map₂ (t1 b) ≫ (F.mapId b).hom) ≫
          (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv = ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
          ((F.mapId a).inv ≫ F.map₂ (t1 a) ≫ (F.mapId a).hom) ▷ F.map f := by
        rw [h1, h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact h3 }

/-- The presheaf given by the monoid of natural numbers with 1 acting by 1. -/
def BN : Psh Pt where
  obj _ := Cat.of Pt.Cell
  map _ := 𝟙 _
  map₂ {a b f g} η :=
    ({ app := fun _ => (η.unop2 : ℕ), naturality := fun _ _ _ => Nat.add_comm _ _ } :
      𝟭 Pt.Cell ⟶ 𝟭 Pt.Cell).toCatHom₂
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ η := by
    ext
    exact ((Nat.zero_add _).trans (Nat.add_zero (η.unop2 : ℕ))).symm
  map₂_whisker_right η _ := by
    ext
    exact ((Nat.zero_add _).trans (Nat.add_zero (η.unop2 : ℕ))).symm
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

lemma part2 : ¬ DiscreteDetects (Psh Pt) := by
  intro H
  have h := H BN BN (𝟙 BN) (𝟙 BN) (tau BN) (𝟙 _) (fun D h hD => by
    have h0 : tau D = 𝟙 _ := (hD D (𝟙 D) (𝟙 D)).1.elim _ _
    ext1 a
    have h1 : (D.mapId a).inv ≫ D.map₂ (t1 a) ≫ (D.mapId a).hom = 𝟙 _ :=
      congrArg (fun t => t.as.app a) h0
    have h2 := tauC h a (t1 a)
    rw [h1] at h2
    refine h2.trans ?_
    simp
    rfl)
  have h3 := congrArg (fun t => (t.as.app (op Pt.pt)).toNatTrans.app Pt.Cell.one) h
  have h4 : (1 : ℕ) = 0 := h3
  exact one_ne_zero h4

lemma part4 (C : Type) [Category.{0} C] :
    ¬ ∃ P : Pseudofunctor (Psh Pt) (Psh (LocallyDiscrete C)), IsBiequivalence P :=
  fun ⟨P, hP⟩ => part2 (invariance P hP (part1 C))

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_508650.main := by
  exact ⟨fun C _ => OMA_Helpers.part1 C, OMA_Helpers.part2,
    fun K _ K' _ P hP hd => OMA_Helpers.invariance P hP hd, fun C _ => OMA_Helpers.part4 C⟩
