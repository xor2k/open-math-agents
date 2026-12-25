import OMAStatements.S_mo_308970
import Mathlib

open CategoryTheory AlgebraicGeometry Limits Opposite OMA.S_mo_308970

universe u' v' w₁ w₂

namespace Aux308970

section affine

variable (X : Scheme.{u'}) [IsAffine X]

/-- X over itself -/
def one : (SmAff X).FullSubcategory := ⟨Over.mk (𝟙 X), ⟨(inferInstance : IsAffine X), (inferInstance : Smooth (𝟙 X))⟩⟩

theorem term_uniq (S : Over X) (a b : S ⟶ Over.mk (𝟙 X)) : a = b := by
  ext1
  have h1 := Over.w a
  have h2 := Over.w b
  simp only [Over.mk_hom, Over.mk_left, Category.comp_id] at h1 h2
  exact h1.trans h2.symm

def toOne (f : (Aff X).FullSubcategory) : f ⟶ (incl X).obj (one X) := 
  ObjectProperty.homMk (Over.homMk f.obj.hom (Category.comp_id _) : f.obj ⟶ Over.mk (𝟙 X))

theorem part1a (f : (Aff X).FullSubcategory) :
    ∃ Z : StructuredArrow f (incl X), Nonempty (IsTerminal Z) ∧ IsIso Z.right.obj.hom := by
  refine ⟨StructuredArrow.mk (toOne X f), ⟨IsTerminal.ofUniqueHom (fun W => StructuredArrow.homMk
    (ObjectProperty.homMk (Over.homMk W.right.obj.hom (Category.comp_id _) : W.right.obj ⟶ Over.mk (𝟙 X)) :
      W.right ⟶ one X) ?_) ?_⟩, (inferInstance : IsIso (𝟙 X))⟩
  · apply ObjectProperty.hom_ext
    exact term_uniq X _ (_ : _ ⟶ Over.mk (𝟙 X)) _
  · intro W m
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact term_uniq X _ (_ : _ ⟶ Over.mk (𝟙 X)) _

theorem part1b : (incl X).Final := by
  refine ⟨fun f => ?_⟩
  obtain ⟨Z, ⟨hZ⟩, -⟩ := part1a X f
  haveI : Nonempty (StructuredArrow f (incl X)) := ⟨Z⟩
  exact zigzag_isConnected fun a b => (Zigzag.of_hom (hZ.from a)).trans (Zigzag.of_inv (hZ.from b))

end affine

theorem part2 (X : Scheme.{u'}) : (∃ T : (Aff X).FullSubcategory, Nonempty (IsTerminal T)) ↔ IsAffine X := by
  constructor
  · rintro ⟨T, ⟨hT⟩⟩
    let t : T.obj.left ⟶ X := T.obj.hom
    haveI : IsAffine T.obj.left := T.property
    -- maps from affine schemes
    have hex : ∀ (U : Scheme.{u'}) [IsAffine U] (f : U ⟶ X), ∃ g : U ⟶ T.obj.left, g ≫ t = f := by
      intro U hU f
      let A : (Aff X).FullSubcategory := ⟨Over.mk f, hU⟩
      exact ⟨(hT.from A).hom.left, Over.w (hT.from A).hom⟩
    have huniq : ∀ (U : Scheme.{u'}) [IsAffine U] (g h : U ⟶ T.obj.left), g ≫ t = h ≫ t → g = h := by
      intro U hU g h hgh
      let A : (Aff X).FullSubcategory := ⟨Over.mk (h ≫ t), hU⟩
      let g' : A ⟶ T := ObjectProperty.homMk (Over.homMk g hgh)
      let h' : A ⟶ T := ObjectProperty.homMk (Over.homMk h rfl)
      exact congrArg (fun z : A ⟶ T => z.hom.left) (hT.hom_ext g' h')
    have huniq' : ∀ (U : Scheme.{u'}) (g h : U ⟶ T.obj.left), g ≫ t = h ≫ t → g = h := by
      intro U g h hgh
      apply U.affineCover.hom_ext
      intro i
      apply huniq
      rw [Category.assoc, Category.assoc, hgh]
    choose g hg using fun i => hex (X.affineCover.X i) (X.affineCover.f i)
    let s : X ⟶ T.obj.left := X.affineCover.glueMorphisms g (by
      intro i j
      apply huniq'
      rw [Category.assoc, Category.assoc, hg, hg]
      exact pullback.condition)
    have hs : s ≫ t = 𝟙 X := by
      apply X.affineCover.hom_ext
      intro i
      rw [← Category.assoc, X.affineCover.ι_glueMorphisms, hg, Category.comp_id]
    have hs' : t ≫ s = 𝟙 _ := by
      apply huniq'
      rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
    haveI : IsIso s := ⟨t, hs, hs'⟩
    exact IsAffine.of_isIso s
  · intro hX
    refine ⟨(incl X).obj (one X), ⟨IsTerminal.ofUniqueHom (toOne X) ?_⟩⟩
    intro W m
    apply ObjectProperty.hom_ext
    exact term_uniq X _ (_ : _ ⟶ Over.mk (𝟙 X)) _

section descent

variable {E : Type v'} [Category.{w₂} E] {J : GrothendieckTopology E} {P : ObjectProperty E} (ha : HasAtlas J P)
  (hb : HasCommonRefinements J P) {F : Eᵒᵖ ⥤ Type w₁} (hF : Presieve.IsSheaf J F)

/-- the sieve of all maps from objects which map to P -/
def loc (P : ObjectProperty E) (T : E) : Sieve T where
  arrows T' _ := ∃ S, P S ∧ Nonempty (T' ⟶ S)
  downward_closed := by
    rintro Y Z f ⟨S, hS, ⟨a⟩⟩ g
    exact ⟨S, hS, ⟨g ≫ a⟩⟩

include ha in
theorem loc_mem (T : E) : loc P T ∈ J T := by
  obtain ⟨R, hR, h⟩ := ha T
  exact J.superset_covering (fun T' f hf => h T' f hf) hR

theorem fmap {A B C : E} (f : A ⟶ B) (g : B ⟶ C) (x : F.obj (op C)) : F.map (f ≫ g).op x = F.map f.op (F.map g.op x) := by
  rw [op_comp, F.map_comp]
  rfl

include hb hF in
theorem indep (z : (P.ι.op ⋙ F).sections) {T S₁ S₂ : E} (h₁ : P S₁) (h₂ : P S₂) (a₁ : T ⟶ S₁) (a₂ : T ⟶ S₂) :
    F.map a₁.op (z.1 (op ⟨S₁, h₁⟩)) = F.map a₂.op (z.1 (op ⟨S₂, h₂⟩)) := by
  obtain ⟨R, hR, h⟩ := hb T S₁ S₂ a₁ a₂ h₁ h₂
  apply (hF R hR).isSeparatedFor.ext
  intro T' f hf
  obtain ⟨S, c, q₁, q₂, hS, e₁, e₂⟩ := h T' f hf
  have k₁ : F.map q₁.op (z.1 (op ⟨S₁, h₁⟩)) = z.1 (op ⟨S, hS⟩) :=
    z.2 (Quiver.Hom.op (ObjectProperty.homMk q₁ : (⟨S, hS⟩ : P.FullSubcategory) ⟶ ⟨S₁, h₁⟩))
  have k₂ : F.map q₂.op (z.1 (op ⟨S₂, h₂⟩)) = z.1 (op ⟨S, hS⟩) :=
    z.2 (Quiver.Hom.op (ObjectProperty.homMk q₂ : (⟨S, hS⟩ : P.FullSubcategory) ⟶ ⟨S₂, h₂⟩))
  rw [← fmap, ← fmap, e₁, e₂, fmap, fmap, k₁, k₂]

include ha hb hF in
theorem descent : Function.Bijective (restrictSections P.ι F) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext T
    apply (hF _ (loc_mem ha T.unop)).isSeparatedFor.ext
    rintro T' f ⟨S, hS, ⟨a⟩⟩
    have h1 : x.1 (op S) = y.1 (op S) := congrFun (congrArg Subtype.val hxy) (op ⟨S, hS⟩)
    have h2 : ∀ x : F.sections, F.map f.op (x.1 T) = F.map a.op (x.1 (op S)) := fun x => (x.2 f.op).trans (x.2 a.op).symm
    rw [h2, h2, h1]
  · intro z
    let fam : ∀ T : E, Presieve.FamilyOfElements F (loc P T).arrows := fun T T' f hf =>
      F.map hf.choose_spec.2.some.op (z.1 (op ⟨hf.choose, hf.choose_spec.1⟩))
    have hfam : ∀ (T T' : E) (f : T' ⟶ T) (hf : loc P T f) (S : E) (hS : P S) (a : T' ⟶ S),
        fam T f hf = F.map a.op (z.1 (op ⟨S, hS⟩)) := fun T T' f hf S hS a => indep hb hF z _ _ _ _
    have hcomp : ∀ T, (fam T).Compatible := by
      intro T Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
      obtain ⟨S₁, hS₁, ⟨a₁⟩⟩ := id h₁
      obtain ⟨S₂, hS₂, ⟨a₂⟩⟩ := id h₂
      rw [hfam T Y₁ f₁ h₁ S₁ hS₁ a₁, hfam T Y₂ f₂ h₂ S₂ hS₂ a₂, ← fmap, ← fmap]
      exact indep hb hF z _ _ _ _
    choose x hx _ using fun T => hF _ (loc_mem ha T) (fam T) (hcomp T)
    have hx' : ∀ (T T' : E) (f : T' ⟶ T) (S : E) (hS : P S) (a : T' ⟶ S),
        F.map f.op (x T) = F.map a.op (z.1 (op ⟨S, hS⟩)) := fun T T' f S hS a =>
      (hx T f ⟨S, hS, ⟨a⟩⟩).trans (hfam T T' f _ S hS a)
    refine ⟨⟨fun T => x T.unop, ?_⟩, ?_⟩
    · intro T₁ T₂ g
      apply (hF _ (loc_mem ha T₂.unop)).isSeparatedFor.ext
      rintro T' f ⟨S, hS, ⟨a⟩⟩
      rw [hx' _ _ f S hS a]
      have h1 := hx' T₁.unop T' (f ≫ g.unop) S hS a
      rw [fmap] at h1
      exact h1
    · apply Subtype.ext
      funext T
      have h1 := hx' T.unop.obj T.unop.obj (𝟙 _) T.unop.obj T.unop.property (𝟙 _)
      rw [op_id, F.map_id] at h1
      exact h1

end descent

section schemes

variable (X : Scheme.{u'})

theorem over_mem {T : Over X} (R : Sieve T) {Z : Scheme.{u'}} (𝓤 : Z.OpenCover) (g : T.left ⟶ Z)
    (h : ∀ (T' : Scheme.{u'}) (f : T' ⟶ T.left) (i : 𝓤.I₀) (b : T' ⟶ 𝓤.X i), b ≫ 𝓤.f i = f ≫ g →
      R (Over.homMk f : Over.mk (f ≫ T.hom) ⟶ T)) : R ∈ Scheme.zariskiTopology.over X T := by
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.zariskiTopology.superset_covering ?_ (Scheme.zariskiTopology.pullback_stable g 𝓤.mem_grothendieckTopology)
  intro T' f hf
  rw [Sieve.overEquiv_iff]
  obtain ⟨W, b, c, hc, hbc⟩ := hf
  obtain ⟨i⟩ := hc
  exact h T' f i b hbc

/-- a class of affine schemes over X which contains the affine opens of X and is closed under affine opens in fibre products
over X -/
theorem atlas (P : ObjectProperty (Over X)) (h : ∀ (U : Scheme.{u'}) [IsAffine U] (j : U ⟶ X) [IsOpenImmersion j], P (Over.mk j)) :
    HasAtlas (Scheme.zariskiTopology.over X) P := by
  intro T
  refine ⟨loc P T, over_mem X _ X.affineCover T.hom ?_, fun T' f hf => hf⟩
  intro T' f i b hb
  exact ⟨Over.mk (X.affineCover.f i), h _ _, ⟨Over.homMk b hb⟩⟩

theorem refine_ (P : ObjectProperty (Over X)) (h : ∀ (S₁ S₂ : Over X), P S₁ → P S₂ → ∀ (U : Scheme.{u'}) [IsAffine U]
    (j : U ⟶ pullback S₁.hom S₂.hom) [IsOpenImmersion j], P (Over.mk (j ≫ pullback.fst _ _ ≫ S₁.hom))) :
    HasCommonRefinements (Scheme.zariskiTopology.over X) P := by
  intro T S₁ S₂ a₁ a₂ h₁ h₂
  let Z := pullback S₁.hom S₂.hom
  let R : Sieve T :=
    { arrows := fun T' f => ∃ (S : Over X) (c : T' ⟶ S) (q₁ : S ⟶ S₁) (q₂ : S ⟶ S₂),
        P S ∧ f ≫ a₁ = c ≫ q₁ ∧ f ≫ a₂ = c ≫ q₂
      downward_closed := by
        rintro Y Y' f ⟨S, c, q₁, q₂, hS, e₁, e₂⟩ g
        exact ⟨S, g ≫ c, q₁, q₂, hS, by rw [Category.assoc, e₁, Category.assoc], by rw [Category.assoc, e₂, Category.assoc]⟩ }
  let g : T.left ⟶ Z := pullback.lift a₁.left a₂.left ((Over.w a₁).trans (Over.w a₂).symm)
  refine ⟨R, over_mem X R Z.affineCover g ?_, fun T' f hf => hf⟩
  intro T' f i b hb
  have hg₁ : g ≫ pullback.fst _ _ = a₁.left := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = a₂.left := pullback.lift_snd _ _ _
  refine ⟨Over.mk (Z.affineCover.f i ≫ pullback.fst _ _ ≫ S₁.hom), Over.homMk b ?_, Over.homMk (Z.affineCover.f i ≫ pullback.fst _ _) ?_,
    Over.homMk (Z.affineCover.f i ≫ pullback.snd _ _) ?_, h S₁ S₂ h₁ h₂ _ _, ?_, ?_⟩
  · change b ≫ Z.affineCover.f i ≫ pullback.fst _ _ ≫ S₁.hom = f ≫ T.hom
    rw [← Category.assoc, hb, Category.assoc, ← Category.assoc g, hg₁, Over.w a₁]
  · exact Category.assoc _ _ _
  · change (Z.affineCover.f i ≫ pullback.snd _ _) ≫ S₂.hom = Z.affineCover.f i ≫ pullback.fst _ _ ≫ S₁.hom
    rw [Category.assoc, pullback.condition]
  · ext1
    change f ≫ a₁.left = b ≫ Z.affineCover.f i ≫ pullback.fst _ _
    rw [← Category.assoc b, hb, Category.assoc, hg₁]
  · ext1
    change f ≫ a₂.left = b ≫ Z.affineCover.f i ≫ pullback.snd _ _
    rw [← Category.assoc b, hb, Category.assoc, hg₂]

theorem eval_bij (F : (Over X)ᵒᵖ ⥤ Type w₁) : Function.Bijective (evalSections F (Over.mk (𝟙 X))) := by
  let t : ∀ S : Over X, S ⟶ Over.mk (𝟙 X) := fun S => Over.homMk S.hom (Category.comp_id _)
  have ht : ∀ {S S' : Over X} (f : S ⟶ S'), f ≫ t S' = t S := by
    intro S S' f
    ext1
    exact Over.w f
  constructor
  · intro x y h
    apply Subtype.ext
    funext T
    rw [← x.2 (t T.unop).op, ← y.2 (t T.unop).op]
    exact congrArg _ h
  · intro z
    refine ⟨⟨fun T => F.map (t T.unop).op z, ?_⟩, ?_⟩
    · intro T T' f
      have h1 := fmap (F := F) f.unop (t T.unop) z
      rw [ht] at h1
      exact h1.symm
    · have : t (Over.mk (𝟙 X)) = 𝟙 _ := by
        ext1
        rfl
      change F.map (t (Over.mk (𝟙 X))).op z = z
      rw [this, op_id, F.map_id]
      rfl

theorem bij_aff (F : (Over X)ᵒᵖ ⥤ Type w₁) (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over X) F) :
    Function.Bijective (restrictSections (Aff X).ι F) :=
  descent (atlas X _ fun U hU j _ => hU) (refine_ X _ fun S₁ S₂ _ _ U hU j _ => hU) hF

theorem bij_smooth (F : (Over X)ᵒᵖ ⥤ Type w₁) (hF : Presieve.IsSheaf (Scheme.zariskiTopology.over X) F) :
    Function.Bijective (restrictSections (SmAff X).ι F) := by
  refine descent (atlas X _ fun U hU j _ => ⟨hU, (inferInstance : Smooth j)⟩) (refine_ X _ ?_) hF
  intro S₁ S₂ h₁ h₂ U hU j _
  haveI : Smooth S₁.hom := h₁.2
  haveI : Smooth S₂.hom := h₂.2
  exact ⟨hU, (inferInstance : Smooth (j ≫ pullback.fst S₁.hom S₂.hom ≫ S₁.hom))⟩

end schemes

end Aux308970

open Aux308970 in
theorem OMA.solution : type_of% @OMA.S_mo_308970.main := by
  refine ⟨fun X _ => ⟨part1a X, part1b X⟩, part2, fun E _ J P ha hb F hF => descent ha hb hF, fun X F hF => ?_⟩
  refine ⟨eval_bij X F, bij_aff X F hF, bij_smooth X F hF, ?_⟩
  have h : Function.Bijective (restrictSections (incl X) ((Aff X).ι.op ⋙ F) ∘ restrictSections (Aff X).ι F) :=
    bij_smooth X F hF
  exact (Function.Bijective.of_comp_iff _ (bij_aff X F hF)).1 h
