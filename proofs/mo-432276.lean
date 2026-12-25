import OMAStatements.S_mo_432276
import Mathlib

namespace Aux432276

open OMA.S_mo_432276
open CategoryTheory MonoidalCategory

/-! ### The obstruction -/

lemma braid_id {k D S : Type} [CommRing k] [Category.{0} D] [Preadditive D] [Linear k D]
    (A : StrictCommAlgebra k D) [Category.{0} S] [MonoidalCategory S] [SymmetricCategory S]
    (E : SymmetricEmbedding A S) (X : S) : (β_ X X).hom = 𝟙 (X ⊗ X) := by
  haveI := E.faithful
  apply E.functor.map_injective
  have h := E.symm X X
  rw [eqToHom_refl, Category.id_comp] at h
  rw [← cancel_epi (E.μ X X).hom, h, E.functor.map_id, Category.comp_id]

/-! ### Graded lines -/

section lines

variable (k : Type) [CommRing k]

/-- The graded lines `k` and `k[1]`. -/
def Line (_ : Type) : Type := ZMod 2

/-- The parity. -/
def Line.p {k : Type} (a : Line k) : ZMod 2 := a

/-- The morphisms of degree zero between two graded lines. -/
def LHom (a b : ZMod 2) : Submodule k k where
  carrier := {c | a ≠ b → c = 0}
  add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
  zero_mem' := fun _ => rfl
  smul_mem' := fun r c hc h => by rw [hc h, smul_zero]

variable {k}

/-- Composition and tensor product of morphisms. -/
def LHom.mul {a b c d e f : ZMod 2} (x : LHom k a b) (y : LHom k c d)
    (h : e ≠ f → a ≠ b ∨ c ≠ d) : LHom k e f :=
  ⟨x.1 * y.1, fun hef => by
    rcases h hef with h' | h'
    · rw [x.2 h', zero_mul]
    · rw [y.2 h', mul_zero]⟩

/-- Morphisms given by a scalar between equal objects. -/
def LHom.sc {a b : ZMod 2} (h : a = b) (c : k) : LHom k a b := ⟨c, fun h' => absurd h h'⟩

instance : Category.{0} (Line k) where
  Hom a b := LHom k a.p b.p
  id a := LHom.sc rfl 1
  comp f g := LHom.mul f g fun h => by
    by_contra h'
    push Not at h'
    exact h (h'.1.trans h'.2)
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def val {a b : Line k} (f : a ⟶ b) : k := Subtype.val (p := fun c => c ∈ LHom k a.p b.p) f

lemma hext {a b : Line k} {f g : a ⟶ b} (h : val f = val g) : f = g := Subtype.ext h

/-- The isomorphism given by a sign. -/
def scIso {a b : Line k} (h : a.p = b.p) (c : k) (hc : c * c = 1) : a ≅ b where
  hom := LHom.sc h c
  inv := LHom.sc h.symm c
  hom_inv_id := Subtype.ext hc
  inv_hom_id := Subtype.ext hc

instance : Preadditive (Line k) where
  homGroup a b := inferInstanceAs (AddCommGroup (LHom k a.p b.p))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add _ _ _)

instance : Linear k (Line k) where
  homModule a b := inferInstanceAs (Module k (LHom k a.p b.p))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc _ _ _)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm _ _ _)

/-- The tensor product of graded lines. -/
def tob (a b : Line k) : Line k := (a.p + b.p : ZMod 2)

/-- The tensor product of morphisms. -/
def tho {a b c d : Line k} (f : a ⟶ b) (g : c ⟶ d) : tob a c ⟶ tob b d :=
  LHom.mul (e := a.p + c.p) (f := b.p + d.p) f g fun h => by
    by_contra h'
    push Not at h'
    exact h (by rw [h'.1, h'.2])

/-- The tensor unit. -/
def tun : Line k := (0 : ZMod 2)

@[simp] lemma val_id (a : Line k) : val (𝟙 a) = 1 := rfl
@[simp] lemma val_comp {a b c : Line k} (f : a ⟶ b) (g : b ⟶ c) : val (f ≫ g) = val f * val g := rfl
@[simp] lemma val_tho {a b c d : Line k} (f : a ⟶ b) (g : c ⟶ d) : val (tho f g) = val f * val g :=
  rfl
@[simp] lemma val_add {a b : Line k} (f g : a ⟶ b) : val (f + g) = val f + val g := rfl
@[simp] lemma val_smul {a b : Line k} (r : k) (f : a ⟶ b) : val (r • f) = r * val f := rfl
@[simp] lemma val_zero {a b : Line k} : val (0 : a ⟶ b) = 0 := rfl
@[simp] lemma val_scIso_hom {a b : Line k} (h : a.p = b.p) (c : k) (hc : c * c = 1) :
    val (scIso h c hc).hom = c := rfl
@[simp] lemma val_scIso_inv {a b : Line k} (h : a.p = b.p) (c : k) (hc : c * c = 1) :
    val (scIso h c hc).inv = c := rfl

instance : MonoidalCategory (Line k) where
  tensorObj a b := tob a b
  whiskerLeft a _ _ f := tho (𝟙 a) f
  whiskerRight f a := tho f (𝟙 a)
  tensorHom f g := tho f g
  tensorUnit := tun
  associator a b c := scIso (add_assoc a.p b.p c.p) 1 (one_mul 1)
  leftUnitor a := scIso (zero_add a.p) 1 (one_mul 1)
  rightUnitor a := scIso (add_zero a.p) 1 (one_mul 1)
  tensorHom_def f g := hext (by simp)
  id_tensorHom_id a b := hext (by simp)
  tensorHom_comp_tensorHom f g f' g' := hext (by simp; ring)
  whiskerLeft_id a b := hext (by simp)
  id_whiskerRight a b := hext (by simp)
  associator_naturality f g h := hext (by
    change val f * val g * val h * 1 = 1 * (val f * (val g * val h)); ring)
  leftUnitor_naturality f := hext (by change 1 * val f * 1 = 1 * val f; ring)
  rightUnitor_naturality f := hext (by change val f * 1 * 1 = 1 * val f; ring)
  pentagon a b c d := hext (by change ((1 : k) * 1) * (1 * (1 * 1)) = 1 * 1; ring)
  triangle a b := hext (by change (1 : k) * (1 * 1) = 1 * 1; ring)

@[simp] lemma val_wl (a : Line k) {b c : Line k} (f : b ⟶ c) : val (a ◁ f) = val f := by
  change val (tho (𝟙 a) f) = _
  simp
@[simp] lemma val_wr {b c : Line k} (f : b ⟶ c) (a : Line k) : val (f ▷ a) = val f := by
  change val (tho f (𝟙 a)) = _
  simp
@[simp] lemma val_assoc_hom (a b c : Line k) : val (α_ a b c).hom = 1 := rfl
@[simp] lemma val_assoc_inv (a b c : Line k) : val (α_ a b c).inv = 1 := rfl

instance : MonoidalPreadditive (Line k) where
  whiskerLeft_zero := hext (by simp)
  zero_whiskerRight := hext (by simp)
  whiskerLeft_add f g := hext (by simp)
  add_whiskerRight f g := hext (by simp)

instance : MonoidalLinear k (Line k) where
  whiskerLeft_smul a _ _ r f := hext (by simp)
  smul_whiskerRight r _ _ f a := hext (by simp)

/-- The Koszul sign. -/
def sgn (k : Type) [CommRing k] (a b : ZMod 2) : k := if a = 1 ∧ b = 1 then -1 else 1

lemma sgn_sq (a b : ZMod 2) : sgn k a b * sgn k a b = 1 := by
  unfold sgn; split_ifs <;> ring

lemma sgn_comm (a b : ZMod 2) : sgn k a b = sgn k b a := by
  unfold sgn
  by_cases h1 : a = 1 <;> by_cases h2 : b = 1 <;> simp [h1, h2]

lemma sgn_add (a b c : ZMod 2) : sgn k a (b + c) = sgn k a b * sgn k a c := by
  have h : ∀ a b c : ZMod 2, (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ a = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a b c with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | rfl <;>
    simp [sgn, h01, h11]

/-- The braiding with the Koszul sign. -/
def br (a b : Line k) : a ⊗ b ≅ b ⊗ a := scIso (add_comm a.p b.p) (sgn k a.p b.p) (sgn_sq _ _)

@[simp] lemma val_br_hom (a b : Line k) : val (br a b).hom = sgn k a.p b.p := rfl
@[simp] lemma val_br_inv (a b : Line k) : val (br a b).inv = sgn k a.p b.p := rfl

lemma sgn_hom {a b : Line k} (f : a ⟶ b) (c : Line k) :
    val f * sgn k b.p c.p = sgn k a.p c.p * val f := by
  by_cases h : a.p = b.p
  · rw [h, mul_comm]
  · have : val f = 0 := Subtype.property (p := fun c => c ∈ LHom k a.p b.p) f h
    rw [this, zero_mul, mul_zero]

instance : BraidedCategory (Line k) where
  braiding := br
  braiding_naturality_right a _ _ f := hext (by
    simp only [val_comp, val_wl, val_wr, val_br_hom]
    rw [sgn_comm a.p, sgn_comm a.p, sgn_hom])
  braiding_naturality_left f c := hext (by
    simp only [val_comp, val_wl, val_wr, val_br_hom]
    rw [sgn_hom])
  hexagon_forward a b c := hext (by
    simp only [val_comp, val_wl, val_wr, val_br_hom, val_assoc_hom, one_mul, mul_one]
    exact sgn_add _ _ _)
  hexagon_reverse a b c := hext (by
    simp only [val_comp, val_wl, val_wr, val_br_hom, val_assoc_inv, one_mul, mul_one]
    rw [sgn_comm a.p c.p, sgn_comm b.p c.p, sgn_comm, mul_comm]
    exact sgn_add _ _ _)

instance : SymmetricCategory (Line k) where
  symmetry a b := hext (by
    change sgn k a.p b.p * sgn k b.p a.p = 1
    rw [sgn_comm b.p, sgn_sq])

lemma line_empty (h2 : (2 : k) ≠ 0) (D : Type) [Category.{0} D] [Preadditive D] [Linear k D]
    (A : StrictCommAlgebra k D) : IsEmpty (SymmetricEmbedding A (Line k)) := by
  refine ⟨fun E => ?_⟩
  have h := congrArg val (braid_id A E ((1 : ZMod 2) : Line k))
  have h1 : sgn k 1 1 = 1 := h
  rw [sgn, if_pos ⟨rfl, rfl⟩] at h1
  apply h2
  linear_combination -h1

end lines

/-! ### Flat objects -/

section flat

lemma loc_of_counits {C₁ C₂ : Type 1} [Category.{0} C₁] [Category.{0} C₂]
    {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
    (Φ : LocalizerMorphism W₁ W₂) (Ψ : LocalizerMorphism W₂ W₁)
    (ε₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 C₁) (ε₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C₂)
    (hε₁ : ∀ X₁, W₁ (ε₁.app X₁)) (hε₂ : ∀ X₂, W₂ (ε₂.app X₂)) :
    Φ.IsLocalizedEquivalence where
  isEquivalence := by
    have h1 : IsIso (Functor.whiskerRight ε₁ W₁.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ => Localization.inverts W₁.Q W₁ _ (hε₁ _)
    have h2 : IsIso (Functor.whiskerRight ε₂ W₂.Q) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun _ => Localization.inverts W₂.Q W₂ _ (hε₂ _)
    refine (Localization.equivalence W₁.Q W₁ W₂.Q W₂ (Φ.functor ⋙ W₂.Q)
      (Φ.localizedFunctor W₁.Q W₂.Q)
      (Ψ.functor ⋙ W₁.Q) (Ψ.localizedFunctor W₂.Q W₁.Q) ?_ ?_).isEquivalence_functor
    · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Ψ.functor W₂.Q W₁.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        (asIso (Functor.whiskerRight ε₁ W₁.Q)) ≪≫ Functor.leftUnitor _
    · exact Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (CatCommSq.iso Φ.functor W₁.Q W₂.Q _).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        (asIso (Functor.whiskerRight ε₂ W₂.Q)) ≪≫ Functor.leftUnitor _

lemma sym_loc {C₁ D : Type 1} [Category.{0} C₁] [Category.{1} D] [MonoidalCategory C₁]
    [SymmetricCategory C₁] (L : C₁ ⥤ D) (W₁ : MorphismProperty C₁) [W₁.IsMonoidal]
    [L.IsLocalization W₁] :
    ∃ (_ : MonoidalCategory D) (_ : SymmetricCategory D), Nonempty L.Braided :=
  ⟨(inferInstance : MonoidalCategory (LocalizedMonoidal L W₁ (Iso.refl (L.obj (𝟙_ C₁))))),
    (inferInstance : SymmetricCategory (LocalizedMonoidal L W₁ (Iso.refl (L.obj (𝟙_ C₁))))),
    ⟨(inferInstance : (Localization.Monoidal.toMonoidalCategory L W₁
      (Iso.refl (L.obj (𝟙_ C₁)))).Braided)⟩⟩

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
  (W : MorphismProperty C) [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] [W.RespectsIso]
  (P : ObjectProperty C) [P.IsMonoidal]

/-- The weak equivalences between flat objects. -/
abbrev WP : MorphismProperty P.FullSubcategory := W.inverseImage P.ι

lemma wp_monoidal (hf : ∀ X Y Z : C, P X → P Y → P Z → ∀ f : Y ⟶ Z, W f → W (X ◁ f)) :
    (WP W P).IsMonoidal where
  whiskerLeft X Y Z g hg := hf X.1 Y.1 Z.1 X.2 Y.2 Z.2 g.hom hg
  whiskerRight {Y Z} g hg X := by
    change W (g.hom ▷ X.1)
    have h := hf X.1 Y.1 Z.1 X.2 Y.2 Z.2 g.hom hg
    have e : g.hom ▷ X.1 = (β_ Y.1 X.1).hom ≫ X.1 ◁ g.hom ≫ (β_ Z.1 X.1).inv := by
      rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    exact MorphismProperty.RespectsIso.precomp _ _ _ (MorphismProperty.RespectsIso.postcomp _ _ _ h)

variable {W P}

lemma loc {R : C ⥤ C} (ρ : R ⟶ 𝟭 C) (hP : ∀ X, P (R.obj X)) (hW : ∀ X, W (ρ.app X)) :
    (P.ι ⋙ W.Q).IsLocalization (WP W P) := by
  have hR : ∀ {X Y : C} (f : X ⟶ Y), W f → W (R.map f) := by
    intro X Y f hf
    refine W.of_postcomp (R.map f) (ρ.app Y) (hW Y) ?_
    rw [ρ.naturality f]
    exact W.comp_mem _ _ (hW X) hf
  let Φ : LocalizerMorphism (WP W P) W := ⟨P.ι, fun _ _ _ h => h⟩
  let Ψ : LocalizerMorphism W (WP W P) := ⟨P.lift R hP, fun _ _ f h => hR f h⟩
  let ε₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 P.FullSubcategory :=
    { app := fun X => ObjectProperty.homMk (ρ.app X.1)
      naturality := fun X Y f => ObjectProperty.hom_ext _ (ρ.naturality f.hom) }
  let ε₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C :=
    { app := fun X => ρ.app X
      naturality := fun X Y f => ρ.naturality f }
  haveI := loc_of_counits Φ Ψ ε₁ ε₂ (fun X => hW X.1) hW
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization Φ W.Q

lemma flat (hf : ∀ X Y Z : C, P X → P Y → P Z → ∀ f : Y ⟶ Z, W f → W (X ◁ f))
    {R : C ⥤ C} (ρ : R ⟶ 𝟭 C) (hP : ∀ X, P (R.obj X)) (hW : ∀ X, W (ρ.app X)) :
    ∃ (_ : MonoidalCategory W.Localization) (_ : SymmetricCategory W.Localization)
        (_ : (P.ι ⋙ W.Q).Braided),
        (∀ X Y : C, Nonempty (W.Q.obj X ⊗ W.Q.obj Y ≅ W.Q.obj (R.obj X ⊗ R.obj Y))) ∧
        ∀ A : C, P A → ∀ [MonObj A] [IsCommMonObj A], ∃ _ : MonObj (W.Q.obj A),
          IsCommMonObj (W.Q.obj A) := by
  haveI := wp_monoidal W P hf
  haveI := loc ρ hP hW
  obtain ⟨m, s, ⟨b⟩⟩ := sym_loc (P.ι ⋙ W.Q) (WP W P)
  refine ⟨m, s, b, fun X Y => ?_, fun A hA _ _ => ?_⟩
  · haveI := Localization.inverts W.Q W _ (hW X)
    haveI := Localization.inverts W.Q W _ (hW Y)
    let X' : P.FullSubcategory := ⟨R.obj X, hP X⟩
    let Y' : P.FullSubcategory := ⟨R.obj Y, hP Y⟩
    exact ⟨((asIso (W.Q.map (ρ.app X))).symm ⊗ᵢ (asIso (W.Q.map (ρ.app Y))).symm) ≪≫
      Functor.Monoidal.μIso (P.ι ⋙ W.Q) X' Y'⟩
  · let A' : P.FullSubcategory := ⟨A, hA⟩
    let i1 : MonObj A' :=
      { one := ObjectProperty.homMk (MonObj.one : 𝟙_ C ⟶ A)
        mul := ObjectProperty.homMk (MonObj.mul : A ⊗ A ⟶ A)
        one_mul := ObjectProperty.hom_ext _ (MonObj.one_mul A)
        mul_one := ObjectProperty.hom_ext _ (MonObj.mul_one A)
        mul_assoc := ObjectProperty.hom_ext _ (MonObj.mul_assoc A) }
    let i2 : IsCommMonObj A' := ⟨ObjectProperty.hom_ext _ (IsCommMonObj.mul_comm A)⟩
    let M : CommMon W.Localization := (P.ι ⋙ W.Q).mapCommMon.obj ⟨A'⟩
    exact ⟨M.mon, M.comm⟩

end flat

end Aux432276

open OMA.S_mo_432276 Aux432276 CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_432276.main := by
  refine ⟨fun k D S _ _ _ _ A _ _ _ E X => braid_id A E X, fun k _ h2 => ?_, ?_⟩
  · exact ⟨Line k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fun D _ _ _ A => line_empty h2 D A⟩
  · intro C _ _ _ W _ _ _ P _ hf R ρ hP hW
    exact flat hf ρ hP hW
