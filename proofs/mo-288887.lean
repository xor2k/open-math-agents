import OMAStatements.S_mo_288887
import Mathlib

open OMA.S_mo_288887 CategoryTheory
open CategoryTheory.Localization.Construction (LocQuiver ιPaths ψ₁ ψ₂)

universe u v u' v'

section
variable {C : Type u} [Category.{v} C]

lemma law_main (W : MorphismProperty C) (left : Bool) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    Law left ((incl W left).map f) (reverse W left f hf) := by
  cases left
  · simp only [Law, Bool.false_eq_true, ↓reduceIte, incl, reverse]
    rw [← CategoryTheory.Functor.map_comp]
    rw [CategoryTheory.Quotient.sound _ (Relations.rightInv f hf rfl), CategoryTheory.Functor.map_id]
  · simp only [Law, ↓reduceIte, incl, reverse]
    rw [← CategoryTheory.Functor.map_comp]
    rw [CategoryTheory.Quotient.sound _ (Relations.leftInv f hf rfl), CategoryTheory.Functor.map_id]

variable {D : Type u'} [Category.{v'} D]

def liftPaths (W : MorphismProperty C) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)) : Paths (LocQuiver W) ⥤ D :=
  Paths.lift
    { obj := fun X => F.obj X.obj
      map := by
        intro X Y
        rintro (f | ⟨g, hg⟩)
        · exact F.map f
        · exact r g hg }

lemma lp1 (W : MorphismProperty C) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)) {X Y : C} (f : X ⟶ Y) :
    (liftPaths W F r).map (ψ₁ W f) = F.map f :=
  Paths.lift_toPath _ _

lemma lp2 (W : MorphismProperty C) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (liftPaths W F r).map (ψ₂ W f hf) = r f hf :=
  Paths.lift_toPath _ _

def liftAdj (W : MorphismProperty C) (left : Bool) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) :
    Adjoin W left ⥤ D :=
  CategoryTheory.Quotient.lift (Relations W left) (liftPaths W F r) (by
    rintro ⟨X⟩ ⟨Y⟩ f₁ f₂ rel
    rcases rel with ⟨⟩ | ⟨f, g⟩ | ⟨f, hf, h⟩ | ⟨f, hf, h⟩
    · exact (lp1 W F r (𝟙 _)).trans ((F.map_id _).trans ((liftPaths W F r).map_id _).symm)
    · have h := (liftPaths W F r).map_comp (ψ₁ W f) (ψ₁ W g)
      rw [lp1, lp1] at h
      exact (lp1 W F r _).trans ((F.map_comp _ _).trans h.symm)
    · subst h
      have := hr f hf
      simp only [Law, ↓reduceIte] at this
      have h := (liftPaths W F r).map_comp (ψ₁ W f) (ψ₂ W f hf)
      rw [lp1, lp2] at h
      exact h.trans (this.trans ((liftPaths W F r).map_id _).symm)
    · subst h
      have := hr f hf
      simp only [Law, Bool.false_eq_true, ↓reduceIte] at this
      have h := (liftPaths W F r).map_comp (ψ₂ W f hf) (ψ₁ W f)
      rw [lp1, lp2] at h
      exact h.trans (this.trans ((liftPaths W F r).map_id _).symm))


lemma liftAdj_incl (W : MorphismProperty C) (left : Bool) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) :
    incl W left ⋙ liftAdj W left F r hr = F := by
  refine CategoryTheory.Functor.ext (fun X => rfl) (fun X Y f => ?_)
  exact (lp1 W F r f).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

lemma liftAdj_reverse (W : MorphismProperty C) (left : Bool) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf))
    {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (liftAdj W left F r hr).map (reverse W left f hf) = r f hf :=
  lp2 W F r f hf

lemma uniq_adjoin (W : MorphismProperty C) (left : Bool) (G₁ G₂ : Adjoin W left ⥤ D)
    (h : incl W left ⋙ G₁ = incl W left ⋙ G₂)
    (h2 : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), G₁.map (reverse W left f hf) =
      eqToHom (Functor.congr_obj h Y) ≫ G₂.map (reverse W left f hf) ≫
        eqToHom (Functor.congr_obj h X).symm) : G₁ = G₂ := by
  apply CategoryTheory.Quotient.lift_unique'
  refine Paths.ext_functor ?_ ?_
  · funext X
    exact Functor.congr_obj h X.obj
  · rintro ⟨X⟩ ⟨Y⟩ (f | ⟨g, hg⟩)
    · exact Functor.congr_hom h f
    · exact h2 g hg

theorem part2 (W : MorphismProperty C) (left : Bool) (D : Type u') [Category.{v'} D] :
    OneSidedUniversal W left D := by
  intro F r hr
  refine ⟨liftAdj W left F r hr, ⟨liftAdj_incl W left F r hr, ?_⟩, ?_⟩
  · intro X Y f hf
    exact (liftAdj_reverse W left F r hr f hf).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  · rintro G ⟨h, h2⟩
    refine uniq_adjoin W left G _ (h.trans (liftAdj_incl W left F r hr).symm) ?_
    intro X Y f hf
    rw [h2, liftAdj_reverse]
    rfl


end

section Part3
variable {C : Type u} [Category.{v} C]

lemma key (W : MorphismProperty C) (left : Bool) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (incl (W.strictMap (incl W left)) (!left)).map ((incl W left).map f) ≫
        (incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf) = 𝟙 _ ∧
    (incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf) ≫
        (incl (W.strictMap (incl W left)) (!left)).map ((incl W left).map f) = 𝟙 _ ∧
    reverse (W.strictMap (incl W left)) (!left) ((incl W left).map f)
        (MorphismProperty.map_mem_strictMap _ _ f hf) =
      (incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf) := by
  have A := law_main W left f hf
  have B := law_main (W.strictMap (incl W left)) (!left) _
    (MorphismProperty.map_mem_strictMap _ _ f hf)
  cases left
  · simp only [Law, Bool.false_eq_true, ↓reduceIte] at A
    replace B : (incl (W.strictMap (incl W false)) true).map ((incl W false).map f) ≫
        reverse (W.strictMap (incl W false)) true ((incl W false).map f)
          (MorphismProperty.map_mem_strictMap _ _ f hf) = 𝟙 _ := by
      have := B; simp only [Law, Bool.not_false, ↓reduceIte] at this; exact this
    show _ ∧ _ ∧ reverse (W.strictMap (incl W false)) true ((incl W false).map f)
        (MorphismProperty.map_mem_strictMap _ _ f hf) = _
    have A' := congrArg (incl (W.strictMap (incl W false)) true).map A
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at A'
    have E : reverse (W.strictMap (incl W false)) true ((incl W false).map f)
        (MorphismProperty.map_mem_strictMap _ _ f hf) =
      (incl (W.strictMap (incl W false)) true).map (reverse W false f hf) := by
      calc _ = (𝟙 _ ≫ _ : _ ⟶ _) := (Category.id_comp _).symm
        _ = ((incl (W.strictMap (incl W false)) true).map (reverse W false f hf) ≫
            (incl (W.strictMap (incl W false)) true).map ((incl W false).map f)) ≫ _ := by rw [A']
        _ = _ := by rw [Category.assoc, B, Category.comp_id]
    refine ⟨?_, A', E⟩
    rw [E] at B; exact B
  · simp only [Law, ↓reduceIte] at A
    replace B : reverse (W.strictMap (incl W true)) false ((incl W true).map f)
          (MorphismProperty.map_mem_strictMap _ _ f hf) ≫
        (incl (W.strictMap (incl W true)) false).map ((incl W true).map f) = 𝟙 _ := by
      have := B; simp only [Law, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at this; exact this
    show _ ∧ _ ∧ reverse (W.strictMap (incl W true)) false ((incl W true).map f)
        (MorphismProperty.map_mem_strictMap _ _ f hf) = _
    have A' := congrArg (incl (W.strictMap (incl W true)) false).map A
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at A'
    have E : reverse (W.strictMap (incl W true)) false ((incl W true).map f)
        (MorphismProperty.map_mem_strictMap _ _ f hf) =
      (incl (W.strictMap (incl W true)) false).map (reverse W true f hf) := by
      calc _ = (_ ≫ 𝟙 _ : _ ⟶ _) := (Category.comp_id _).symm
        _ = _ ≫ ((incl (W.strictMap (incl W true)) false).map ((incl W true).map f) ≫
            (incl (W.strictMap (incl W true)) false).map (reverse W true f hf)) := by rw [A']
        _ = _ := by rw [← Category.assoc, B, Category.id_comp]
    refine ⟨A', ?_, E⟩
    rw [E] at B; exact B


lemma inv_helper {D : Type u'} [Category.{v'} D] {A₁ A₂ B₁ B₂ : D} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (a₁ : A₁ ⟶ B₁) (a₂ : A₂ ⟶ B₂) (b₁ : B₁ ⟶ A₁) (b₂ : B₂ ⟶ A₂)
    (ha : a₁ = eqToHom hA ≫ a₂ ≫ eqToHom hB.symm)
    (e₁ : b₁ ≫ a₁ = 𝟙 _) (e₂ : a₂ ≫ b₂ = 𝟙 _) :
    b₁ = eqToHom hB ≫ b₂ ≫ eqToHom hA.symm := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ha ⊢
  subst ha
  calc b₁ = b₁ ≫ a₁ ≫ b₂ := by rw [e₂, Category.comp_id]
    _ = b₂ := by rw [← Category.assoc, e₁, Category.id_comp]

variable {D : Type u'} [Category.{v'} D]

lemma stage1_eq (W : MorphismProperty C) (left : Bool) (H₁ H₂ : Twice W left ⥤ D)
    (h : inclTwice W left ⋙ H₁ = inclTwice W left ⋙ H₂) {X Y : C} (f : X ⟶ Y) (hf : W f) :
    H₁.map ((incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf)) =
      eqToHom (CategoryTheory.Functor.congr_obj h Y) ≫
      H₂.map ((incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj h X).symm := by
  obtain ⟨k1, k2, -⟩ := key W left f hf
  have hom := CategoryTheory.Functor.congr_hom h f
  exact inv_helper (CategoryTheory.Functor.congr_obj h X) (CategoryTheory.Functor.congr_obj h Y)
    (H₁.map ((incl (W.strictMap (incl W left)) (!left)).map ((incl W left).map f)))
    (H₂.map ((incl (W.strictMap (incl W left)) (!left)).map ((incl W left).map f)))
    (H₁.map ((incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf)))
    (H₂.map ((incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf))) hom
    ((H₁.map_comp _ _).symm.trans ((congrArg H₁.map k2).trans (H₁.map_id _)))
    ((H₂.map_comp _ _).symm.trans ((congrArg H₂.map k1).trans (H₂.map_id _)))

lemma uniq_twice (W : MorphismProperty C) (left : Bool) (H₁ H₂ : Twice W left ⥤ D)
    (h : inclTwice W left ⋙ H₁ = inclTwice W left ⋙ H₂) : H₁ = H₂ := by
  have hs : incl (W.strictMap (incl W left)) (!left) ⋙ H₁ =
      incl (W.strictMap (incl W left)) (!left) ⋙ H₂ :=
    uniq_adjoin W left _ _ h (fun X Y f hf => stage1_eq W left H₁ H₂ h f hf)
  refine uniq_adjoin _ (!left) H₁ H₂ hs ?_
  intro A B f' hf'
  cases hf' with
  | @map X Y f hf =>
    obtain ⟨k1, k2, k3⟩ := key W left f hf
    rw [k3]
    exact stage1_eq W left H₁ H₂ h f hf


open CategoryTheory.Localization.Construction in
noncomputable def stage1 (W : MorphismProperty C) (left : Bool) : Adjoin W left ⥤ W.Localization :=
  liftAdj W left W.Q (fun _ _ f hf => (wIso f hf).inv) (by
    intro X Y f hf
    cases left
    · exact (wIso f hf).inv_hom_id
    · exact (wIso f hf).hom_inv_id)

lemma stage1_incl (W : MorphismProperty C) (left : Bool) : incl W left ⋙ stage1 W left = W.Q :=
  liftAdj_incl _ _ _ _ _

lemma stage1_inv (W : MorphismProperty C) (left : Bool) {A B : Adjoin W left} (f' : A ⟶ B)
    (hf' : (W.strictMap (incl W left)) f') : IsIso ((stage1 W left).map f') := by
  cases hf' with
  | @map X Y f hf =>
    have : (stage1 W left).map ((incl W left).map f) = W.Q.map f := lp1 W W.Q (fun _ _ f hf => (Localization.Construction.wIso f hf).inv) f
    rw [this]
    exact (Localization.Construction.wIso f hf).isIso_hom

noncomputable def stage2 (W : MorphismProperty C) (left : Bool) : Twice W left ⥤ W.Localization :=
  liftAdj (W.strictMap (incl W left)) (!left) (stage1 W left)
    (fun _ _ f' hf' => have := stage1_inv W left f' hf'; inv ((stage1 W left).map f'))
    (by
      intro A B f' hf'
      have := stage1_inv W left f' hf'
      cases left
      · exact IsIso.hom_inv_id _
      · exact IsIso.inv_hom_id _)

lemma stage2_fac (W : MorphismProperty C) (left : Bool) :
    inclTwice W left ⋙ stage2 W left = W.Q := by
  have : incl (W.strictMap (incl W left)) (!left) ⋙ stage2 W left = stage1 W left :=
    liftAdj_incl _ _ _ _ _
  exact (show incl W left ⋙ (incl (W.strictMap (incl W left)) (!left) ⋙ stage2 W left) = W.Q by
    rw [this, stage1_incl])

lemma twice_inverts (W : MorphismProperty C) (left : Bool) : W.IsInvertedBy (inclTwice W left) := by
  intro X Y f hf
  obtain ⟨k1, k2, -⟩ := key W left f hf
  exact ⟨⟨(incl (W.strictMap (incl W left)) (!left)).map (reverse W left f hf), k1, k2⟩⟩

theorem part3 (W : MorphismProperty C) (left : Bool) :
    IsomorphicOver (inclTwice W left) W.Q := by
  refine ⟨stage2 W left, Localization.Construction.lift (inclTwice W left) (twice_inverts W left),
    stage2_fac W left, Localization.Construction.fac _ _, ?_, ?_⟩
  · apply uniq_twice
    show inclTwice W left ⋙ (stage2 W left ⋙ _) = inclTwice W left ⋙ 𝟭 _
    rw [← Functor.assoc, stage2_fac, Localization.Construction.fac]; rfl
  · apply Localization.Construction.uniq
    show W.Q ⋙ (_ ⋙ stage2 W left) = W.Q ⋙ 𝟭 _
    rw [← Functor.assoc, Localization.Construction.fac, stage2_fac]; rfl

end Part3

theorem OMA.solution : type_of% @OMA.S_mo_288887.main := by
  intro C _ W left
  exact ⟨fun X Y f hf => law_main W left f hf, fun D _ => part2 W left D, part3 W left⟩
