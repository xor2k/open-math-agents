import OMAStatements.S_mo_332236

open AlgebraicGeometry CategoryTheory Opposite Limits IsLocalRing

noncomputable section

namespace OMA.LocallyNilpotentSections

universe u

variable {S : Scheme.{u}}

private abbrev sections (T : (Over S)ᵒᵖ) := Γ(T.unop.left, ⊤)

private def restriction {T U : (Over S)ᵒᵖ} (f : T ⟶ U) :
    Multiplicative (sections T) →* Multiplicative (sections U) :=
  f.unop.left.appTop.hom.toAddMonoidHom.toMultiplicative

private def additiveGroup (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (sections T))
  map f := GrpCat.ofHom (restriction f)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro a
    change (𝟙 T.unop.left : T.unop.left ⟶ T.unop.left).appTop a.toAdd = a.toAdd
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    change (g.unop.left ≫ f.unop.left).appTop a.toAdd =
      g.unop.left.appTop (f.unop.left.appTop a.toAdd)
    rw [Scheme.Hom.comp_appTop]
    rfl

private def affineLine (S : Scheme.{u}) : Over S :=
  Over.mk (𝔸(PUnit.{u + 1}; S) ↘ S)

private def lineEquiv (T : Over S) :
    (T ⟶ affineLine S) ≃ Multiplicative (Γ(T.left, ⊤)) where
  toFun f := Multiplicative.ofAdd (f.left.appTop (AffineSpace.coord S PUnit.unit))
  invFun a := Over.homMk (AffineSpace.homOfVector T.hom (fun _ ↦ a.toAdd)) (by
    apply AffineSpace.homOfVector_over)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · change AffineSpace.homOfVector T.hom
        (fun _ ↦ f.left.appTop (AffineSpace.coord S PUnit.unit)) ≫
          𝔸(PUnit.{u + 1}; S) ↘ S = f.left ≫ (affineLine S).hom
      rw [AffineSpace.homOfVector_over]
      exact f.w.symm
    · rintro ⟨⟩
      change (AffineSpace.homOfVector T.hom
        (fun _ ↦ f.left.appTop (AffineSpace.coord S PUnit.unit))).appTop
          (AffineSpace.coord S PUnit.unit) = f.left.appTop (AffineSpace.coord S PUnit.unit)
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  right_inv a := by
    change (AffineSpace.homOfVector T.hom (fun _ ↦ a.toAdd)).appTop
      (AffineSpace.coord S PUnit.unit) = a.toAdd
    exact AffineSpace.homOfVector_appTop_coord _ _ _

private def lineRepresents (S : Scheme.{u}) :
    yoneda.obj (affineLine S) ≅ additiveGroup S ⋙ forget GrpCat.{u} :=
  NatIso.ofComponents (fun T ↦ (lineEquiv T.unop).toIso) (by
    intro T U f
    apply ConcreteCategory.hom_ext
    intro g
    change (f.unop.left ≫ g.left).appTop (AffineSpace.coord S PUnit.unit) =
      f.unop.left.appTop (g.left.appTop (AffineSpace.coord S PUnit.unit))
    rw [Scheme.Hom.comp_appTop]
    rfl)

private lemma germ_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (a : Γ(Y, ⊤)) :
    X.presheaf.Γgerm x (f.appTop a) =
      f.stalkMap x (Y.presheaf.Γgerm (f x) a) := by
  exact (f.germ_stalkMap_apply ⊤ x (by trivial) a).symm

private def nilpotentSubgroup (T : (Over S)ᵒᵖ) : Subgroup (Multiplicative (sections T)) :=
  AddSubgroup.toSubgroup
    { carrier := {a | ∀ x : T.unop.left, IsNilpotent (T.unop.left.presheaf.Γgerm x a)}
      zero_mem' := fun x ↦ by rw [map_zero]; exact IsNilpotent.zero
      add_mem' := fun ha hb x ↦ by
        rw [map_add]
        exact (Commute.all _ _).isNilpotent_add (ha x) (hb x)
      neg_mem' := fun ha x ↦ by
        rw [map_neg]
        exact (ha x).neg }

private def nilpotentSections (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (nilpotentSubgroup T)
  map {T U} f := GrpCat.ofHom
    (((restriction f).comp (nilpotentSubgroup T).subtype).codRestrict (nilpotentSubgroup U) (by
      intro a x
      change IsNilpotent (U.unop.left.presheaf.Γgerm x (f.unop.left.appTop a.val.toAdd))
      rw [germ_pullback f.unop.left x a.val.toAdd]
      exact (a.prop (f.unop.left x)).map (f.unop.left.stalkMap x).hom))
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (𝟙 T.unop.left : T.unop.left ⟶ T.unop.left).appTop a.val.toAdd = a.val.toAdd
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (g.unop.left ≫ f.unop.left).appTop a.val.toAdd =
      g.unop.left.appTop (f.unop.left.appTop a.val.toAdd)
    rw [Scheme.Hom.comp_appTop]
    rfl

private def inclusion (S : Scheme.{u}) : nilpotentSections S ⟶ additiveGroup S where
  app T := GrpCat.ofHom (nilpotentSubgroup T).subtype
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl

private abbrev GroundField := ULift.{u} (ZMod 2)

private def truncationIdeal (n : ℕ) : Ideal (PowerSeries GroundField.{u}) :=
  Ideal.span {PowerSeries.X ^ (n + 1)}

private abbrev Thickening (n : ℕ) := PowerSeries GroundField.{u} ⧸ truncationIdeal n

private def reduction (n : ℕ) : Thickening.{u} n →+* GroundField.{u} :=
  Ideal.Quotient.lift (truncationIdeal n) PowerSeries.constantCoeff (by
    have h : truncationIdeal.{u} n ≤ RingHom.ker (PowerSeries.constantCoeff) := by
      rw [truncationIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp
    exact fun a ha ↦ h ha)

private instance (n : ℕ) : Nontrivial (Thickening.{u} n) :=
  (reduction n).domain_nontrivial

private instance (n : ℕ) : IsLocalRing (Thickening.{u} n) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (truncationIdeal n))
    Ideal.Quotient.mk_surjective

private def parameter (n : ℕ) : Thickening.{u} n :=
  Ideal.Quotient.mk (truncationIdeal n) PowerSeries.X

private lemma parameter_nilpotent (n : ℕ) : IsNilpotent (parameter.{u} n) := by
  refine ⟨n + 1, ?_⟩
  rw [parameter, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma parameter_pow_ne_zero (n : ℕ) : parameter.{u} n ^ n ≠ 0 := by
  rw [parameter, ← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, truncationIdeal,
    Ideal.mem_span_singleton]
  rintro ⟨a, ha⟩
  have h := congrArg (PowerSeries.coeff n) ha
  simp [PowerSeries.coeff_X_pow_mul'] at h

private lemma closed_germ {A : CommRingCat.{u}} [IsLocalRing A] (a : Γ(Spec A, ⊤)) :
    (stalkClosedPointIso A).hom ((Spec A).presheaf.Γgerm (closedPoint A) a) =
      (Scheme.ΓSpecIso A).hom a :=
  ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom A) a

/-- The universal section would have a single nilpotence exponent at the
common image of the closed points of all the infinitesimal thickenings. -/
private theorem nonrepresentable (S : Scheme.{u}) (hS : IsTerminal S) (R : Over S) :
    ¬ Nonempty (yoneda.obj R ≅ nilpotentSections S ⋙ forget GrpCat.{u}) := by
  rintro ⟨e⟩
  let s : nilpotentSubgroup (op R) := e.hom.app (op R) (𝟙 R)
  have pull_section (T : Over S) (g : T ⟶ R) :
      (e.hom.app (op T) g : nilpotentSubgroup (op T)).val.toAdd =
        g.left.appTop s.val.toAdd := by
    have h := ConcreteCategory.congr_hom (e.hom.naturality g.op) (𝟙 R)
    change (e.hom.app (op T) (g ≫ 𝟙 R) : nilpotentSubgroup (op T)) =
      (nilpotentSections S).map g.op s at h
    rw [Category.comp_id] at h
    exact congrArg (fun a : nilpotentSubgroup (op T) ↦ a.val.toAdd) h
  let F := CommRingCat.of GroundField.{u}
  let A : Over S := Over.mk (hS.from (Spec F))
  have field_point (a : nilpotentSubgroup (op A)) : a = 1 := by
    apply Subtype.ext
    change a.val.toAdd = (0 : Γ(Spec F, ⊤))
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso F).hom).1
    rw [map_zero, ← closed_germ]
    exact isNilpotent_iff_eq_zero.mp
      ((a.prop (closedPoint F)).map (stalkClosedPointIso F).hom.hom)
  let f₀ : A ⟶ R := e.inv.app (op A) 1
  let x : R.left := f₀.left (closedPoint F)
  obtain ⟨n, hn⟩ := s.prop x
  let B := CommRingCat.of (Thickening.{u} n)
  let D : Over S := Over.mk (hS.from (Spec B))
  let b : nilpotentSubgroup (op D) :=
    ⟨Multiplicative.ofAdd ((Scheme.ΓSpecIso B).inv (parameter n)), fun y ↦
      ((parameter_nilpotent n).map (Scheme.ΓSpecIso B).inv.hom).map
        ((Spec B).presheaf.Γgerm y).hom⟩
  let f : D ⟶ R := e.inv.app (op D) b
  let f' : Spec B ⟶ R.left := f.left
  have hfb : f'.appTop s.val.toAdd = b.val.toAdd := by
    change f.left.appTop s.val.toAdd = b.val.toAdd
    rw [← pull_section D f]
    exact congrArg (fun a : nilpotentSubgroup (op D) ↦ a.val.toAdd)
      (Iso.inv_hom_id_apply (e.app (op D)) b)
  let q : B ⟶ F := CommRingCat.ofHom (reduction n)
  let j : A ⟶ D := Over.homMk (Spec.map q) (hS.hom_ext _ _)
  have hj : j ≫ f = f₀ := by
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op A))).1
    exact (field_point _).trans (field_point _).symm
  have hq : IsLocalHom q.hom :=
    IsLocalHom.of_surjective q.hom (by
      intro c
      refine ⟨Ideal.Quotient.mk (truncationIdeal n) (PowerSeries.C c), ?_⟩
      exact PowerSeries.constantCoeff_C c)
  have hclosed : f' (closedPoint B) = x := by
    calc
      f' (closedPoint B) = f' (Spec.map q (closedPoint F)) :=
        congrArg (fun y : Spec B ↦ f' y) (@Spec_closedPoint B F _ _ q hq).symm
      _ = (Spec.map q ≫ f') (closedPoint F) := rfl
      _ = x := congrArg (fun a : A ⟶ R ↦ a.left (closedPoint F)) hj
  have hpull :
      ((Spec B).presheaf.Γgerm (closedPoint B) b.val.toAdd) ^ n = 0 := by
    rw [← hfb, germ_pullback f' (closedPoint B) s.val.toAdd, ← map_pow]
    have hg : R.left.presheaf.Γgerm (f' (closedPoint B)) s.val.toAdd ^ n = 0 :=
      hclosed.symm ▸ hn
    rw [hg, map_zero]
  apply parameter_pow_ne_zero n
  have h := congrArg (fun a ↦ (stalkClosedPointIso B).hom a) hpull
  rw [map_pow, map_zero, closed_germ] at h
  change ((Scheme.ΓSpecIso B).hom ((Scheme.ΓSpecIso B).inv (parameter n))) ^ n = 0 at h
  rwa [Iso.inv_hom_id_apply] at h

end OMA.LocallyNilpotentSections

open OMA.LocallyNilpotentSections in
theorem OMA.solution : type_of% @OMA.S_mo_332236.main := by
  intro h
  let S : Scheme := ⊤_ Scheme
  obtain ⟨R, e⟩ := h S (affineLine S) (additiveGroup S) (nilpotentSections S)
    ⟨lineRepresents S⟩ (inclusion S) (fun T ↦
      (GrpCat.mono_iff_injective _).mpr Subtype.val_injective)
  exact nonrepresentable S terminalIsTerminal R e
