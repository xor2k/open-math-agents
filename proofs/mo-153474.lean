import OMAStatements.S_mo_153474

namespace CocountableWitness

open Set

abbrev cocountable (S : Type*) : TopologicalSpace S where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU
    · simp
    rcases hV with rfl | hV
    · simp
    exact Or.inr (by simpa [compl_inter] using hU.union hV)
  isOpen_sUnion F hF := by
    by_cases h : ⋃₀ F = ∅
    · exact Or.inl h
    · obtain ⟨x, U, hUF, hxU⟩ := nonempty_iff_ne_empty.mpr h
      rcases hF U hUF with rfl | hU
      · exact hxU.elim
      · exact Or.inr (hU.mono (compl_subset_compl.mpr (subset_sUnion_of_mem hUF)))

variable {S : Type*}
local instance : TopologicalSpace S := cocountable S

theorem countable_isClosed {U : Set S} (h : U.Countable) : IsClosed U where
  isOpen_compl := Or.inr (by simpa using h)

instance : T1Space S := ⟨fun x => countable_isClosed (countable_singleton x)⟩

theorem countable_isDiscrete {U : Set S} (h : U.Countable) : IsDiscrete U := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  refine ⟨(U \ {x})ᶜ, (countable_isClosed (h.mono sdiff_subset)).isOpen_compl, ?_⟩
  ext y
  by_cases hy : y = x
  · subst y
    simp [hx]
  · simp [hy, and_comm]

theorem compact_finite {U : Set S} (h : IsCompact U) : U.Finite := by
  by_contra hU
  obtain ⟨V, hVU, hc, hi⟩ := (show U.Infinite from hU).exists_subset_countable_infinite
  exact hi ((h.of_isClosed_subset (countable_isClosed hc) hVU).finite (countable_isDiscrete hc))

theorem no_nonempty_compact_open [Uncountable S] {U : Set S}
    (ho : IsOpen U) (hc : IsCompact U) : U = ∅ := by
  rcases ho with h | h
  · exact h
  · have hAll : (univ : Set S).Countable := by
      simpa using (compact_finite hc).countable.union h
    exact (not_countable_univ hAll).elim


theorem continuous_discrete_of_compact {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : T → S} (hf : Continuous f) : @Continuous T S _ ⊥ f := by
  have hR : (range f).Finite := compact_finite (by simpa using isCompact_univ.image hf)
  let _ : TopologicalSpace S := ⊥
  apply continuous_def.mpr
  intro U _
  have hEq : f ⁻¹' U = f ⁻¹' (range f \ U)ᶜ := by
    ext t
    simp
  rw [hEq]
  have hCl : @IsClosed S (cocountable S) (range f \ U) :=
    @countable_isClosed S _ (hR.subset sdiff_subset).countable
  exact @continuous_def T S _ (cocountable S) f |>.mp hf _ hCl.isOpen_compl

open AlgebraicGeometry

theorem no_scheme_homeomorph [Nonempty S] [Uncountable S] (Z : Scheme) :
    ¬ Nonempty (Z ≃ₜ S) := by
  rintro ⟨e⟩
  let x := Classical.choice (inferInstance : Nonempty S)
  obtain ⟨U, hU, hxU⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (e.symm x)) isOpen_univ
  rcases hU with ⟨V, hV, rfl⟩
  have h := no_nonempty_compact_open (e.isOpenMap _ V.isOpen) (hV.isCompact.image e.continuous)
  have hx : x ∈ e '' (V : Set Z) := ⟨e.symm x, hxU.1, e.apply_symm_apply x⟩
  simp [h] at hx

end CocountableWitness

namespace AffineTestWitness

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

private abbrev k : CommRingCat.{0} := CommRingCat.of (ZMod 2)

private abbrev constants (T : TopCat.{0}) : T.Presheaf CommRingCat :=
  (Functor.const (Opens T)ᵒᵖ).obj k

private noncomputable abbrev constantRingSheaf (T : TopCat.{0}) : T.Sheaf CommRingCat :=
  (presheafToSheaf (Opens.grothendieckTopology T) CommRingCat).obj (constants T)

private noncomputable abbrev constantUnit (T : TopCat.{0}) :
    constants T ⟶ (constantRingSheaf T).1 :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology T) (constants T)

private def constCocone (T : TopCat.{0}) (t : T) :
    Cocone ((OpenNhds.inclusion t).op ⋙ constants T) where
  pt := k
  ι := { app := fun _ => 𝟙 k
         naturality := fun _ _ _ => by simp }

private lemma germ_desc (T : TopCat.{0}) (t : T) (U : Opens T) (ht : t ∈ U) :
    (constants T).germ U t ht ≫ colimit.desc _ (constCocone T t) = 𝟙 k :=
  colimit.ι_desc (constCocone T t) (op (⟨U, ht⟩ : OpenNhds t))

private noncomputable def constGermIso (T : TopCat.{0}) (t : T) :
    k ≅ (constants T).stalk t where
  hom := (constants T).Γgerm t
  inv := colimit.desc _ (constCocone T t)
  hom_inv_id := germ_desc T t ⊤ trivial
  inv_hom_id := by
    apply (constants T).stalk_hom_ext
    intro U ht
    have hg : (constants T).germ U t ht = (constants T).Γgerm t := by
      simpa using (constants T).map_germ_eq_Γgerm (i := homOfLE le_top) t ht
    calc
      _ = ((constants T).germ U t ht ≫ colimit.desc _ (constCocone T t)) ≫
          (constants T).Γgerm t := (Category.assoc _ _ _).symm
      _ = _ := by
        rw [germ_desc]
        change (𝟙 k ≫ (constants T).Γgerm t) = (constants T).germ U t ht ≫ 𝟙 _
        simpa using hg.symm

private abbrev constantRingPresheaf (T : TopCat.{0}) : T.Presheaf CommRingCat :=
  (constantRingSheaf T).1

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def stalkIso (T : TopCat.{0}) (t : T) :
    k ≅ (constantRingPresheaf T).stalk t := by
  letI h : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat t).map (constantUnit T)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso t CommRingCat (constants T)
  exact constGermIso T t ≪≫ @asIso CommRingCat _ _ _ _ h

private noncomputable def constantSpace (T : TopCat.{0}) : LocallyRingedSpace.{0} where
  carrier := T
  presheaf := (constantRingSheaf T).1
  IsSheaf := (constantRingSheaf T).2
  isLocalRing t := by
    let e := (stalkIso T t).commRingCatIsoToRingEquiv
    exact e.isLocalRing

private noncomputable def fromConstants {T : TopCat.{0}} (F : T.Presheaf CommRingCat)
    (a : k ⟶ F.obj (op ⊤)) : constants T ⟶ F where
  app U := a ≫ F.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  naturality U V i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
      Category.assoc, ← F.map_comp]
    congr 2

private lemma fromConstants_ext {T : TopCat.{0}} {F : T.Presheaf CommRingCat}
    {a b : constants T ⟶ F} (h : a.app (op ⊤) = b.app (op ⊤)) : a = b := by
  apply NatTrans.ext
  funext U
  let i : op (⊤ : Opens T) ⟶ U := (homOfLE (show U.unop ≤ ⊤ from le_top)).op
  have ha := a.naturality i
  have hb := b.naturality i
  change 𝟙 k ≫ a.app U = _ at ha
  change 𝟙 k ≫ b.app U = _ at hb
  simpa only [Category.id_comp] using ha.trans ((congrArg (fun q => q ≫ F.map i) h).trans hb.symm)

private noncomputable def sheafMapEquiv (T : TopCat.{0}) (F : T.Sheaf CommRingCat) :
    ((constantRingSheaf T) ⟶ F) ≃ (constants T ⟶ F.1) :=
  (sheafificationAdjunction (Opens.grothendieckTopology T) CommRingCat).homEquiv _ _

private lemma from_k_unique {R : CommRingCat.{0}} (f g : k ⟶ R) : f = g := by
  apply CommRingCat.hom_ext
  exact @RingHom.ext_zmod 2 R _ f.hom g.hom

private lemma constantHom_local {A : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : A.toPresheafedSpace ⟶ (constantSpace T).toPresheafedSpace) (x : A) :
    IsLocalHom (f.stalkMap x).hom := by
  constructor
  intro a ha
  let i := stalkIso T (f.base x)
  obtain ⟨b, rfl⟩ := i.commRingCatIsoToRingEquiv.surjective a
  apply IsUnit.map i.commRingCatIsoToRingEquiv.toRingHom
  apply isUnit_iff_ne_zero.mpr
  intro hb
  subst b
  have hzero : (f.stalkMap x).hom (i.commRingCatIsoToRingEquiv 0) = 0 := by
    exact (congrArg (fun z => (f.stalkMap x).hom z) i.commRingCatIsoToRingEquiv.map_zero).trans
      (f.stalkMap x).hom.map_zero
  rw [hzero] at ha
  exact not_isUnit_zero ha

private noncomputable def constantHom {A : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : A.toTopCat ⟶ T) (a : k ⟶ A.presheaf.obj (op ⊤)) :
    A ⟶ constantSpace T := by
  let F := (TopCat.Sheaf.pushforward CommRingCat f).obj A.𝒪
  let b : k ⟶ (F.1).obj (op ⊤) :=
    a ≫ A.presheaf.map (eqToHom (by simp))
  let c := (sheafMapEquiv T F).symm (fromConstants (F.1) b)
  exact ⟨⟨f, c.1⟩, constantHom_local _⟩

private lemma constantHom_ext {A : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    {f g : A ⟶ constantSpace T} (h : f.base = g.base) : f = g := by
  apply LocallyRingedSpace.Hom.ext'
  apply PresheafedSpace.Hom.ext _ _ h
  let F := (TopCat.Sheaf.pushforward CommRingCat g.base).obj A.𝒪
  let a : constantRingSheaf T ⟶ F :=
    ⟨f.c ≫ Functor.whiskerRight (eqToHom (by rw [h])) _⟩
  let b : constantRingSheaf T ⟶ F := ⟨g.c⟩
  have hab : a = b := by
    apply (sheafMapEquiv T F).injective
    apply fromConstants_ext
    exact from_k_unique _ _
  exact congrArg (fun z : constantRingSheaf T ⟶ F => z.1) hab

private noncomputable def globalFrom {A : LocallyRingedSpace.{0}} {T : TopCat.{0}}
    (f : A ⟶ constantSpace T) : k ⟶ A.presheaf.obj (op ⊤) :=
  (constantUnit T).app (op ⊤) ≫ f.c.app (op ⊤) ≫
    A.presheaf.map (eqToHom (by simp))

private lemma opens_eq_top_of_subsingleton {T : TopCat.{0}} [Subsingleton T]
    {U : Opens T} {x : T} (hx : x ∈ U) : U = ⊤ := by
  apply top_unique
  intro y _
  exact (Subsingleton.elim x y) ▸ hx

private lemma isIso_global_germ {T : TopCat.{0}} [Subsingleton T]
    (F : T.Presheaf CommRingCat) (x : T) : IsIso (F.Γgerm x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t h
    obtain ⟨U, hx, i, j, heq⟩ := F.germ_eq x (U := ⊤) (V := ⊤) trivial trivial s t h
    have hu := opens_eq_top_of_subsingleton hx
    subst U
    have hi : i = 𝟙 _ := Subsingleton.elim _ _
    have hj : j = 𝟙 _ := Subsingleton.elim _ _
    simpa [hi, hj] using heq
  · intro s
    obtain ⟨U, hx, t, ht⟩ := F.exists_germ_eq s
    have hu := opens_eq_top_of_subsingleton hx
    subst U
    exact ⟨t, ht⟩

private abbrev pointScheme := Spec k

private noncomputable def pointStalkIso (x : pointScheme.toLocallyRingedSpace) :
    k ≅ pointScheme.presheaf.stalk x := by
  haveI : Subsingleton pointScheme.toLocallyRingedSpace.toTopCat :=
    inferInstanceAs (Subsingleton pointScheme)
  letI h := isIso_global_germ pointScheme.presheaf x
  exact (Scheme.ΓSpecIso k).symm ≪≫ @asIso CommRingCat _ _ _ _ h

private abbrev coarseTop : TopCat.{0} := @TopCat.of ℝ (CocountableWitness.cocountable ℝ)
private abbrev discreteTop : TopCat.{0} := @TopCat.of ℝ (⊥ : TopologicalSpace ℝ)

private noncomputable def chart (x : discreteTop) :
    pointScheme.toLocallyRingedSpace ⟶ constantSpace discreteTop :=
  constantHom (TopCat.const x) (Scheme.ΓSpecIso k).inv

private lemma chart_base (x : discreteTop) (y : pointScheme.toLocallyRingedSpace) :
    (chart x).base y = x := rfl

private lemma chart_open (x : discreteTop) : LocallyRingedSpace.IsOpenImmersion (chart x) := by
  have h (y : pointScheme.toLocallyRingedSpace) : IsIso ((chart x).stalkMap y) := by
    let i := stalkIso discreteTop x
    let j := pointStalkIso y
    have e : (chart x).stalkMap y = i.inv ≫ j.hom := by
      apply (cancel_epi i.hom).mp
      rw [Iso.hom_inv_id_assoc]
      exact from_k_unique _ _
    rw [e]
    exact IsIso.comp_isIso' (by infer_instance : IsIso i.inv) (by infer_instance : IsIso j.hom)
  apply LocallyRingedSpace.IsOpenImmersion.of_stalk_iso (stalk_iso := h)
  apply Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(chart x).base.hom.continuous, ?_, ?_⟩
  · intro a b _
    exact Subsingleton.elim (α := pointScheme) a b
  · intro U _
    trivial

private noncomputable def discreteScheme : Scheme.{0} where
  toLocallyRingedSpace := constantSpace discreteTop
  local_affine x := by
    let U : OpenNhds x := ⟨⟨{x}, by change True; trivial⟩, Set.mem_singleton x⟩
    let g := (constantSpace discreteTop).ofRestrict U.isOpenEmbedding
    let f := chart x
    have : LocallyRingedSpace.IsOpenImmersion f := chart_open x
    have hr : Set.range f.base = Set.range g.base := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨⟨x, Set.mem_singleton x⟩, by rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨y, hy⟩ := y
        change y ∈ ({x} : Set ℝ) at hy
        refine ⟨(default : pointScheme), ?_⟩
        exact (Set.mem_singleton_iff.mp hy).symm
    let a := LocallyRingedSpace.IsOpenImmersion.lift f g hr.ge
    let b := LocallyRingedSpace.IsOpenImmersion.lift g f hr.le
    refine ⟨U, k, ⟨{ hom := a, inv := b, hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
    · change a ≫ b = 𝟙 _
      apply (cancel_mono g).mp
      simp [a, b]
    · change b ≫ a = 𝟙 _
      apply (cancel_mono f).mp
      simp [a, b]

private noncomputable def refineBase (A : Scheme.{0}) (hA : IsAffine A)
    (f : A.toLocallyRingedSpace.toTopCat ⟶ coarseTop) :
    A.toLocallyRingedSpace.toTopCat ⟶ discreteTop := by
  letI : IsAffine A := hA
  letI : CompactSpace A.toLocallyRingedSpace.toTopCat := inferInstanceAs (CompactSpace A)
  let T := A.toLocallyRingedSpace.toTopCat
  let fc : @ContinuousMap T ℝ T.str coarseTop.str := TopCat.Hom.hom f
  let f' : T → ℝ := @ContinuousMap.toFun T ℝ T.str coarseTop.str fc
  have hc : @Continuous T ℝ T.str discreteTop.str f' :=
    @CocountableWitness.continuous_discrete_of_compact ℝ T T.str _ f'
      (@ContinuousMap.continuous_toFun T ℝ T.str coarseTop.str fc)
  exact @TopCat.ofHom T ℝ T.str discreteTop.str
    (@ContinuousMap.mk T ℝ T.str discreteTop.str f' hc)

private def coarsenBase : discreteTop ⟶ coarseTop :=
  @TopCat.ofHom ℝ ℝ discreteTop.str coarseTop.str
    (@ContinuousMap.mk ℝ ℝ discreteTop.str coarseTop.str id continuous_bot)

private noncomputable def refineHom (A : Scheme.{0}) (hA : IsAffine A)
    (f : A.toLocallyRingedSpace ⟶ constantSpace coarseTop) :
    A.toLocallyRingedSpace ⟶ discreteScheme.toLocallyRingedSpace :=
  constantHom (refineBase A hA f.base) (globalFrom f)

private noncomputable def coarsenHom {A : Scheme.{0}}
    (f : A.toLocallyRingedSpace ⟶ discreteScheme.toLocallyRingedSpace) :
    A.toLocallyRingedSpace ⟶ constantSpace coarseTop :=
  constantHom (f.base ≫ coarsenBase) (globalFrom f)

private noncomputable def affineEquiv (A : Scheme.{0}) (hA : IsAffine A) :
    (A.toLocallyRingedSpace ⟶ constantSpace coarseTop) ≃
      (A.toLocallyRingedSpace ⟶ discreteScheme.toLocallyRingedSpace) where
  toFun := refineHom A hA
  invFun := coarsenHom
  left_inv f := by
    apply constantHom_ext
    apply TopCat.ext
    intro x
    rfl
  right_inv f := by
    apply constantHom_ext (T := discreteTop)
    apply TopCat.ext
    intro x
    rfl

theorem witness :
    ∃ (X : LocallyRingedSpace.{0}) (Y : Scheme.{0}),
      (∀ Z : Scheme.{0}, ¬ Nonempty (X ≅ Z.toLocallyRingedSpace)) ∧
      ∃ e : ∀ (A : Scheme.{0}), IsAffine A →
          ((A.toLocallyRingedSpace ⟶ X) ≃
            (A.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace)),
        ∀ (A B : Scheme.{0}) (hA : IsAffine A) (hB : IsAffine B)
          (u : A.toLocallyRingedSpace ⟶ B.toLocallyRingedSpace)
          (v : B.toLocallyRingedSpace ⟶ X),
          e A hA (u ≫ v) = u ≫ e B hB v := by
  refine ⟨constantSpace coarseTop, discreteScheme, ?_, affineEquiv, ?_⟩
  · intro Z h
    obtain ⟨i⟩ := h
    exact CocountableWitness.no_scheme_homeomorph (S := ℝ) Z
      ⟨TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso i.symm)⟩
  · intro A B hA hB u v
    apply constantHom_ext (T := discreteTop)
    apply TopCat.ext
    intro x
    rfl

end
end AffineTestWitness

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_153474.main := by
  classical
  exact AffineTestWitness.witness
