import OMAStatements.S_mo_156626
import Mathlib

open OMA.S_mo_156626
open CategoryTheory

universe u

namespace OMA156626
abbrev W (b : Bool) := finiteIndexInclusions.{u} b

abbrev mh {b : Bool} {X Y : ScopedGroup.{u} b} (f : X ⟶ Y) : X.obj →* Y.obj :=
  f.hom.hom

abbrev arr {b : Bool} {X Y : ScopedGroup.{u} b} (f : X.obj →* Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk (GrpCat.ofHom f)

lemma arr_ext {b : Bool} {X Y : ScopedGroup.{u} b} {f g : X ⟶ Y}
    (h : ∀ x, mh f x = mh g x) : f = g :=
  ObjectProperty.hom_ext _ (GrpCat.hom_ext (MonoidHom.ext h))

lemma mapFI {A B : Type u} [Group A] [Group B] (f : A →* B) (S : Subgroup A)
    (hf : Function.Injective f) [f.range.FiniteIndex] [S.FiniteIndex] :
    (S.map f).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_map, f.ker_eq_bot hf, sup_bot_eq]
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

lemma comapFI {A B : Type u} [Group A] [Group B] (f : A →* B) (S : Subgroup B)
    [S.FiniteIndex] : (S.comap f).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
  have h : S.relIndex (⊤ : Subgroup B) ≠ 0 := by
    have he := Subgroup.relIndex_mul_index (show S ≤ ⊤ from le_top)
    rw [Subgroup.index_top, mul_one] at he
    rw [he]
    exact Subgroup.FiniteIndex.index_ne_zero
  intro hz
  exact h (Subgroup.relIndex_eq_zero_of_le_right (show f.range ≤ ⊤ from le_top) hz)

lemma subW {b : Bool} (X : ScopedGroup.{u} b) (S : Subgroup X.obj) (hS : S.FiniteIndex) :
    W b (arr (X := scopedSubgroup X S hS) (Y := X) S.subtype) := by
  refine ⟨S.subtype_injective, ?_⟩
  change S.subtype.range.FiniteIndex
  rwa [Subgroup.range_subtype]

instance mult (b : Bool) : (W.{u} b).IsMultiplicative where
  id_mem X := by
    change Function.Injective (MonoidHom.id X.obj) ∧ (MonoidHom.id X.obj).range.FiniteIndex
    constructor
    · exact Function.injective_id
    · have h : (MonoidHom.id X.obj).range = ⊤ := by
        ext x
        exact ⟨fun _ => Subgroup.mem_top x, fun _ => ⟨x, rfl⟩⟩
      rw [h]
      infer_instance
  comp_mem f g hf hg := by
    change Function.Injective ((mh g).comp (mh f)) ∧ ((mh g).comp (mh f)).range.FiniteIndex
    refine ⟨hg.1.comp hf.1, ?_⟩
    rw [MonoidHom.range_comp]
    letI := hf.2
    letI := hg.2
    exact mapFI (mh g) (mh f).range hg.1

noncomputable def liftRange {A B C : Type u} [Group A] [Group B] [Group C]
    (f : A →* C) (s : B →* C) (hs : Function.Injective s) :
    (s.range.comap f) →* B :=
  (MonoidHom.ofInjective hs).symm.toMonoidHom.comp
    ((f.comp (s.range.comap f).subtype).codRestrict s.range fun x => x.property)

lemma liftRange_spec {A B C : Type u} [Group A] [Group B] [Group C]
    (f : A →* C) (s : B →* C) (hs : Function.Injective s) (x : s.range.comap f) :
    s (liftRange f s hs x) = f x := by
  exact congrArg Subtype.val ((MonoidHom.ofInjective hs).apply_symm_apply
    (⟨f x, x.property⟩ : s.range))

instance calcRight (b : Bool) : (W.{u} b).HasRightCalculusOfFractions := by
  constructor
  · intro X Y φ
    let S := (mh φ.s).range.comap (mh φ.f)
    letI := φ.hs.2
    have hS : S.FiniteIndex := comapFI _ _
    let P := scopedSubgroup X S hS
    let q : (W b).RightFraction X Y :=
      { X' := P
        s := arr S.subtype
        hs := subW X S hS
        f := arr (liftRange (mh φ.f) (mh φ.s) φ.hs.1) }
    refine ⟨q, ?_⟩
    apply arr_ext
    intro x
    exact (liftRange_spec (mh φ.f) (mh φ.s) φ.hs.1 x).symm
  · intro X Y Y' f g s hs he
    refine ⟨X, 𝟙 X, (W b).id_mem X, ?_⟩
    congr 1
    apply arr_ext
    intro x
    exact hs.1 (congrArg (fun t : X ⟶ Y' => mh t x) he)

lemma frac_spec {b : Bool} {X Y : ScopedGroup.{u} b} (f : (W b).RightFraction X Y) :
    (W b).Q.map f.s ≫ f.map (W b).Q (Localization.inverts _ _) = (W b).Q.map f.f := by
  letI := Localization.inverts (W b).Q _ _ f.hs
  simp [MorphismProperty.RightFraction.map]

lemma virtual_surj {b : Bool} (X Y : ScopedGroup.{u} b)
    (m : (W b).Q.obj X ⟶ (W b).Q.obj Y) :
    ∃ f : VirtualHom X.obj Y.obj, f.localize (G := X) (H := Y) = m := by
  obtain ⟨q, rfl⟩ := Localization.exists_rightFraction (W b).Q (W b) m
  let e := MonoidHom.ofInjective q.hs.1
  let f : VirtualHom X.obj Y.obj := ⟨(mh q.s).range, q.hs.2, (mh q.f).comp e.symm.toMonoidHom⟩
  refine ⟨f, ?_⟩
  change f.fraction.map (W b).Q (Localization.inverts _ _) = q.map (W b).Q (Localization.inverts _ _)
  apply (MorphismProperty.RightFraction.map_eq_iff (W b).Q (W b) _ _).2
  let a : q.X' ⟶ (f.fraction (G := X) (H := Y)).X' := arr e.toMonoidHom
  have ha : a ≫ (f.fraction (G := X) (H := Y)).s = q.s := by
    apply arr_ext
    intro x
    rfl
  refine ⟨q.X', a, 𝟙 _, ha.trans (Category.id_comp _).symm, ?_, ha.symm ▸ q.hs⟩
  rw [Category.id_comp]
  apply arr_ext
  intro x
  change mh q.f (e.symm (e x)) = mh q.f x
  rw [e.symm_apply_apply]

lemma virtual_eq {b : Bool} (X Y : ScopedGroup.{u} b) (f g : VirtualHom X.obj Y.obj) :
    f.localize (G := X) (H := Y) = g.localize (G := X) (H := Y) ↔ f.Agree g := by
  change f.fraction.map (W b).Q (Localization.inverts _ _) =
    g.fraction.map (W b).Q (Localization.inverts _ _) ↔ _
  rw [MorphismProperty.RightFraction.map_eq_iff]
  constructor
  · rintro ⟨P, a, c, hs, hh, hw⟩
    let d := a ≫ (f.fraction (G := X) (H := Y)).s
    have hf : (mh d).range ≤ f.domain := by
      rintro _ ⟨z, rfl⟩
      exact (mh a z).property
    have hg : (mh d).range ≤ g.domain := by
      rintro _ ⟨z, rfl⟩
      have hz := congrArg (fun t : P ⟶ X => mh t z) hs
      change mh d z = (mh c z).val at hz
      rw [hz]
      exact (mh c z).property
    refine ⟨(mh d).range, hw.2, hf, hg, ?_⟩
    rintro ⟨x, z, rfl⟩
    have hz := congrArg (fun t : P ⟶ X => mh t z) hs
    change (mh a z).val = (mh c z).val at hz
    have hcz : (⟨mh d z, hg (show mh d z ∈ (mh d).range from ⟨z, rfl⟩)⟩ : g.domain) =
        mh c z := Subtype.ext hz
    change f.hom (mh a z) = g.hom _
    rw [hcz]
    exact congrArg (fun t : P ⟶ Y => mh t z) hh
  · rintro ⟨S, hS, hf, hg, he⟩
    have ha : arr (X := scopedSubgroup X S hS) (Y := (f.fraction (G := X) (H := Y)).X')
        (Subgroup.inclusion hf) ≫ f.fraction.s = arr S.subtype := by
      apply arr_ext
      intro x
      rfl
    refine ⟨scopedSubgroup X S hS, arr (Subgroup.inclusion hf), arr (Subgroup.inclusion hg),
      ?_, ?_, ?_⟩
    · apply arr_ext
      intro x
      rfl
    · apply arr_ext
      exact he
    · rw [ha]
      exact subW X S hS

lemma virtual_comp {b : Bool} (X Y Z : ScopedGroup.{u} b)
    (f : VirtualHom X.obj Y.obj) (g : VirtualHom Y.obj Z.obj) :
    ∃ h : VirtualHom X.obj Z.obj, f.Composes g h ∧
      h.localize (G := X) (H := Z) = f.localize (G := X) (H := Y) ≫ g.localize (G := Y) (H := Z) := by
  let S := g.domain.comap f.hom
  let D := S.map f.domain.subtype
  letI := g.finiteIndex
  letI := f.finiteIndex
  letI : S.FiniteIndex := comapFI _ _
  letI : f.domain.subtype.range.FiniteIndex := by rwa [Subgroup.range_subtype]
  have hD : D.FiniteIndex := mapFI _ _ f.domain.subtype_injective
  have hd (x : X.obj) : x ∈ D ↔ ∃ hx : x ∈ f.domain, f.hom ⟨x, hx⟩ ∈ g.domain := by
    constructor
    · rintro ⟨⟨y, hy⟩, hz, rfl⟩
      exact ⟨hy, hz⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  let a₀ : D →* f.domain := D.subtype.codRestrict f.domain (fun x => ((hd x).1 x.property).choose)
  let c₀ : D →* g.domain :=
    (f.hom.comp a₀).codRestrict g.domain (fun x => ((hd x).1 x.property).choose_spec)
  let h : VirtualHom X.obj Z.obj := ⟨D, hD, g.hom.comp c₀⟩
  refine ⟨h, ⟨hd, ?_⟩, ?_⟩
  · intro x hx hy
    rfl
  · let F := f.fraction (G := X) (H := Y)
    let V := g.fraction (G := Y) (H := Z)
    let J := h.fraction (G := X) (H := Z)
    let a : J.X' ⟶ F.X' := arr a₀
    let c : J.X' ⟶ V.X' := arr c₀
    have ha : a ≫ F.s = J.s := by
      apply arr_ext
      intro x
      rfl
    have hc : a ≫ F.f = c ≫ V.s := by
      apply arr_ext
      intro x
      rfl
    have hj : c ≫ V.f = J.f := by
      apply arr_ext
      intro x
      rfl
    let Q := (W b).Q
    let i := Localization.inverts Q (W b)
    change J.map Q i = F.map Q i ≫ V.map Q i
    letI := i _ J.hs
    apply (cancel_epi (Q.map J.s)).1
    rw [frac_spec J]
    symm
    calc
      Q.map J.s ≫ F.map Q i ≫ V.map Q i =
          Q.map a ≫ (Q.map F.s ≫ F.map Q i) ≫ V.map Q i := by
            rw [← ha, Q.map_comp]
            simp only [Category.assoc]
      _ = Q.map (a ≫ F.f) ≫ V.map Q i := by
        rw [frac_spec F, Q.map_comp, Category.assoc]
      _ = Q.map J.f := by
        rw [hc, Q.map_comp, Category.assoc, frac_spec V, ← Q.map_comp, hj]

def smallGroup (b : Bool) : ScopedGroup.{u} b :=
  ⟨GrpCat.of PUnit.{u+1}, fun _ => Group.fg_of_finite⟩

def largeGroup (b : Bool) : ScopedGroup.{u} b :=
  ⟨GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))), fun _ => Group.fg_of_finite⟩

lemma fails_two (b : Bool) : ¬ (W.{u} b).HasTwoOutOfThreeProperty := by
  intro h
  letI := h
  letI : Subsingleton (smallGroup.{u} b).obj := by
    change Subsingleton PUnit.{u+1}
    infer_instance
  letI : Finite (smallGroup.{u} b).obj := by
    change Finite PUnit.{u+1}
    infer_instance
  letI : Finite (largeGroup.{u} b).obj := by
    change Finite (ULift.{u} (Multiplicative (ZMod 2)))
    infer_instance
  let f : smallGroup.{u} b ⟶ largeGroup.{u} b := arr 1
  let g : largeGroup.{u} b ⟶ smallGroup.{u} b := arr 1
  have hf : W b f := ⟨fun _ _ _ => Subsingleton.elim _ _, Subgroup.finiteIndex_of_finite⟩
  have hfg : W b (f ≫ g) := ⟨fun _ _ _ => Subsingleton.elim _ _, Subgroup.finiteIndex_of_finite⟩
  have hg := (W b).of_precomp f g hf hfg
  have he : (ULift.up (Multiplicative.ofAdd (0 : ZMod 2)) : (largeGroup.{u} b).obj) =
      ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) := hg.1 rfl
  have hh : (0 : ZMod 2) = 1 := congrArg (fun x : (largeGroup.{u} b).obj => Multiplicative.toAdd x.down) he
  exact zero_ne_one hh

end OMA156626

theorem OMA.solution : type_of% @OMA.S_mo_156626.main := by
  intro b
  exact ⟨inferInstance, OMA156626.virtual_surj, OMA156626.virtual_eq,
    OMA156626.virtual_comp, OMA156626.fails_two b⟩
